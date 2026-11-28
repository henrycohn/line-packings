module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_19_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram196_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051))).map Grid.toRows)
private def box19941_19_gram214_run0 : Option (Grid 12) := box19941_19_gram214_run0Rows.map Grid.ofRows
private theorem box19941_19_gram214_run0_eq : (box19941_19_gram196_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051)) = box19941_19_gram214_run0 := by decide +kernel

private theorem box19941_19_gram214_run : box19941_19_gram196_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051) = box19941_19_gram214_run0 :=
  box19941_19_gram214_run0_eq

private def box19941_19_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram214_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram214_left : Option (Grid 12) := box19941_19_gram214_leftRows.map Grid.ofRows
private theorem box19941_19_gram214_left_eq : splitChild? row19941Orientation.signs box19941_19_gram214_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram214_left := by decide +kernel

private def box19941_19_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram214_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram214_right : Option (Grid 12) := box19941_19_gram214_rightRows.map Grid.ofRows
private theorem box19941_19_gram214_right_eq : splitChild? row19941Orientation.signs box19941_19_gram214_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram214_right := by decide +kernel

private def box19941_19_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram214_left.bind (run row19941Orientation.signs 1 0x81b3))).map Grid.toRows)
private def box19941_19_gram215_run0 : Option (Grid 12) := box19941_19_gram215_run0Rows.map Grid.ofRows
private theorem box19941_19_gram215_run0_eq : (box19941_19_gram214_left.bind (run row19941Orientation.signs 1 0x81b3)) = box19941_19_gram215_run0 := by decide +kernel

private theorem box19941_19_gram215_run : box19941_19_gram214_left.bind (run row19941Orientation.signs 1 0x81b3) = box19941_19_gram215_run0 :=
  box19941_19_gram215_run0_eq

private def box19941_19_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram215_run0 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram215_left : Option (Grid 12) := box19941_19_gram215_leftRows.map Grid.ofRows
private theorem box19941_19_gram215_left_eq : splitChild? row19941Orientation.signs box19941_19_gram215_run0 0 0 4 11 (46813935644152) false = box19941_19_gram215_left := by decide +kernel

private def box19941_19_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram215_run0 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram215_right : Option (Grid 12) := box19941_19_gram215_rightRows.map Grid.ofRows
private theorem box19941_19_gram215_right_eq : splitChild? row19941Orientation.signs box19941_19_gram215_run0 0 0 4 11 (46813935644152) true = box19941_19_gram215_right := by decide +kernel

private def box19941_19_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram215_left.bind (run row19941Orientation.signs 30 0xb6a7a671612060b4b67164b0b6a7a67161209541b0419184b7a3a04360526532a3415041403184b0632060524351a051b0415041403143baa1b454b1))).map Grid.toRows)
private def box19941_19_gram216_run0 : Option (Grid 12) := box19941_19_gram216_run0Rows.map Grid.ofRows
private theorem box19941_19_gram216_run0_eq : (box19941_19_gram215_left.bind (run row19941Orientation.signs 30 0xb6a7a671612060b4b67164b0b6a7a67161209541b0419184b7a3a04360526532a3415041403184b0632060524351a051b0415041403143baa1b454b1)) = box19941_19_gram216_run0 := by decide +kernel

private theorem box19941_19_gram216_run : box19941_19_gram215_left.bind (run row19941Orientation.signs 30 0xb6a7a671612060b4b67164b0b6a7a67161209541b0419184b7a3a04360526532a3415041403184b0632060524351a051b0415041403143baa1b454b1) = box19941_19_gram216_run0 :=
  box19941_19_gram216_run0_eq

private def box19941_19_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram216_run0 0 0 1 11 (104195473702612) false).map Grid.toRows)
private def box19941_19_gram216_left : Option (Grid 12) := box19941_19_gram216_leftRows.map Grid.ofRows
private theorem box19941_19_gram216_left_eq : splitChild? row19941Orientation.signs box19941_19_gram216_run0 0 0 1 11 (104195473702612) false = box19941_19_gram216_left := by decide +kernel

private def box19941_19_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram216_run0 0 0 1 11 (104195473702612) true).map Grid.toRows)
private def box19941_19_gram216_right : Option (Grid 12) := box19941_19_gram216_rightRows.map Grid.ofRows
private theorem box19941_19_gram216_right_eq : splitChild? row19941Orientation.signs box19941_19_gram216_run0 0 0 1 11 (104195473702612) true = box19941_19_gram216_right := by decide +kernel

private def box19941_19_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram216_left.bind (run row19941Orientation.signs 32 0x432121b0429621b592659564b2a3a263653264b063b0b630a63063203210b6a763a760b4b7a3b0a3954360526532a341a031a630a13021303210b6a7215343515341a031a630a130632060b4a0b3605254b150b1b671b05164b0))).map Grid.toRows)
private def box19941_19_gram217_run0 : Option (Grid 12) := box19941_19_gram217_run0Rows.map Grid.ofRows
private theorem box19941_19_gram217_run0_eq : (box19941_19_gram216_left.bind (run row19941Orientation.signs 32 0x432121b0429621b592659564b2a3a263653264b063b0b630a63063203210b6a763a760b4b7a3b0a3954360526532a341a031a630a13021303210b6a7215343515341a031a630a130632060b4a0b3605254b150b1b671b05164b0)) = box19941_19_gram217_run0 := by decide +kernel

private def box19941_19_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram217_run0.bind (run row19941Orientation.signs 13 0x432121b0429621b592659564b2a3a263653264b063b0b630a630))).map Grid.toRows)
private def box19941_19_gram217_run32 : Option (Grid 12) := box19941_19_gram217_run32Rows.map Grid.ofRows
private theorem box19941_19_gram217_run32_eq : (box19941_19_gram217_run0.bind (run row19941Orientation.signs 13 0x432121b0429621b592659564b2a3a263653264b063b0b630a630)) = box19941_19_gram217_run32 := by decide +kernel

private theorem box19941_19_gram217_run : box19941_19_gram216_left.bind (run row19941Orientation.signs 45 0x432121b0429621b592659564b2a3a263653264b063b0b630a63063203210b6a763a760b4b7a3b0a3954360526532a341a031a630a13021303210b6a7215343515341a031a630a130632060b4a0b3605254b150b1b671b05164b0) = box19941_19_gram217_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x432121b0429621b592659564b2a3a263653264b063b0b630a63063203210b6a763a760b4b7a3b0a3954360526532a341a031a630a13021303210b6a7215343515341a031a630a130632060b4a0b3605254b150b1b671b05164b0 box19941_19_gram217_run0_eq (box19941_19_gram217_run32_eq)

def box19941_19_gram217 : Tree 12 := .close 45 0x432121b0429621b592659564b2a3a263653264b063b0b630a63063203210b6a763a760b4b7a3b0a3954360526532a341a031a630a13021303210b6a7215343515341a031a630a130632060b4a0b3605254b150b1b671b05164b0
private theorem box19941_19_gram217_checked : box19941_19_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram217_run (by decide +kernel)

private def box19941_19_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram216_right.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a063a65360526532a34163b0b6a0b630a630b6206320a1b4a0b460b4a5b3a0b3b2536052a5b154b143b150b1b671b051b341b04164b0))).map Grid.toRows)
private def box19941_19_gram218_run0 : Option (Grid 12) := box19941_19_gram218_run0Rows.map Grid.ofRows
private theorem box19941_19_gram218_run0_eq : (box19941_19_gram216_right.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a063a65360526532a34163b0b6a0b630a630b6206320a1b4a0b460b4a5b3a0b3b2536052a5b154b143b150b1b671b051b341b04164b0)) = box19941_19_gram218_run0 := by decide +kernel

private def box19941_19_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram218_run0.bind (run row19941Orientation.signs 1 0x2065))).map Grid.toRows)
private def box19941_19_gram218_run32 : Option (Grid 12) := box19941_19_gram218_run32Rows.map Grid.ofRows
private theorem box19941_19_gram218_run32_eq : (box19941_19_gram218_run0.bind (run row19941Orientation.signs 1 0x2065)) = box19941_19_gram218_run32 := by decide +kernel

private theorem box19941_19_gram218_run : box19941_19_gram216_right.bind (run row19941Orientation.signs 33 0x206560b450b4b6a365a3b0a3a063a65360526532a34163b0b6a0b630a630b6206320a1b4a0b460b4a5b3a0b3b2536052a5b154b143b150b1b671b051b341b04164b0) = box19941_19_gram218_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x206560b450b4b6a365a3b0a3a063a65360526532a34163b0b6a0b630a630b6206320a1b4a0b460b4a5b3a0b3b2536052a5b154b143b150b1b671b051b341b04164b0 box19941_19_gram218_run0_eq (box19941_19_gram218_run32_eq)

def box19941_19_gram218 : Tree 12 := .close 33 0x206560b450b4b6a365a3b0a3a063a65360526532a34163b0b6a0b630a630b6206320a1b4a0b460b4a5b3a0b3b2536052a5b154b143b150b1b671b051b341b04164b0
private theorem box19941_19_gram218_checked : box19941_19_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram216_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram218_run (by decide +kernel)

def box19941_19_gram216 : Tree 12 := .split 30 0xb6a7a671612060b4b67164b0b6a7a67161209541b0419184b7a3a04360526532a3415041403184b0632060524351a051b0415041403143baa1b454b1 1 11 (104195473702612) box19941_19_gram217 box19941_19_gram218
private theorem box19941_19_gram216_checked : box19941_19_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram216_run box19941_19_gram216_left_eq box19941_19_gram216_right_eq box19941_19_gram217_checked box19941_19_gram218_checked

private def box19941_19_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram215_right.bind (run row19941Orientation.signs 3 0x403143baa2b5))).map Grid.toRows)
private def box19941_19_gram219_run0 : Option (Grid 12) := box19941_19_gram219_run0Rows.map Grid.ofRows
private theorem box19941_19_gram219_run0_eq : (box19941_19_gram215_right.bind (run row19941Orientation.signs 3 0x403143baa2b5)) = box19941_19_gram219_run0 := by decide +kernel

private theorem box19941_19_gram219_run : box19941_19_gram215_right.bind (run row19941Orientation.signs 3 0x403143baa2b5) = box19941_19_gram219_run0 :=
  box19941_19_gram219_run0_eq

private def box19941_19_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram219_run0 0 0 1 11 (104195473702612) false).map Grid.toRows)
private def box19941_19_gram219_left : Option (Grid 12) := box19941_19_gram219_leftRows.map Grid.ofRows
private theorem box19941_19_gram219_left_eq : splitChild? row19941Orientation.signs box19941_19_gram219_run0 0 0 1 11 (104195473702612) false = box19941_19_gram219_left := by decide +kernel

private def box19941_19_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram219_run0 0 0 1 11 (104195473702612) true).map Grid.toRows)
private def box19941_19_gram219_right : Option (Grid 12) := box19941_19_gram219_rightRows.map Grid.ofRows
private theorem box19941_19_gram219_right_eq : splitChild? row19941Orientation.signs box19941_19_gram219_run0 0 0 1 11 (104195473702612) true = box19941_19_gram219_right := by decide +kernel

private def box19941_19_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram219_left.bind (run row19941Orientation.signs 16 0x70b4b073605250b170b4b073a34170b44351a05174baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_19_gram220_run0 : Option (Grid 12) := box19941_19_gram220_run0Rows.map Grid.ofRows
private theorem box19941_19_gram220_run0_eq : (box19941_19_gram219_left.bind (run row19941Orientation.signs 16 0x70b4b073605250b170b4b073a34170b44351a05174baa5b4a1b454b1b051b731)) = box19941_19_gram220_run0 := by decide +kernel

private theorem box19941_19_gram220_run : box19941_19_gram219_left.bind (run row19941Orientation.signs 16 0x70b4b073605250b170b4b073a34170b44351a05174baa5b4a1b454b1b051b731) = box19941_19_gram220_run0 :=
  box19941_19_gram220_run0_eq

private def box19941_19_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram220_run0 0 0 3 11 (-104195473702613) false).map Grid.toRows)
private def box19941_19_gram220_left : Option (Grid 12) := box19941_19_gram220_leftRows.map Grid.ofRows
private theorem box19941_19_gram220_left_eq : splitChild? row19941Orientation.signs box19941_19_gram220_run0 0 0 3 11 (-104195473702613) false = box19941_19_gram220_left := by decide +kernel

private def box19941_19_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram220_run0 0 0 3 11 (-104195473702613) true).map Grid.toRows)
private def box19941_19_gram220_right : Option (Grid 12) := box19941_19_gram220_rightRows.map Grid.ofRows
private theorem box19941_19_gram220_right_eq : splitChild? row19941Orientation.signs box19941_19_gram220_run0 0 0 3 11 (-104195473702613) true = box19941_19_gram220_right := by decide +kernel

private def box19941_19_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram220_left.bind (run row19941Orientation.signs 32 0xb6a760b4b6716180a63060b48694b67164b06180b6a78694b67164b06180a630b6a760b4869465329781b67164b0a63063206120b6a760b4a6536052653250b1b67184b064b06320612060b491848173b0738073605250b1b6719541403174ba43bab6a787b381b3a0b370b3b073a65361526532b73184b06320))).map Grid.toRows)
private def box19941_19_gram221_run0 : Option (Grid 12) := box19941_19_gram221_run0Rows.map Grid.ofRows
private theorem box19941_19_gram221_run0_eq : (box19941_19_gram220_left.bind (run row19941Orientation.signs 32 0xb6a760b4b6716180a63060b48694b67164b06180b6a78694b67164b06180a630b6a760b4869465329781b67164b0a63063206120b6a760b4a6536052653250b1b67184b064b06320612060b491848173b0738073605250b1b6719541403174ba43bab6a787b381b3a0b370b3b073a65361526532b73184b06320)) = box19941_19_gram221_run0 := by decide +kernel

private def box19941_19_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram221_run0.bind (run row19941Orientation.signs 29 0xb6a760b4b6716180a63060b48694b67164b06180b6a78694b67164b06180a630b6a760b4869465329781b67164b0a63063206120b6a760b4a653))).map Grid.toRows)
private def box19941_19_gram221_run32 : Option (Grid 12) := box19941_19_gram221_run32Rows.map Grid.ofRows
private theorem box19941_19_gram221_run32_eq : (box19941_19_gram221_run0.bind (run row19941Orientation.signs 29 0xb6a760b4b6716180a63060b48694b67164b06180b6a78694b67164b06180a630b6a760b4869465329781b67164b0a63063206120b6a760b4a653)) = box19941_19_gram221_run32 := by decide +kernel

private theorem box19941_19_gram221_run : box19941_19_gram220_left.bind (run row19941Orientation.signs 61 0xb6a760b4b6716180a63060b48694b67164b06180b6a78694b67164b06180a630b6a760b4869465329781b67164b0a63063206120b6a760b4a6536052653250b1b67184b064b06320612060b491848173b0738073605250b1b6719541403174ba43bab6a787b381b3a0b370b3b073a65361526532b73184b06320) = box19941_19_gram221_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb6a760b4b6716180a63060b48694b67164b06180b6a78694b67164b06180a630b6a760b4869465329781b67164b0a63063206120b6a760b4a6536052653250b1b67184b064b06320612060b491848173b0738073605250b1b6719541403174ba43bab6a787b381b3a0b370b3b073a65361526532b73184b06320 box19941_19_gram221_run0_eq (box19941_19_gram221_run32_eq)

private def box19941_19_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram221_run32 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram221_left : Option (Grid 12) := box19941_19_gram221_leftRows.map Grid.ofRows
private theorem box19941_19_gram221_left_eq : splitChild? row19941Orientation.signs box19941_19_gram221_run32 0 0 4 11 (58290243255844) false = box19941_19_gram221_left := by decide +kernel

private def box19941_19_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram221_run32 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram221_right : Option (Grid 12) := box19941_19_gram221_rightRows.map Grid.ofRows
private theorem box19941_19_gram221_right_eq : splitChild? row19941Orientation.signs box19941_19_gram221_run32 0 0 4 11 (58290243255844) true = box19941_19_gram221_right := by decide +kernel

private def box19941_19_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram221_left.bind (run row19941Orientation.signs 32 0x429664b542b592659574b6a365a3b2a3a263a653a253653295719761a341534163b06180b63043bab6a7a5b475b4a1b461b460b486949184b65454b143b184b064b0a630))).map Grid.toRows)
private def box19941_19_gram222_run0 : Option (Grid 12) := box19941_19_gram222_run0Rows.map Grid.ofRows
private theorem box19941_19_gram222_run0_eq : (box19941_19_gram221_left.bind (run row19941Orientation.signs 32 0x429664b542b592659574b6a365a3b2a3a263a653a253653295719761a341534163b06180b63043bab6a7a5b475b4a1b461b460b486949184b65454b143b184b064b0a630)) = box19941_19_gram222_run0 := by decide +kernel

private def box19941_19_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram222_run0.bind (run row19941Orientation.signs 2 0x429664b5))).map Grid.toRows)
private def box19941_19_gram222_run32 : Option (Grid 12) := box19941_19_gram222_run32Rows.map Grid.ofRows
private theorem box19941_19_gram222_run32_eq : (box19941_19_gram222_run0.bind (run row19941Orientation.signs 2 0x429664b5)) = box19941_19_gram222_run32 := by decide +kernel

private theorem box19941_19_gram222_run : box19941_19_gram221_left.bind (run row19941Orientation.signs 34 0x429664b542b592659574b6a365a3b2a3a263a653a253653295719761a341534163b06180b63043bab6a7a5b475b4a1b461b460b486949184b65454b143b184b064b0a630) = box19941_19_gram222_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x429664b542b592659574b6a365a3b2a3a263a653a253653295719761a341534163b06180b63043bab6a7a5b475b4a1b461b460b486949184b65454b143b184b064b0a630 box19941_19_gram222_run0_eq (box19941_19_gram222_run32_eq)

def box19941_19_gram222 : Tree 12 := .close 34 0x429664b542b592659574b6a365a3b2a3a263a653a253653295719761a341534163b06180b63043bab6a7a5b475b4a1b461b460b486949184b65454b143b184b064b0a630
private theorem box19941_19_gram222_checked : box19941_19_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram221_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram222_run (by decide +kernel)

private def box19941_19_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram221_right.bind (run row19941Orientation.signs 29 0x80949062927197617261904184b0618061b460b486949174b6548173653264b163b14031b680618074ba43ba71baa1b461b48694918454b184b0))).map Grid.toRows)
private def box19941_19_gram223_run0 : Option (Grid 12) := box19941_19_gram223_run0Rows.map Grid.ofRows
private theorem box19941_19_gram223_run0_eq : (box19941_19_gram221_right.bind (run row19941Orientation.signs 29 0x80949062927197617261904184b0618061b460b486949174b6548173653264b163b14031b680618074ba43ba71baa1b461b48694918454b184b0)) = box19941_19_gram223_run0 := by decide +kernel

private theorem box19941_19_gram223_run : box19941_19_gram221_right.bind (run row19941Orientation.signs 29 0x80949062927197617261904184b0618061b460b486949174b6548173653264b163b14031b680618074ba43ba71baa1b461b48694918454b184b0) = box19941_19_gram223_run0 :=
  box19941_19_gram223_run0_eq

def box19941_19_gram223 : Tree 12 := .close 29 0x80949062927197617261904184b0618061b460b486949174b6548173653264b163b14031b680618074ba43ba71baa1b461b48694918454b184b0
private theorem box19941_19_gram223_checked : box19941_19_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram221_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram223_run (by decide +kernel)

def box19941_19_gram221 : Tree 12 := .split 61 0xb6a760b4b6716180a63060b48694b67164b06180b6a78694b67164b06180a630b6a760b4869465329781b67164b0a63063206120b6a760b4a6536052653250b1b67184b064b06320612060b491848173b0738073605250b1b6719541403174ba43bab6a787b381b3a0b370b3b073a65361526532b73184b06320 4 11 (58290243255844) box19941_19_gram222 box19941_19_gram223
private theorem box19941_19_gram221_checked : box19941_19_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram220_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram221_run box19941_19_gram221_left_eq box19941_19_gram221_right_eq box19941_19_gram222_checked box19941_19_gram223_checked

private def box19941_19_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram220_right.bind (run row19941Orientation.signs 32 0x32a663b5a6756375a5b3a2b3a263b2535362b6326532b25175316320321075bab6a721b5a5b3a653b25353626052653250b1b73021306320321021b5a5b370b3b073b2536052653250b1b7306320))).map Grid.toRows)
private def box19941_19_gram224_run0 : Option (Grid 12) := box19941_19_gram224_run0Rows.map Grid.ofRows
private theorem box19941_19_gram224_run0_eq : (box19941_19_gram220_right.bind (run row19941Orientation.signs 32 0x32a663b5a6756375a5b3a2b3a263b2535362b6326532b25175316320321075bab6a721b5a5b3a653b25353626052653250b1b73021306320321021b5a5b370b3b073b2536052653250b1b7306320)) = box19941_19_gram224_run0 := by decide +kernel

private def box19941_19_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram224_run0.bind (run row19941Orientation.signs 7 0x32a663b5a6756375a5b3a2b3a263))).map Grid.toRows)
private def box19941_19_gram224_run32 : Option (Grid 12) := box19941_19_gram224_run32Rows.map Grid.ofRows
private theorem box19941_19_gram224_run32_eq : (box19941_19_gram224_run0.bind (run row19941Orientation.signs 7 0x32a663b5a6756375a5b3a2b3a263)) = box19941_19_gram224_run32 := by decide +kernel

private theorem box19941_19_gram224_run : box19941_19_gram220_right.bind (run row19941Orientation.signs 39 0x32a663b5a6756375a5b3a2b3a263b2535362b6326532b25175316320321075bab6a721b5a5b3a653b25353626052653250b1b73021306320321021b5a5b370b3b073b2536052653250b1b7306320) = box19941_19_gram224_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x32a663b5a6756375a5b3a2b3a263b2535362b6326532b25175316320321075bab6a721b5a5b3a653b25353626052653250b1b73021306320321021b5a5b370b3b073b2536052653250b1b7306320 box19941_19_gram224_run0_eq (box19941_19_gram224_run32_eq)

def box19941_19_gram224 : Tree 12 := .close 39 0x32a663b5a6756375a5b3a2b3a263b2535362b6326532b25175316320321075bab6a721b5a5b3a653b25353626052653250b1b73021306320321021b5a5b370b3b073b2536052653250b1b7306320
private theorem box19941_19_gram224_checked : box19941_19_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram220_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram224_run (by decide +kernel)

def box19941_19_gram220 : Tree 12 := .split 16 0x70b4b073605250b170b4b073a34170b44351a05174baa5b4a1b454b1b051b731 3 11 (-104195473702613) box19941_19_gram221 box19941_19_gram224
private theorem box19941_19_gram220_checked : box19941_19_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram219_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram220_run box19941_19_gram220_left_eq box19941_19_gram220_right_eq box19941_19_gram221_checked box19941_19_gram224_checked

private def box19941_19_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram219_right.bind (run row19941Orientation.signs 20 0x65326320b6a7a6536052653250b16320b073605270814351b3415041a5b487b381b354b1b051b731))).map Grid.toRows)
private def box19941_19_gram225_run0 : Option (Grid 12) := box19941_19_gram225_run0Rows.map Grid.ofRows
private theorem box19941_19_gram225_run0_eq : (box19941_19_gram219_right.bind (run row19941Orientation.signs 20 0x65326320b6a7a6536052653250b16320b073605270814351b3415041a5b487b381b354b1b051b731)) = box19941_19_gram225_run0 := by decide +kernel

private theorem box19941_19_gram225_run : box19941_19_gram219_right.bind (run row19941Orientation.signs 20 0x65326320b6a7a6536052653250b16320b073605270814351b3415041a5b487b381b354b1b051b731) = box19941_19_gram225_run0 :=
  box19941_19_gram225_run0_eq

private def box19941_19_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram225_run0 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram225_left : Option (Grid 12) := box19941_19_gram225_leftRows.map Grid.ofRows
private theorem box19941_19_gram225_left_eq : splitChild? row19941Orientation.signs box19941_19_gram225_run0 0 0 4 11 (58290243255844) false = box19941_19_gram225_left := by decide +kernel

private def box19941_19_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram225_run0 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram225_right : Option (Grid 12) := box19941_19_gram225_rightRows.map Grid.ofRows
private theorem box19941_19_gram225_right_eq : splitChild? row19941Orientation.signs box19941_19_gram225_run0 0 0 4 11 (58290243255844) true = box19941_19_gram225_right := by decide +kernel

private def box19941_19_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram225_left.bind (run row19941Orientation.signs 29 0xa362a34163b0b630b6206320b6a760b4a653b253a2536052b6714351b341a3415341b0415041403164b0612043baa5b4a1b460b454b1b671b341))).map Grid.toRows)
private def box19941_19_gram226_run0 : Option (Grid 12) := box19941_19_gram226_run0Rows.map Grid.ofRows
private theorem box19941_19_gram226_run0_eq : (box19941_19_gram225_left.bind (run row19941Orientation.signs 29 0xa362a34163b0b630b6206320b6a760b4a653b253a2536052b6714351b341a3415341b0415041403164b0612043baa5b4a1b460b454b1b671b341)) = box19941_19_gram226_run0 := by decide +kernel

private theorem box19941_19_gram226_run : box19941_19_gram225_left.bind (run row19941Orientation.signs 29 0xa362a34163b0b630b6206320b6a760b4a653b253a2536052b6714351b341a3415341b0415041403164b0612043baa5b4a1b460b454b1b671b341) = box19941_19_gram226_run0 :=
  box19941_19_gram226_run0_eq

def box19941_19_gram226 : Tree 12 := .close 29 0xa362a34163b0b630b6206320b6a760b4a653b253a2536052b6714351b341a3415341b0415041403164b0612043baa5b4a1b460b454b1b671b341
private theorem box19941_19_gram226_checked : box19941_19_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram225_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram226_run (by decide +kernel)

private def box19941_19_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram225_right.bind (run row19941Orientation.signs 30 0xa36263b060b3a2536052b632b6a76375a6326532b341a34150414031a63043ba637575b4b253a2534351a051b341a34174ba43baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_19_gram227_run0 : Option (Grid 12) := box19941_19_gram227_run0Rows.map Grid.ofRows
private theorem box19941_19_gram227_run0_eq : (box19941_19_gram225_right.bind (run row19941Orientation.signs 30 0xa36263b060b3a2536052b632b6a76375a6326532b341a34150414031a63043ba637575b4b253a2534351a051b341a34174ba43baa5b4a1b454b1b341)) = box19941_19_gram227_run0 := by decide +kernel

private theorem box19941_19_gram227_run : box19941_19_gram225_right.bind (run row19941Orientation.signs 30 0xa36263b060b3a2536052b632b6a76375a6326532b341a34150414031a63043ba637575b4b253a2534351a051b341a34174ba43baa5b4a1b454b1b341) = box19941_19_gram227_run0 :=
  box19941_19_gram227_run0_eq

def box19941_19_gram227 : Tree 12 := .close 30 0xa36263b060b3a2536052b632b6a76375a6326532b341a34150414031a63043ba637575b4b253a2534351a051b341a34174ba43baa5b4a1b454b1b341
private theorem box19941_19_gram227_checked : box19941_19_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram227_run (by decide +kernel)

def box19941_19_gram225 : Tree 12 := .split 20 0x65326320b6a7a6536052653250b16320b073605270814351b3415041a5b487b381b354b1b051b731 4 11 (58290243255844) box19941_19_gram226 box19941_19_gram227
private theorem box19941_19_gram225_checked : box19941_19_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram219_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram225_run box19941_19_gram225_left_eq box19941_19_gram225_right_eq box19941_19_gram226_checked box19941_19_gram227_checked

def box19941_19_gram219 : Tree 12 := .split 3 0x403143baa2b5 1 11 (104195473702612) box19941_19_gram220 box19941_19_gram225
private theorem box19941_19_gram219_checked : box19941_19_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram219_run box19941_19_gram219_left_eq box19941_19_gram219_right_eq box19941_19_gram220_checked box19941_19_gram225_checked

def box19941_19_gram215 : Tree 12 := .split 1 0x81b3 4 11 (46813935644152) box19941_19_gram216 box19941_19_gram219
private theorem box19941_19_gram215_checked : box19941_19_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram215_run box19941_19_gram215_left_eq box19941_19_gram215_right_eq box19941_19_gram216_checked box19941_19_gram219_checked

private def box19941_19_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram214_right.bind (run row19941Orientation.signs 28 0xa362a63263203210a27621b5a2b372b3a653b25353626052a532653250212130321021b5a2b3b25353626532213063203210a2b521b5b253))).map Grid.toRows)
private def box19941_19_gram228_run0 : Option (Grid 12) := box19941_19_gram228_run0Rows.map Grid.ofRows
private theorem box19941_19_gram228_run0_eq : (box19941_19_gram214_right.bind (run row19941Orientation.signs 28 0xa362a63263203210a27621b5a2b372b3a653b25353626052a532653250212130321021b5a2b3b25353626532213063203210a2b521b5b253)) = box19941_19_gram228_run0 := by decide +kernel

private theorem box19941_19_gram228_run : box19941_19_gram214_right.bind (run row19941Orientation.signs 28 0xa362a63263203210a27621b5a2b372b3a653b25353626052a532653250212130321021b5a2b3b25353626532213063203210a2b521b5b253) = box19941_19_gram228_run0 :=
  box19941_19_gram228_run0_eq

def box19941_19_gram228 : Tree 12 := .close 28 0xa362a63263203210a27621b5a2b372b3a653b25353626052a532653250212130321021b5a2b3b25353626532213063203210a2b521b5b253
private theorem box19941_19_gram228_checked : box19941_19_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram214_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram228_run (by decide +kernel)

def box19941_19_gram214 : Tree 12 := .split 6 0xa3414351a1b454b1b251b051 3 11 (-92719166090921) box19941_19_gram215 box19941_19_gram228
theorem box19941_19_gram214_checked : box19941_19_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram196_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram214_run box19941_19_gram214_left_eq box19941_19_gram214_right_eq box19941_19_gram215_checked box19941_19_gram228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
