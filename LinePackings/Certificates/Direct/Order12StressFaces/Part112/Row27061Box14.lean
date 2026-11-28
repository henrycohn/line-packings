module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27061_14_start : Option (Grid 12) := box27061_14_startRows.map Grid.ofRows
private theorem box27061_14_start_eq : (some (angleStart row27061Pattern row27061Cuts (208959985835573, 209329421742506))) = box27061_14_start := by decide +kernel

private def box27061_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_start.bind (run row27061Orientation.signs 11 0x32102160b061a041603161a490a4a964a653a0439041))).map Grid.toRows)
private def box27061_14_gram0_run0 : Option (Grid 12) := box27061_14_gram0_run0Rows.map Grid.ofRows
private theorem box27061_14_gram0_run0_eq : (box27061_14_start.bind (run row27061Orientation.signs 11 0x32102160b061a041603161a490a4a964a653a0439041)) = box27061_14_gram0_run0 := by decide +kernel

private theorem box27061_14_gram0_run : box27061_14_start.bind (run row27061Orientation.signs 11 0x32102160b061a041603161a490a4a964a653a0439041) = box27061_14_gram0_run0 :=
  box27061_14_gram0_run0_eq

private def box27061_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram0_run0 0 0 4 11 (-107278127423016) false).map Grid.toRows)
private def box27061_14_gram0_left : Option (Grid 12) := box27061_14_gram0_leftRows.map Grid.ofRows
private theorem box27061_14_gram0_left_eq : splitChild? row27061Orientation.signs box27061_14_gram0_run0 0 0 4 11 (-107278127423016) false = box27061_14_gram0_left := by decide +kernel

private def box27061_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram0_run0 0 0 4 11 (-107278127423016) true).map Grid.toRows)
private def box27061_14_gram0_right : Option (Grid 12) := box27061_14_gram0_rightRows.map Grid.ofRows
private theorem box27061_14_gram0_right_eq : splitChild? row27061Orientation.signs box27061_14_gram0_run0 0 0 4 11 (-107278127423016) true = box27061_14_gram0_right := by decide +kernel

private def box27061_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram0_left.bind (run row27061Orientation.signs 12 0x40b990b4b4a0a0b4b0949043b4a093b6b3a4b0a4b394b094))).map Grid.toRows)
private def box27061_14_gram1_run0 : Option (Grid 12) := box27061_14_gram1_run0Rows.map Grid.ofRows
private theorem box27061_14_gram1_run0_eq : (box27061_14_gram0_left.bind (run row27061Orientation.signs 12 0x40b990b4b4a0a0b4b0949043b4a093b6b3a4b0a4b394b094)) = box27061_14_gram1_run0 := by decide +kernel

private theorem box27061_14_gram1_run : box27061_14_gram0_left.bind (run row27061Orientation.signs 12 0x40b990b4b4a0a0b4b0949043b4a093b6b3a4b0a4b394b094) = box27061_14_gram1_run0 :=
  box27061_14_gram1_run0_eq

def box27061_14_gram1 : Tree 12 := .close 12 0x40b990b4b4a0a0b4b0949043b4a093b6b3a4b0a4b394b094
private theorem box27061_14_gram1_checked : box27061_14_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_14_gram1_run (by decide +kernel)

private theorem box27061_14_gram2_run : box27061_14_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_14_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_14_gram0_right

private def box27061_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram0_right 0 0 1 11 (78717997288620) false).map Grid.toRows)
private def box27061_14_gram2_left : Option (Grid 12) := box27061_14_gram2_leftRows.map Grid.ofRows
private theorem box27061_14_gram2_left_eq : splitChild? row27061Orientation.signs box27061_14_gram0_right 0 0 1 11 (78717997288620) false = box27061_14_gram2_left := by decide +kernel

private def box27061_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram0_right 0 0 1 11 (78717997288620) true).map Grid.toRows)
private def box27061_14_gram2_right : Option (Grid 12) := box27061_14_gram2_rightRows.map Grid.ofRows
private theorem box27061_14_gram2_right_eq : splitChild? row27061Orientation.signs box27061_14_gram0_right 0 0 1 11 (78717997288620) true = box27061_14_gram2_right := by decide +kernel

private def box27061_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1))).map Grid.toRows)
private def box27061_14_gram3_run0 : Option (Grid 12) := box27061_14_gram3_run0Rows.map Grid.ofRows
private theorem box27061_14_gram3_run0_eq : (box27061_14_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1)) = box27061_14_gram3_run0 := by decide +kernel

private theorem box27061_14_gram3_run : box27061_14_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1) = box27061_14_gram3_run0 :=
  box27061_14_gram3_run0_eq

def box27061_14_gram3 : Tree 12 := .close 2 0xb96496b1
private theorem box27061_14_gram3_checked : box27061_14_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_14_gram3_run (by decide +kernel)

private theorem box27061_14_gram4_run : box27061_14_gram2_right.bind (run row27061Orientation.signs 0 0x0) = box27061_14_gram2_right :=
  run_from_zero row27061Orientation.signs 0 box27061_14_gram2_right

private def box27061_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram2_right 0 0 4 11 (-68028244840863) false).map Grid.toRows)
private def box27061_14_gram4_left : Option (Grid 12) := box27061_14_gram4_leftRows.map Grid.ofRows
private theorem box27061_14_gram4_left_eq : splitChild? row27061Orientation.signs box27061_14_gram2_right 0 0 4 11 (-68028244840863) false = box27061_14_gram4_left := by decide +kernel

private def box27061_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram2_right 0 0 4 11 (-68028244840863) true).map Grid.toRows)
private def box27061_14_gram4_right : Option (Grid 12) := box27061_14_gram4_rightRows.map Grid.ofRows
private theorem box27061_14_gram4_right_eq : splitChild? row27061Orientation.signs box27061_14_gram2_right 0 0 4 11 (-68028244840863) true = box27061_14_gram4_right := by decide +kernel

private def box27061_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram4_left.bind (run row27061Orientation.signs 1 0xb3a4))).map Grid.toRows)
private def box27061_14_gram5_run0 : Option (Grid 12) := box27061_14_gram5_run0Rows.map Grid.ofRows
private theorem box27061_14_gram5_run0_eq : (box27061_14_gram4_left.bind (run row27061Orientation.signs 1 0xb3a4)) = box27061_14_gram5_run0 := by decide +kernel

private theorem box27061_14_gram5_run : box27061_14_gram4_left.bind (run row27061Orientation.signs 1 0xb3a4) = box27061_14_gram5_run0 :=
  box27061_14_gram5_run0_eq

private def box27061_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram5_run0 0 0 1 11 (103687814803575) false).map Grid.toRows)
private def box27061_14_gram5_left : Option (Grid 12) := box27061_14_gram5_leftRows.map Grid.ofRows
private theorem box27061_14_gram5_left_eq : splitChild? row27061Orientation.signs box27061_14_gram5_run0 0 0 1 11 (103687814803575) false = box27061_14_gram5_left := by decide +kernel

private def box27061_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram5_run0 0 0 1 11 (103687814803575) true).map Grid.toRows)
private def box27061_14_gram5_right : Option (Grid 12) := box27061_14_gram5_rightRows.map Grid.ofRows
private theorem box27061_14_gram5_right_eq : splitChild? row27061Orientation.signs box27061_14_gram5_run0 0 0 1 11 (103687814803575) true = box27061_14_gram5_right := by decide +kernel

private def box27061_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram5_left.bind (run row27061Orientation.signs 1 0xb361))).map Grid.toRows)
private def box27061_14_gram6_run0 : Option (Grid 12) := box27061_14_gram6_run0Rows.map Grid.ofRows
private theorem box27061_14_gram6_run0_eq : (box27061_14_gram5_left.bind (run row27061Orientation.signs 1 0xb361)) = box27061_14_gram6_run0 := by decide +kernel

private theorem box27061_14_gram6_run : box27061_14_gram5_left.bind (run row27061Orientation.signs 1 0xb361) = box27061_14_gram6_run0 :=
  box27061_14_gram6_run0_eq

private def box27061_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram6_run0 0 0 4 11 (-87653186131940) false).map Grid.toRows)
private def box27061_14_gram6_left : Option (Grid 12) := box27061_14_gram6_leftRows.map Grid.ofRows
private theorem box27061_14_gram6_left_eq : splitChild? row27061Orientation.signs box27061_14_gram6_run0 0 0 4 11 (-87653186131940) false = box27061_14_gram6_left := by decide +kernel

private def box27061_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_14_gram6_run0 0 0 4 11 (-87653186131940) true).map Grid.toRows)
private def box27061_14_gram6_right : Option (Grid 12) := box27061_14_gram6_rightRows.map Grid.ofRows
private theorem box27061_14_gram6_right_eq : splitChild? row27061Orientation.signs box27061_14_gram6_run0 0 0 4 11 (-87653186131940) true = box27061_14_gram6_right := by decide +kernel

private def box27061_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram6_left.bind (run row27061Orientation.signs 32 0xa287a8b3b8918261a230213091ba32b66394a194b8638163a9b196b1ba918691ba40a140b210a0b461a46394b094a9649143a6b496b4a3b493b490b4b3a4b0a4b394b094))).map Grid.toRows)
private def box27061_14_gram7_run0 : Option (Grid 12) := box27061_14_gram7_run0Rows.map Grid.ofRows
private theorem box27061_14_gram7_run0_eq : (box27061_14_gram6_left.bind (run row27061Orientation.signs 32 0xa287a8b3b8918261a230213091ba32b66394a194b8638163a9b196b1ba918691ba40a140b210a0b461a46394b094a9649143a6b496b4a3b493b490b4b3a4b0a4b394b094)) = box27061_14_gram7_run0 := by decide +kernel

private def box27061_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram7_run0.bind (run row27061Orientation.signs 2 0xa287a8b3))).map Grid.toRows)
private def box27061_14_gram7_run32 : Option (Grid 12) := box27061_14_gram7_run32Rows.map Grid.ofRows
private theorem box27061_14_gram7_run32_eq : (box27061_14_gram7_run0.bind (run row27061Orientation.signs 2 0xa287a8b3)) = box27061_14_gram7_run32 := by decide +kernel

private theorem box27061_14_gram7_run : box27061_14_gram6_left.bind (run row27061Orientation.signs 34 0xa287a8b3b8918261a230213091ba32b66394a194b8638163a9b196b1ba918691ba40a140b210a0b461a46394b094a9649143a6b496b4a3b493b490b4b3a4b0a4b394b094) = box27061_14_gram7_run32 :=
  run_from_eq row27061Orientation.signs 32 2 0xa287a8b3b8918261a230213091ba32b66394a194b8638163a9b196b1ba918691ba40a140b210a0b461a46394b094a9649143a6b496b4a3b493b490b4b3a4b0a4b394b094 box27061_14_gram7_run0_eq (box27061_14_gram7_run32_eq)

def box27061_14_gram7 : Tree 12 := .close 34 0xa287a8b3b8918261a230213091ba32b66394a194b8638163a9b196b1ba918691ba40a140b210a0b461a46394b094a9649143a6b496b4a3b493b490b4b3a4b0a4b394b094
private theorem box27061_14_gram7_checked : box27061_14_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27061_14_gram7_run (by decide +kernel)

private def box27061_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram6_right.bind (run row27061Orientation.signs 10 0xb041b49090b4b09490b1b04190b4b094b043b341))).map Grid.toRows)
private def box27061_14_gram8_run0 : Option (Grid 12) := box27061_14_gram8_run0Rows.map Grid.ofRows
private theorem box27061_14_gram8_run0_eq : (box27061_14_gram6_right.bind (run row27061Orientation.signs 10 0xb041b49090b4b09490b1b04190b4b094b043b341)) = box27061_14_gram8_run0 := by decide +kernel

private theorem box27061_14_gram8_run : box27061_14_gram6_right.bind (run row27061Orientation.signs 10 0xb041b49090b4b09490b1b04190b4b094b043b341) = box27061_14_gram8_run0 :=
  box27061_14_gram8_run0_eq

def box27061_14_gram8 : Tree 12 := .close 10 0xb041b49090b4b09490b1b04190b4b094b043b341
private theorem box27061_14_gram8_checked : box27061_14_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27061_14_gram8_run (by decide +kernel)

def box27061_14_gram6 : Tree 12 := .split 1 0xb361 4 11 (-87653186131940) box27061_14_gram7 box27061_14_gram8
private theorem box27061_14_gram6_checked : box27061_14_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27061_14_gram6_run box27061_14_gram6_left_eq box27061_14_gram6_right_eq box27061_14_gram7_checked box27061_14_gram8_checked

private def box27061_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram5_right.bind (run row27061Orientation.signs 32 0x219882a7a287a8638163a6538691a291829192618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7a29182919261526132619240423021303210b165a19465b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b361b261))).map Grid.toRows)
private def box27061_14_gram9_run0 : Option (Grid 12) := box27061_14_gram9_run0Rows.map Grid.ofRows
private theorem box27061_14_gram9_run0_eq : (box27061_14_gram5_right.bind (run row27061Orientation.signs 32 0x219882a7a287a8638163a6538691a291829192618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7a29182919261526132619240423021303210b165a19465b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b361b261)) = box27061_14_gram9_run0 := by decide +kernel

private def box27061_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram9_run0.bind (run row27061Orientation.signs 27 0x219882a7a287a8638163a6538691a291829192618621632153212130321082a7816352b1a291b2619261326186216321924042302130))).map Grid.toRows)
private def box27061_14_gram9_run32 : Option (Grid 12) := box27061_14_gram9_run32Rows.map Grid.ofRows
private theorem box27061_14_gram9_run32_eq : (box27061_14_gram9_run0.bind (run row27061Orientation.signs 27 0x219882a7a287a8638163a6538691a291829192618621632153212130321082a7816352b1a291b2619261326186216321924042302130)) = box27061_14_gram9_run32 := by decide +kernel

private theorem box27061_14_gram9_run : box27061_14_gram5_right.bind (run row27061Orientation.signs 59 0x219882a7a287a8638163a6538691a291829192618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7a29182919261526132619240423021303210b165a19465b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b361b261) = box27061_14_gram9_run32 :=
  run_from_eq row27061Orientation.signs 32 27 0x219882a7a287a8638163a6538691a291829192618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7a29182919261526132619240423021303210b165a19465b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b361b261 box27061_14_gram9_run0_eq (box27061_14_gram9_run32_eq)

def box27061_14_gram9 : Tree 12 := .close 59 0x219882a7a287a8638163a6538691a291829192618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7a29182919261526132619240423021303210b165a19465b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b361b261
private theorem box27061_14_gram9_checked : box27061_14_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_14_gram9_run (by decide +kernel)

def box27061_14_gram5 : Tree 12 := .split 1 0xb3a4 1 11 (103687814803575) box27061_14_gram6 box27061_14_gram9
private theorem box27061_14_gram5_checked : box27061_14_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_14_gram5_run box27061_14_gram5_left_eq box27061_14_gram5_right_eq box27061_14_gram6_checked box27061_14_gram9_checked

private def box27061_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_14_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4))).map Grid.toRows)
private def box27061_14_gram10_run0 : Option (Grid 12) := box27061_14_gram10_run0Rows.map Grid.ofRows
private theorem box27061_14_gram10_run0_eq : (box27061_14_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4)) = box27061_14_gram10_run0 := by decide +kernel

private theorem box27061_14_gram10_run : box27061_14_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4) = box27061_14_gram10_run0 :=
  box27061_14_gram10_run0_eq

def box27061_14_gram10 : Tree 12 := .close 2 0xb49696b4
private theorem box27061_14_gram10_checked : box27061_14_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_14_gram10_run (by decide +kernel)

def box27061_14_gram4 : Tree 12 := .split 0 0x0 4 11 (-68028244840863) box27061_14_gram5 box27061_14_gram10
private theorem box27061_14_gram4_checked : box27061_14_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_14_gram4_run box27061_14_gram4_left_eq box27061_14_gram4_right_eq box27061_14_gram5_checked box27061_14_gram10_checked

def box27061_14_gram2 : Tree 12 := .split 0 0x0 1 11 (78717997288620) box27061_14_gram3 box27061_14_gram4
private theorem box27061_14_gram2_checked : box27061_14_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_14_gram2_run box27061_14_gram2_left_eq box27061_14_gram2_right_eq box27061_14_gram3_checked box27061_14_gram4_checked

def box27061_14_gram0 : Tree 12 := .split 11 0x32102160b061a041603161a490a4a964a653a0439041 4 11 (-107278127423016) box27061_14_gram1 box27061_14_gram2
private theorem box27061_14_gram0_checked : box27061_14_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_14_start = true :=
  Tree.checkToFrom_split_eq box27061_14_gram0_run box27061_14_gram0_left_eq box27061_14_gram0_right_eq box27061_14_gram1_checked box27061_14_gram2_checked

def box27061_14 : CoherenceTree 12 := .box box27061_14_gram0

theorem box27061_14_checked : box27061_14.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27061_14_gram0)
    box27061_14_start_eq box27061_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
