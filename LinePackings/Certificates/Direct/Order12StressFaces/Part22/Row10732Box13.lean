module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10732_13_start : Option (Grid 12) := box10732_13_startRows.map Grid.ofRows
private theorem box10732_13_start_eq : (some (angleStart row10732Pattern row10732Cuts (208590549928640, 208959985835573))) = box10732_13_start := by decide +kernel

private def box10732_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_start.bind (run row10732Orientation.signs 15 0x439893844398938443989384439893844398a986b194a954908343919371))).map Grid.toRows)
private def box10732_13_gram0_run0 : Option (Grid 12) := box10732_13_gram0_run0Rows.map Grid.ofRows
private theorem box10732_13_gram0_run0_eq : (box10732_13_start.bind (run row10732Orientation.signs 15 0x439893844398938443989384439893844398a986b194a954908343919371)) = box10732_13_gram0_run0 := by decide +kernel

private theorem box10732_13_gram0_run : box10732_13_start.bind (run row10732Orientation.signs 15 0x439893844398938443989384439893844398a986b194a954908343919371) = box10732_13_gram0_run0 :=
  box10732_13_gram0_run0_eq

private def box10732_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram0_run0 0 0 5 10 (104431754789355) false).map Grid.toRows)
private def box10732_13_gram0_left : Option (Grid 12) := box10732_13_gram0_leftRows.map Grid.ofRows
private theorem box10732_13_gram0_left_eq : splitChild? row10732Orientation.signs box10732_13_gram0_run0 0 0 5 10 (104431754789355) false = box10732_13_gram0_left := by decide +kernel

private def box10732_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram0_run0 0 0 5 10 (104431754789355) true).map Grid.toRows)
private def box10732_13_gram0_right : Option (Grid 12) := box10732_13_gram0_rightRows.map Grid.ofRows
private theorem box10732_13_gram0_right_eq : splitChild? row10732Orientation.signs box10732_13_gram0_run0 0 0 5 10 (104431754789355) true = box10732_13_gram0_right := by decide +kernel

private def box10732_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram0_left.bind (run row10732Orientation.signs 9 0x4398a3849384908440314398938443989384))).map Grid.toRows)
private def box10732_13_gram1_run0 : Option (Grid 12) := box10732_13_gram1_run0Rows.map Grid.ofRows
private theorem box10732_13_gram1_run0_eq : (box10732_13_gram0_left.bind (run row10732Orientation.signs 9 0x4398a3849384908440314398938443989384)) = box10732_13_gram1_run0 := by decide +kernel

private theorem box10732_13_gram1_run : box10732_13_gram0_left.bind (run row10732Orientation.signs 9 0x4398a3849384908440314398938443989384) = box10732_13_gram1_run0 :=
  box10732_13_gram1_run0_eq

private def box10732_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram1_run0 0 0 9 10 (129449587584145) false).map Grid.toRows)
private def box10732_13_gram1_left : Option (Grid 12) := box10732_13_gram1_leftRows.map Grid.ofRows
private theorem box10732_13_gram1_left_eq : splitChild? row10732Orientation.signs box10732_13_gram1_run0 0 0 9 10 (129449587584145) false = box10732_13_gram1_left := by decide +kernel

private def box10732_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram1_run0 0 0 9 10 (129449587584145) true).map Grid.toRows)
private def box10732_13_gram1_right : Option (Grid 12) := box10732_13_gram1_rightRows.map Grid.ofRows
private theorem box10732_13_gram1_right_eq : splitChild? row10732Orientation.signs box10732_13_gram1_run0 0 0 9 10 (129449587584145) true = box10732_13_gram1_right := by decide +kernel

private def box10732_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194))).map Grid.toRows)
private def box10732_13_gram2_run0 : Option (Grid 12) := box10732_13_gram2_run0Rows.map Grid.ofRows
private theorem box10732_13_gram2_run0_eq : (box10732_13_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194)) = box10732_13_gram2_run0 := by decide +kernel

private theorem box10732_13_gram2_run : box10732_13_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194) = box10732_13_gram2_run0 :=
  box10732_13_gram2_run0_eq

private def box10732_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram2_run0 0 0 5 10 (66057023445841) false).map Grid.toRows)
private def box10732_13_gram2_left : Option (Grid 12) := box10732_13_gram2_leftRows.map Grid.ofRows
private theorem box10732_13_gram2_left_eq : splitChild? row10732Orientation.signs box10732_13_gram2_run0 0 0 5 10 (66057023445841) false = box10732_13_gram2_left := by decide +kernel

private def box10732_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram2_run0 0 0 5 10 (66057023445841) true).map Grid.toRows)
private def box10732_13_gram2_right : Option (Grid 12) := box10732_13_gram2_rightRows.map Grid.ofRows
private theorem box10732_13_gram2_right_eq : splitChild? row10732Orientation.signs box10732_13_gram2_run0 0 0 5 10 (66057023445841) true = box10732_13_gram2_right := by decide +kernel

private def box10732_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram2_left.bind (run row10732Orientation.signs 11 0xa82082a9a086829592a0854060a8a054a042504242a5))).map Grid.toRows)
private def box10732_13_gram3_run0 : Option (Grid 12) := box10732_13_gram3_run0Rows.map Grid.ofRows
private theorem box10732_13_gram3_run0_eq : (box10732_13_gram2_left.bind (run row10732Orientation.signs 11 0xa82082a9a086829592a0854060a8a054a042504242a5)) = box10732_13_gram3_run0 := by decide +kernel

private theorem box10732_13_gram3_run : box10732_13_gram2_left.bind (run row10732Orientation.signs 11 0xa82082a9a086829592a0854060a8a054a042504242a5) = box10732_13_gram3_run0 :=
  box10732_13_gram3_run0_eq

def box10732_13_gram3 : Tree 12 := .close 11 0xa82082a9a086829592a0854060a8a054a042504242a5
private theorem box10732_13_gram3_checked : box10732_13_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box10732_13_gram3_run (by decide +kernel)

private def box10732_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5))).map Grid.toRows)
private def box10732_13_gram4_run0 : Option (Grid 12) := box10732_13_gram4_run0Rows.map Grid.ofRows
private theorem box10732_13_gram4_run0_eq : (box10732_13_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5)) = box10732_13_gram4_run0 := by decide +kernel

private theorem box10732_13_gram4_run : box10732_13_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5) = box10732_13_gram4_run0 :=
  box10732_13_gram4_run0_eq

private def box10732_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram4_run0 0 0 9 10 (92805343770032) false).map Grid.toRows)
private def box10732_13_gram4_left : Option (Grid 12) := box10732_13_gram4_leftRows.map Grid.ofRows
private theorem box10732_13_gram4_left_eq : splitChild? row10732Orientation.signs box10732_13_gram4_run0 0 0 9 10 (92805343770032) false = box10732_13_gram4_left := by decide +kernel

private def box10732_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram4_run0 0 0 9 10 (92805343770032) true).map Grid.toRows)
private def box10732_13_gram4_right : Option (Grid 12) := box10732_13_gram4_rightRows.map Grid.ofRows
private theorem box10732_13_gram4_right_eq : splitChild? row10732Orientation.signs box10732_13_gram4_run0 0 0 9 10 (92805343770032) true = box10732_13_gram4_right := by decide +kernel

private def box10732_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram4_left.bind (run row10732Orientation.signs 8 0x80a2a082a042a2804280a82082a992a6))).map Grid.toRows)
private def box10732_13_gram5_run0 : Option (Grid 12) := box10732_13_gram5_run0Rows.map Grid.ofRows
private theorem box10732_13_gram5_run0_eq : (box10732_13_gram4_left.bind (run row10732Orientation.signs 8 0x80a2a082a042a2804280a82082a992a6)) = box10732_13_gram5_run0 := by decide +kernel

private theorem box10732_13_gram5_run : box10732_13_gram4_left.bind (run row10732Orientation.signs 8 0x80a2a082a042a2804280a82082a992a6) = box10732_13_gram5_run0 :=
  box10732_13_gram5_run0_eq

def box10732_13_gram5 : Tree 12 := .close 8 0x80a2a082a042a2804280a82082a992a6
private theorem box10732_13_gram5_checked : box10732_13_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box10732_13_gram5_run (by decide +kernel)

private def box10732_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram4_right.bind (run row10732Orientation.signs 14 0x209550a4a08290628062a042504282a082a960a84296a08692a5a894))).map Grid.toRows)
private def box10732_13_gram6_run0 : Option (Grid 12) := box10732_13_gram6_run0Rows.map Grid.ofRows
private theorem box10732_13_gram6_run0_eq : (box10732_13_gram4_right.bind (run row10732Orientation.signs 14 0x209550a4a08290628062a042504282a082a960a84296a08692a5a894)) = box10732_13_gram6_run0 := by decide +kernel

private theorem box10732_13_gram6_run : box10732_13_gram4_right.bind (run row10732Orientation.signs 14 0x209550a4a08290628062a042504282a082a960a84296a08692a5a894) = box10732_13_gram6_run0 :=
  box10732_13_gram6_run0_eq

def box10732_13_gram6 : Tree 12 := .close 14 0x209550a4a08290628062a042504282a082a960a84296a08692a5a894
private theorem box10732_13_gram6_checked : box10732_13_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box10732_13_gram6_run (by decide +kernel)

def box10732_13_gram4 : Tree 12 := .split 9 0x82a58295854060a8a0425042429692a542a5 9 10 (92805343770032) box10732_13_gram5 box10732_13_gram6
private theorem box10732_13_gram4_checked : box10732_13_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box10732_13_gram4_run box10732_13_gram4_left_eq box10732_13_gram4_right_eq box10732_13_gram5_checked box10732_13_gram6_checked

def box10732_13_gram2 : Tree 12 := .split 4 0xa04164a992a6a194 5 10 (66057023445841) box10732_13_gram3 box10732_13_gram4
private theorem box10732_13_gram2_checked : box10732_13_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box10732_13_gram2_run box10732_13_gram2_left_eq box10732_13_gram2_right_eq box10732_13_gram3_checked box10732_13_gram4_checked

private def box10732_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram1_right.bind (run row10732Orientation.signs 6 0xa083a7b9a29692a5a894a394))).map Grid.toRows)
private def box10732_13_gram7_run0 : Option (Grid 12) := box10732_13_gram7_run0Rows.map Grid.ofRows
private theorem box10732_13_gram7_run0_eq : (box10732_13_gram1_right.bind (run row10732Orientation.signs 6 0xa083a7b9a29692a5a894a394)) = box10732_13_gram7_run0 := by decide +kernel

private theorem box10732_13_gram7_run : box10732_13_gram1_right.bind (run row10732Orientation.signs 6 0xa083a7b9a29692a5a894a394) = box10732_13_gram7_run0 :=
  box10732_13_gram7_run0_eq

private def box10732_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram7_run0 0 0 5 10 (66057023445841) false).map Grid.toRows)
private def box10732_13_gram7_left : Option (Grid 12) := box10732_13_gram7_leftRows.map Grid.ofRows
private theorem box10732_13_gram7_left_eq : splitChild? row10732Orientation.signs box10732_13_gram7_run0 0 0 5 10 (66057023445841) false = box10732_13_gram7_left := by decide +kernel

private def box10732_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_13_gram7_run0 0 0 5 10 (66057023445841) true).map Grid.toRows)
private def box10732_13_gram7_right : Option (Grid 12) := box10732_13_gram7_rightRows.map Grid.ofRows
private theorem box10732_13_gram7_right_eq : splitChild? row10732Orientation.signs box10732_13_gram7_run0 0 0 5 10 (66057023445841) true = box10732_13_gram7_right := by decide +kernel

private def box10732_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram7_left.bind (run row10732Orientation.signs 25 0xa520509890a680a6a096a0826082906282a0854060a8829550a2a082854082a58295a0545042854042a55042a29692a542a5))).map Grid.toRows)
private def box10732_13_gram8_run0 : Option (Grid 12) := box10732_13_gram8_run0Rows.map Grid.ofRows
private theorem box10732_13_gram8_run0_eq : (box10732_13_gram7_left.bind (run row10732Orientation.signs 25 0xa520509890a680a6a096a0826082906282a0854060a8829550a2a082854082a58295a0545042854042a55042a29692a542a5)) = box10732_13_gram8_run0 := by decide +kernel

private theorem box10732_13_gram8_run : box10732_13_gram7_left.bind (run row10732Orientation.signs 25 0xa520509890a680a6a096a0826082906282a0854060a8829550a2a082854082a58295a0545042854042a55042a29692a542a5) = box10732_13_gram8_run0 :=
  box10732_13_gram8_run0_eq

def box10732_13_gram8 : Tree 12 := .close 25 0xa520509890a680a6a096a0826082906282a0854060a8829550a2a082854082a58295a0545042854042a55042a29692a542a5
private theorem box10732_13_gram8_checked : box10732_13_gram8.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box10732_13_gram8_run (by decide +kernel)

private def box10732_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram7_right.bind (run row10732Orientation.signs 23 0xa820a296a08682956084a083a0b2b0a2a952b04185a964a9b19797a6a296b9a5b4a5b2a592a5a894a394a954a054))).map Grid.toRows)
private def box10732_13_gram9_run0 : Option (Grid 12) := box10732_13_gram9_run0Rows.map Grid.ofRows
private theorem box10732_13_gram9_run0_eq : (box10732_13_gram7_right.bind (run row10732Orientation.signs 23 0xa820a296a08682956084a083a0b2b0a2a952b04185a964a9b19797a6a296b9a5b4a5b2a592a5a894a394a954a054)) = box10732_13_gram9_run0 := by decide +kernel

private theorem box10732_13_gram9_run : box10732_13_gram7_right.bind (run row10732Orientation.signs 23 0xa820a296a08682956084a083a0b2b0a2a952b04185a964a9b19797a6a296b9a5b4a5b2a592a5a894a394a954a054) = box10732_13_gram9_run0 :=
  box10732_13_gram9_run0_eq

def box10732_13_gram9 : Tree 12 := .close 23 0xa820a296a08682956084a083a0b2b0a2a952b04185a964a9b19797a6a296b9a5b4a5b2a592a5a894a394a954a054
private theorem box10732_13_gram9_checked : box10732_13_gram9.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box10732_13_gram9_run (by decide +kernel)

def box10732_13_gram7 : Tree 12 := .split 6 0xa083a7b9a29692a5a894a394 5 10 (66057023445841) box10732_13_gram8 box10732_13_gram9
private theorem box10732_13_gram7_checked : box10732_13_gram7.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_13_gram7_run box10732_13_gram7_left_eq box10732_13_gram7_right_eq box10732_13_gram8_checked box10732_13_gram9_checked

def box10732_13_gram1 : Tree 12 := .split 9 0x4398a3849384908440314398938443989384 9 10 (129449587584145) box10732_13_gram2 box10732_13_gram7
private theorem box10732_13_gram1_checked : box10732_13_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_13_gram1_run box10732_13_gram1_left_eq box10732_13_gram1_right_eq box10732_13_gram2_checked box10732_13_gram7_checked

private def box10732_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_13_gram0_right.bind (run row10732Orientation.signs 17 0x806282a082a960a88295a894a954a054a042403154ba85974296a2b564a592a542a5))).map Grid.toRows)
private def box10732_13_gram10_run0 : Option (Grid 12) := box10732_13_gram10_run0Rows.map Grid.ofRows
private theorem box10732_13_gram10_run0_eq : (box10732_13_gram0_right.bind (run row10732Orientation.signs 17 0x806282a082a960a88295a894a954a054a042403154ba85974296a2b564a592a542a5)) = box10732_13_gram10_run0 := by decide +kernel

private theorem box10732_13_gram10_run : box10732_13_gram0_right.bind (run row10732Orientation.signs 17 0x806282a082a960a88295a894a954a054a042403154ba85974296a2b564a592a542a5) = box10732_13_gram10_run0 :=
  box10732_13_gram10_run0_eq

def box10732_13_gram10 : Tree 12 := .close 17 0x806282a082a960a88295a894a954a054a042403154ba85974296a2b564a592a542a5
private theorem box10732_13_gram10_checked : box10732_13_gram10.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_13_gram10_run (by decide +kernel)

def box10732_13_gram0 : Tree 12 := .split 15 0x439893844398938443989384439893844398a986b194a954908343919371 5 10 (104431754789355) box10732_13_gram1 box10732_13_gram10
private theorem box10732_13_gram0_checked : box10732_13_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_13_start = true :=
  Tree.checkToFrom_split_eq box10732_13_gram0_run box10732_13_gram0_left_eq box10732_13_gram0_right_eq box10732_13_gram1_checked box10732_13_gram10_checked

def box10732_13 : CoherenceTree 12 := .box box10732_13_gram0

theorem box10732_13_checked : box10732_13.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10732_13_gram0)
    box10732_13_start_eq box10732_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
