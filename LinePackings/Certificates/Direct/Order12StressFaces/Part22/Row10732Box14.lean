module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10732_14_start : Option (Grid 12) := box10732_14_startRows.map Grid.ofRows
private theorem box10732_14_start_eq : (some (angleStart row10732Pattern row10732Cuts (208959985835573, 209329421742506))) = box10732_14_start := by decide +kernel

private def box10732_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_start.bind (run row10732Orientation.signs 14 0x21303210439893844398938443988597a986b194a954908343919371))).map Grid.toRows)
private def box10732_14_gram0_run0 : Option (Grid 12) := box10732_14_gram0_run0Rows.map Grid.ofRows
private theorem box10732_14_gram0_run0_eq : (box10732_14_start.bind (run row10732Orientation.signs 14 0x21303210439893844398938443988597a986b194a954908343919371)) = box10732_14_gram0_run0 := by decide +kernel

private theorem box10732_14_gram0_run : box10732_14_start.bind (run row10732Orientation.signs 14 0x21303210439893844398938443988597a986b194a954908343919371) = box10732_14_gram0_run0 :=
  box10732_14_gram0_run0_eq

private def box10732_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram0_run0 0 0 5 10 (104483568832650) false).map Grid.toRows)
private def box10732_14_gram0_left : Option (Grid 12) := box10732_14_gram0_leftRows.map Grid.ofRows
private theorem box10732_14_gram0_left_eq : splitChild? row10732Orientation.signs box10732_14_gram0_run0 0 0 5 10 (104483568832650) false = box10732_14_gram0_left := by decide +kernel

private def box10732_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram0_run0 0 0 5 10 (104483568832650) true).map Grid.toRows)
private def box10732_14_gram0_right : Option (Grid 12) := box10732_14_gram0_rightRows.map Grid.ofRows
private theorem box10732_14_gram0_right_eq : splitChild? row10732Orientation.signs box10732_14_gram0_run0 0 0 5 10 (104483568832650) true = box10732_14_gram0_right := by decide +kernel

private def box10732_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram0_left.bind (run row10732Orientation.signs 9 0x40314398a384938490848793403143989384))).map Grid.toRows)
private def box10732_14_gram1_run0 : Option (Grid 12) := box10732_14_gram1_run0Rows.map Grid.ofRows
private theorem box10732_14_gram1_run0_eq : (box10732_14_gram0_left.bind (run row10732Orientation.signs 9 0x40314398a384938490848793403143989384)) = box10732_14_gram1_run0 := by decide +kernel

private theorem box10732_14_gram1_run : box10732_14_gram0_left.bind (run row10732Orientation.signs 9 0x40314398a384938490848793403143989384) = box10732_14_gram1_run0 :=
  box10732_14_gram1_run0_eq

private def box10732_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram1_run0 0 0 9 10 (129428356423446) false).map Grid.toRows)
private def box10732_14_gram1_left : Option (Grid 12) := box10732_14_gram1_leftRows.map Grid.ofRows
private theorem box10732_14_gram1_left_eq : splitChild? row10732Orientation.signs box10732_14_gram1_run0 0 0 9 10 (129428356423446) false = box10732_14_gram1_left := by decide +kernel

private def box10732_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram1_run0 0 0 9 10 (129428356423446) true).map Grid.toRows)
private def box10732_14_gram1_right : Option (Grid 12) := box10732_14_gram1_rightRows.map Grid.ofRows
private theorem box10732_14_gram1_right_eq : splitChild? row10732Orientation.signs box10732_14_gram1_run0 0 0 9 10 (129428356423446) true = box10732_14_gram1_right := by decide +kernel

private def box10732_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194))).map Grid.toRows)
private def box10732_14_gram2_run0 : Option (Grid 12) := box10732_14_gram2_run0Rows.map Grid.ofRows
private theorem box10732_14_gram2_run0_eq : (box10732_14_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194)) = box10732_14_gram2_run0 := by decide +kernel

private theorem box10732_14_gram2_run : box10732_14_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194) = box10732_14_gram2_run0 :=
  box10732_14_gram2_run0_eq

private def box10732_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram2_run0 0 0 5 10 (66630965545680) false).map Grid.toRows)
private def box10732_14_gram2_left : Option (Grid 12) := box10732_14_gram2_leftRows.map Grid.ofRows
private theorem box10732_14_gram2_left_eq : splitChild? row10732Orientation.signs box10732_14_gram2_run0 0 0 5 10 (66630965545680) false = box10732_14_gram2_left := by decide +kernel

private def box10732_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram2_run0 0 0 5 10 (66630965545680) true).map Grid.toRows)
private def box10732_14_gram2_right : Option (Grid 12) := box10732_14_gram2_rightRows.map Grid.ofRows
private theorem box10732_14_gram2_right_eq : splitChild? row10732Orientation.signs box10732_14_gram2_run0 0 0 5 10 (66630965545680) true = box10732_14_gram2_right := by decide +kernel

private def box10732_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram2_left.bind (run row10732Orientation.signs 12 0xa82082a9a086829592a0854060a8a0549052a042504242a5))).map Grid.toRows)
private def box10732_14_gram3_run0 : Option (Grid 12) := box10732_14_gram3_run0Rows.map Grid.ofRows
private theorem box10732_14_gram3_run0_eq : (box10732_14_gram2_left.bind (run row10732Orientation.signs 12 0xa82082a9a086829592a0854060a8a0549052a042504242a5)) = box10732_14_gram3_run0 := by decide +kernel

private theorem box10732_14_gram3_run : box10732_14_gram2_left.bind (run row10732Orientation.signs 12 0xa82082a9a086829592a0854060a8a0549052a042504242a5) = box10732_14_gram3_run0 :=
  box10732_14_gram3_run0_eq

def box10732_14_gram3 : Tree 12 := .close 12 0xa82082a9a086829592a0854060a8a0549052a042504242a5
private theorem box10732_14_gram3_checked : box10732_14_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box10732_14_gram3_run (by decide +kernel)

private def box10732_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5))).map Grid.toRows)
private def box10732_14_gram4_run0 : Option (Grid 12) := box10732_14_gram4_run0Rows.map Grid.ofRows
private theorem box10732_14_gram4_run0_eq : (box10732_14_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5)) = box10732_14_gram4_run0 := by decide +kernel

private theorem box10732_14_gram4_run : box10732_14_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5) = box10732_14_gram4_run0 :=
  box10732_14_gram4_run0_eq

private def box10732_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram4_run0 0 0 9 10 (93251511405726) false).map Grid.toRows)
private def box10732_14_gram4_left : Option (Grid 12) := box10732_14_gram4_leftRows.map Grid.ofRows
private theorem box10732_14_gram4_left_eq : splitChild? row10732Orientation.signs box10732_14_gram4_run0 0 0 9 10 (93251511405726) false = box10732_14_gram4_left := by decide +kernel

private def box10732_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram4_run0 0 0 9 10 (93251511405726) true).map Grid.toRows)
private def box10732_14_gram4_right : Option (Grid 12) := box10732_14_gram4_rightRows.map Grid.ofRows
private theorem box10732_14_gram4_right_eq : splitChild? row10732Orientation.signs box10732_14_gram4_run0 0 0 9 10 (93251511405726) true = box10732_14_gram4_right := by decide +kernel

private def box10732_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram4_left.bind (run row10732Orientation.signs 7 0x806282a086a982a960a8a894a094))).map Grid.toRows)
private def box10732_14_gram5_run0 : Option (Grid 12) := box10732_14_gram5_run0Rows.map Grid.ofRows
private theorem box10732_14_gram5_run0_eq : (box10732_14_gram4_left.bind (run row10732Orientation.signs 7 0x806282a086a982a960a8a894a094)) = box10732_14_gram5_run0 := by decide +kernel

private theorem box10732_14_gram5_run : box10732_14_gram4_left.bind (run row10732Orientation.signs 7 0x806282a086a982a960a8a894a094) = box10732_14_gram5_run0 :=
  box10732_14_gram5_run0_eq

def box10732_14_gram5 : Tree 12 := .close 7 0x806282a086a982a960a8a894a094
private theorem box10732_14_gram5_checked : box10732_14_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box10732_14_gram5_run (by decide +kernel)

private def box10732_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram4_right.bind (run row10732Orientation.signs 10 0x20a8a286a082a04282a082a94296a08692a5a894))).map Grid.toRows)
private def box10732_14_gram6_run0 : Option (Grid 12) := box10732_14_gram6_run0Rows.map Grid.ofRows
private theorem box10732_14_gram6_run0_eq : (box10732_14_gram4_right.bind (run row10732Orientation.signs 10 0x20a8a286a082a04282a082a94296a08692a5a894)) = box10732_14_gram6_run0 := by decide +kernel

private theorem box10732_14_gram6_run : box10732_14_gram4_right.bind (run row10732Orientation.signs 10 0x20a8a286a082a04282a082a94296a08692a5a894) = box10732_14_gram6_run0 :=
  box10732_14_gram6_run0_eq

def box10732_14_gram6 : Tree 12 := .close 10 0x20a8a286a082a04282a082a94296a08692a5a894
private theorem box10732_14_gram6_checked : box10732_14_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box10732_14_gram6_run (by decide +kernel)

def box10732_14_gram4 : Tree 12 := .split 9 0x82a58295854060a8a0425042429692a542a5 9 10 (93251511405726) box10732_14_gram5 box10732_14_gram6
private theorem box10732_14_gram4_checked : box10732_14_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box10732_14_gram4_run box10732_14_gram4_left_eq box10732_14_gram4_right_eq box10732_14_gram5_checked box10732_14_gram6_checked

def box10732_14_gram2 : Tree 12 := .split 4 0xa04164a992a6a194 5 10 (66630965545680) box10732_14_gram3 box10732_14_gram4
private theorem box10732_14_gram2_checked : box10732_14_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box10732_14_gram2_run box10732_14_gram2_left_eq box10732_14_gram2_right_eq box10732_14_gram3_checked box10732_14_gram4_checked

private def box10732_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram1_right.bind (run row10732Orientation.signs 5 0xa093a7b9a29692a5a394))).map Grid.toRows)
private def box10732_14_gram7_run0 : Option (Grid 12) := box10732_14_gram7_run0Rows.map Grid.ofRows
private theorem box10732_14_gram7_run0_eq : (box10732_14_gram1_right.bind (run row10732Orientation.signs 5 0xa093a7b9a29692a5a394)) = box10732_14_gram7_run0 := by decide +kernel

private theorem box10732_14_gram7_run : box10732_14_gram1_right.bind (run row10732Orientation.signs 5 0xa093a7b9a29692a5a394) = box10732_14_gram7_run0 :=
  box10732_14_gram7_run0_eq

private def box10732_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram7_run0 0 0 5 10 (66630965545680) false).map Grid.toRows)
private def box10732_14_gram7_left : Option (Grid 12) := box10732_14_gram7_leftRows.map Grid.ofRows
private theorem box10732_14_gram7_left_eq : splitChild? row10732Orientation.signs box10732_14_gram7_run0 0 0 5 10 (66630965545680) false = box10732_14_gram7_left := by decide +kernel

private def box10732_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram7_run0 0 0 5 10 (66630965545680) true).map Grid.toRows)
private def box10732_14_gram7_right : Option (Grid 12) := box10732_14_gram7_rightRows.map Grid.ofRows
private theorem box10732_14_gram7_right_eq : splitChild? row10732Orientation.signs box10732_14_gram7_run0 0 0 5 10 (66630965545680) true = box10732_14_gram7_right := by decide +kernel

private def box10732_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram7_left.bind (run row10732Orientation.signs 5 0x82958540a054504242a5))).map Grid.toRows)
private def box10732_14_gram8_run0 : Option (Grid 12) := box10732_14_gram8_run0Rows.map Grid.ofRows
private theorem box10732_14_gram8_run0_eq : (box10732_14_gram7_left.bind (run row10732Orientation.signs 5 0x82958540a054504242a5)) = box10732_14_gram8_run0 := by decide +kernel

private theorem box10732_14_gram8_run : box10732_14_gram7_left.bind (run row10732Orientation.signs 5 0x82958540a054504242a5) = box10732_14_gram8_run0 :=
  box10732_14_gram8_run0_eq

private def box10732_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram8_run0 0 0 9 10 (165605201441165) false).map Grid.toRows)
private def box10732_14_gram8_left : Option (Grid 12) := box10732_14_gram8_leftRows.map Grid.ofRows
private theorem box10732_14_gram8_left_eq : splitChild? row10732Orientation.signs box10732_14_gram8_run0 0 0 9 10 (165605201441165) false = box10732_14_gram8_left := by decide +kernel

private def box10732_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_14_gram8_run0 0 0 9 10 (165605201441165) true).map Grid.toRows)
private def box10732_14_gram8_right : Option (Grid 12) := box10732_14_gram8_rightRows.map Grid.ofRows
private theorem box10732_14_gram8_right_eq : splitChild? row10732Orientation.signs box10732_14_gram8_run0 0 0 9 10 (165605201441165) true = box10732_14_gram8_right := by decide +kernel

private def box10732_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram8_left.bind (run row10732Orientation.signs 9 0x409890a680a6a082906282a060a8a894a094))).map Grid.toRows)
private def box10732_14_gram9_run0 : Option (Grid 12) := box10732_14_gram9_run0Rows.map Grid.ofRows
private theorem box10732_14_gram9_run0_eq : (box10732_14_gram8_left.bind (run row10732Orientation.signs 9 0x409890a680a6a082906282a060a8a894a094)) = box10732_14_gram9_run0 := by decide +kernel

private theorem box10732_14_gram9_run : box10732_14_gram8_left.bind (run row10732Orientation.signs 9 0x409890a680a6a082906282a060a8a894a094) = box10732_14_gram9_run0 :=
  box10732_14_gram9_run0_eq

def box10732_14_gram9 : Tree 12 := .close 9 0x409890a680a6a082906282a060a8a894a094
private theorem box10732_14_gram9_checked : box10732_14_gram9.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box10732_14_gram9_run (by decide +kernel)

private def box10732_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram8_right.bind (run row10732Orientation.signs 12 0x409890a6a09680946092a082906282a060a892a582a5a894))).map Grid.toRows)
private def box10732_14_gram10_run0 : Option (Grid 12) := box10732_14_gram10_run0Rows.map Grid.ofRows
private theorem box10732_14_gram10_run0_eq : (box10732_14_gram8_right.bind (run row10732Orientation.signs 12 0x409890a6a09680946092a082906282a060a892a582a5a894)) = box10732_14_gram10_run0 := by decide +kernel

private theorem box10732_14_gram10_run : box10732_14_gram8_right.bind (run row10732Orientation.signs 12 0x409890a6a09680946092a082906282a060a892a582a5a894) = box10732_14_gram10_run0 :=
  box10732_14_gram10_run0_eq

def box10732_14_gram10 : Tree 12 := .close 12 0x409890a6a09680946092a082906282a060a892a582a5a894
private theorem box10732_14_gram10_checked : box10732_14_gram10.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box10732_14_gram10_run (by decide +kernel)

def box10732_14_gram8 : Tree 12 := .split 5 0x82958540a054504242a5 9 10 (165605201441165) box10732_14_gram9 box10732_14_gram10
private theorem box10732_14_gram8_checked : box10732_14_gram8.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box10732_14_gram8_run box10732_14_gram8_left_eq box10732_14_gram8_right_eq box10732_14_gram9_checked box10732_14_gram10_checked

private def box10732_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram7_right.bind (run row10732Orientation.signs 32 0x408280624031432182a0a280324042302130a8204320321021b942a932a860a8a3b7b397b197938797a687a6a2964296a096b2a58295a894a79460848793a083a0b2b0a29062a952b04185a964a993a860a87498a3b7b397b19797a687a674a6a296b9a5b4a564a5b2a592a542a5a894a394a954a054))).map Grid.toRows)
private def box10732_14_gram11_run0 : Option (Grid 12) := box10732_14_gram11_run0Rows.map Grid.ofRows
private theorem box10732_14_gram11_run0_eq : (box10732_14_gram7_right.bind (run row10732Orientation.signs 32 0x408280624031432182a0a280324042302130a8204320321021b942a932a860a8a3b7b397b197938797a687a6a2964296a096b2a58295a894a79460848793a083a0b2b0a29062a952b04185a964a993a860a87498a3b7b397b19797a687a674a6a296b9a5b4a564a5b2a592a542a5a894a394a954a054)) = box10732_14_gram11_run0 := by decide +kernel

private def box10732_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram11_run0.bind (run row10732Orientation.signs 27 0x408280624031432182a0a280324042302130a8204320321021b942a932a860a8a3b7b397b197938797a687a6a2964296a096b2a58295))).map Grid.toRows)
private def box10732_14_gram11_run32 : Option (Grid 12) := box10732_14_gram11_run32Rows.map Grid.ofRows
private theorem box10732_14_gram11_run32_eq : (box10732_14_gram11_run0.bind (run row10732Orientation.signs 27 0x408280624031432182a0a280324042302130a8204320321021b942a932a860a8a3b7b397b197938797a687a6a2964296a096b2a58295)) = box10732_14_gram11_run32 := by decide +kernel

private theorem box10732_14_gram11_run : box10732_14_gram7_right.bind (run row10732Orientation.signs 59 0x408280624031432182a0a280324042302130a8204320321021b942a932a860a8a3b7b397b197938797a687a6a2964296a096b2a58295a894a79460848793a083a0b2b0a29062a952b04185a964a993a860a87498a3b7b397b19797a687a674a6a296b9a5b4a564a5b2a592a542a5a894a394a954a054) = box10732_14_gram11_run32 :=
  run_from_eq row10732Orientation.signs 32 27 0x408280624031432182a0a280324042302130a8204320321021b942a932a860a8a3b7b397b197938797a687a6a2964296a096b2a58295a894a79460848793a083a0b2b0a29062a952b04185a964a993a860a87498a3b7b397b19797a687a674a6a296b9a5b4a564a5b2a592a542a5a894a394a954a054 box10732_14_gram11_run0_eq (box10732_14_gram11_run32_eq)

def box10732_14_gram11 : Tree 12 := .close 59 0x408280624031432182a0a280324042302130a8204320321021b942a932a860a8a3b7b397b197938797a687a6a2964296a096b2a58295a894a79460848793a083a0b2b0a29062a952b04185a964a993a860a87498a3b7b397b19797a687a674a6a296b9a5b4a564a5b2a592a542a5a894a394a954a054
private theorem box10732_14_gram11_checked : box10732_14_gram11.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box10732_14_gram11_run (by decide +kernel)

def box10732_14_gram7 : Tree 12 := .split 5 0xa093a7b9a29692a5a394 5 10 (66630965545680) box10732_14_gram8 box10732_14_gram11
private theorem box10732_14_gram7_checked : box10732_14_gram7.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_14_gram7_run box10732_14_gram7_left_eq box10732_14_gram7_right_eq box10732_14_gram8_checked box10732_14_gram11_checked

def box10732_14_gram1 : Tree 12 := .split 9 0x40314398a384938490848793403143989384 9 10 (129428356423446) box10732_14_gram2 box10732_14_gram7
private theorem box10732_14_gram1_checked : box10732_14_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_14_gram1_run box10732_14_gram1_left_eq box10732_14_gram1_right_eq box10732_14_gram2_checked box10732_14_gram7_checked

private def box10732_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_14_gram0_right.bind (run row10732Orientation.signs 16 0xa82082a9a894a954a054a042403154ba4296a2b564a592a542a58295926565a2))).map Grid.toRows)
private def box10732_14_gram12_run0 : Option (Grid 12) := box10732_14_gram12_run0Rows.map Grid.ofRows
private theorem box10732_14_gram12_run0_eq : (box10732_14_gram0_right.bind (run row10732Orientation.signs 16 0xa82082a9a894a954a054a042403154ba4296a2b564a592a542a58295926565a2)) = box10732_14_gram12_run0 := by decide +kernel

private theorem box10732_14_gram12_run : box10732_14_gram0_right.bind (run row10732Orientation.signs 16 0xa82082a9a894a954a054a042403154ba4296a2b564a592a542a58295926565a2) = box10732_14_gram12_run0 :=
  box10732_14_gram12_run0_eq

def box10732_14_gram12 : Tree 12 := .close 16 0xa82082a9a894a954a054a042403154ba4296a2b564a592a542a58295926565a2
private theorem box10732_14_gram12_checked : box10732_14_gram12.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_14_gram12_run (by decide +kernel)

def box10732_14_gram0 : Tree 12 := .split 14 0x21303210439893844398938443988597a986b194a954908343919371 5 10 (104483568832650) box10732_14_gram1 box10732_14_gram12
private theorem box10732_14_gram0_checked : box10732_14_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_14_start = true :=
  Tree.checkToFrom_split_eq box10732_14_gram0_run box10732_14_gram0_left_eq box10732_14_gram0_right_eq box10732_14_gram1_checked box10732_14_gram12_checked

def box10732_14 : CoherenceTree 12 := .box box10732_14_gram0

theorem box10732_14_checked : box10732_14.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10732_14_gram0)
    box10732_14_start_eq box10732_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
