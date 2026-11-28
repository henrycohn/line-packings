module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10732_12_start : Option (Grid 12) := box10732_12_startRows.map Grid.ofRows
private theorem box10732_12_start_eq : (some (angleStart row10732Pattern row10732Cuts (208221114021707, 208590549928640))) = box10732_12_start := by decide +kernel

private def box10732_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_start.bind (run row10732Orientation.signs 12 0x43989384439893844398a986b194a954908343919371a041))).map Grid.toRows)
private def box10732_12_gram0_run0 : Option (Grid 12) := box10732_12_gram0_run0Rows.map Grid.ofRows
private theorem box10732_12_gram0_run0_eq : (box10732_12_start.bind (run row10732Orientation.signs 12 0x43989384439893844398a986b194a954908343919371a041)) = box10732_12_gram0_run0 := by decide +kernel

private theorem box10732_12_gram0_run : box10732_12_start.bind (run row10732Orientation.signs 12 0x43989384439893844398a986b194a954908343919371a041) = box10732_12_gram0_run0 :=
  box10732_12_gram0_run0_eq

private def box10732_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram0_run0 0 0 5 10 (104240078244291) false).map Grid.toRows)
private def box10732_12_gram0_left : Option (Grid 12) := box10732_12_gram0_leftRows.map Grid.ofRows
private theorem box10732_12_gram0_left_eq : splitChild? row10732Orientation.signs box10732_12_gram0_run0 0 0 5 10 (104240078244291) false = box10732_12_gram0_left := by decide +kernel

private def box10732_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram0_run0 0 0 5 10 (104240078244291) true).map Grid.toRows)
private def box10732_12_gram0_right : Option (Grid 12) := box10732_12_gram0_rightRows.map Grid.ofRows
private theorem box10732_12_gram0_right_eq : splitChild? row10732Orientation.signs box10732_12_gram0_run0 0 0 5 10 (104240078244291) true = box10732_12_gram0_right := by decide +kernel

private def box10732_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram0_left.bind (run row10732Orientation.signs 8 0x40314398a38493849084403143989384))).map Grid.toRows)
private def box10732_12_gram1_run0 : Option (Grid 12) := box10732_12_gram1_run0Rows.map Grid.ofRows
private theorem box10732_12_gram1_run0_eq : (box10732_12_gram0_left.bind (run row10732Orientation.signs 8 0x40314398a38493849084403143989384)) = box10732_12_gram1_run0 := by decide +kernel

private theorem box10732_12_gram1_run : box10732_12_gram0_left.bind (run row10732Orientation.signs 8 0x40314398a38493849084403143989384) = box10732_12_gram1_run0 :=
  box10732_12_gram1_run0_eq

private def box10732_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram1_run0 0 0 9 10 (129464795569416) false).map Grid.toRows)
private def box10732_12_gram1_left : Option (Grid 12) := box10732_12_gram1_leftRows.map Grid.ofRows
private theorem box10732_12_gram1_left_eq : splitChild? row10732Orientation.signs box10732_12_gram1_run0 0 0 9 10 (129464795569416) false = box10732_12_gram1_left := by decide +kernel

private def box10732_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram1_run0 0 0 9 10 (129464795569416) true).map Grid.toRows)
private def box10732_12_gram1_right : Option (Grid 12) := box10732_12_gram1_rightRows.map Grid.ofRows
private theorem box10732_12_gram1_right_eq : splitChild? row10732Orientation.signs box10732_12_gram1_run0 0 0 9 10 (129464795569416) true = box10732_12_gram1_right := by decide +kernel

private def box10732_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194))).map Grid.toRows)
private def box10732_12_gram2_run0 : Option (Grid 12) := box10732_12_gram2_run0Rows.map Grid.ofRows
private theorem box10732_12_gram2_run0_eq : (box10732_12_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194)) = box10732_12_gram2_run0 := by decide +kernel

private theorem box10732_12_gram2_run : box10732_12_gram1_left.bind (run row10732Orientation.signs 4 0xa04164a992a6a194) = box10732_12_gram2_run0 :=
  box10732_12_gram2_run0_eq

private def box10732_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram2_run0 0 0 5 10 (65414119864374) false).map Grid.toRows)
private def box10732_12_gram2_left : Option (Grid 12) := box10732_12_gram2_leftRows.map Grid.ofRows
private theorem box10732_12_gram2_left_eq : splitChild? row10732Orientation.signs box10732_12_gram2_run0 0 0 5 10 (65414119864374) false = box10732_12_gram2_left := by decide +kernel

private def box10732_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram2_run0 0 0 5 10 (65414119864374) true).map Grid.toRows)
private def box10732_12_gram2_right : Option (Grid 12) := box10732_12_gram2_rightRows.map Grid.ofRows
private theorem box10732_12_gram2_right_eq : splitChild? row10732Orientation.signs box10732_12_gram2_run0 0 0 5 10 (65414119864374) true = box10732_12_gram2_right := by decide +kernel

private def box10732_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram2_left.bind (run row10732Orientation.signs 13 0x5098809450a2a092906292a0854060a8a0549052a042504242a5))).map Grid.toRows)
private def box10732_12_gram3_run0 : Option (Grid 12) := box10732_12_gram3_run0Rows.map Grid.ofRows
private theorem box10732_12_gram3_run0_eq : (box10732_12_gram2_left.bind (run row10732Orientation.signs 13 0x5098809450a2a092906292a0854060a8a0549052a042504242a5)) = box10732_12_gram3_run0 := by decide +kernel

private theorem box10732_12_gram3_run : box10732_12_gram2_left.bind (run row10732Orientation.signs 13 0x5098809450a2a092906292a0854060a8a0549052a042504242a5) = box10732_12_gram3_run0 :=
  box10732_12_gram3_run0_eq

def box10732_12_gram3 : Tree 12 := .close 13 0x5098809450a2a092906292a0854060a8a0549052a042504242a5
private theorem box10732_12_gram3_checked : box10732_12_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box10732_12_gram3_run (by decide +kernel)

private def box10732_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5))).map Grid.toRows)
private def box10732_12_gram4_run0 : Option (Grid 12) := box10732_12_gram4_run0Rows.map Grid.ofRows
private theorem box10732_12_gram4_run0_eq : (box10732_12_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5)) = box10732_12_gram4_run0 := by decide +kernel

private theorem box10732_12_gram4_run : box10732_12_gram2_right.bind (run row10732Orientation.signs 9 0x82a58295854060a8a0425042429692a542a5) = box10732_12_gram4_run0 :=
  box10732_12_gram4_run0_eq

private def box10732_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram4_run0 0 0 9 10 (92357034943677) false).map Grid.toRows)
private def box10732_12_gram4_left : Option (Grid 12) := box10732_12_gram4_leftRows.map Grid.ofRows
private theorem box10732_12_gram4_left_eq : splitChild? row10732Orientation.signs box10732_12_gram4_run0 0 0 9 10 (92357034943677) false = box10732_12_gram4_left := by decide +kernel

private def box10732_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram4_run0 0 0 9 10 (92357034943677) true).map Grid.toRows)
private def box10732_12_gram4_right : Option (Grid 12) := box10732_12_gram4_rightRows.map Grid.ofRows
private theorem box10732_12_gram4_right_eq : splitChild? row10732Orientation.signs box10732_12_gram4_run0 0 0 9 10 (92357034943677) true = box10732_12_gram4_right := by decide +kernel

private def box10732_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram4_left.bind (run row10732Orientation.signs 7 0x80a2a082a042a2804280a82082a9))).map Grid.toRows)
private def box10732_12_gram5_run0 : Option (Grid 12) := box10732_12_gram5_run0Rows.map Grid.ofRows
private theorem box10732_12_gram5_run0_eq : (box10732_12_gram4_left.bind (run row10732Orientation.signs 7 0x80a2a082a042a2804280a82082a9)) = box10732_12_gram5_run0 := by decide +kernel

private theorem box10732_12_gram5_run : box10732_12_gram4_left.bind (run row10732Orientation.signs 7 0x80a2a082a042a2804280a82082a9) = box10732_12_gram5_run0 :=
  box10732_12_gram5_run0_eq

def box10732_12_gram5 : Tree 12 := .close 7 0x80a2a082a042a2804280a82082a9
private theorem box10732_12_gram5_checked : box10732_12_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10732_12_gram5_run (by decide +kernel)

private def box10732_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram4_right.bind (run row10732Orientation.signs 14 0x60a440a2a08260828062a04282a0a28064a982a94296a08692a5a894))).map Grid.toRows)
private def box10732_12_gram6_run0 : Option (Grid 12) := box10732_12_gram6_run0Rows.map Grid.ofRows
private theorem box10732_12_gram6_run0_eq : (box10732_12_gram4_right.bind (run row10732Orientation.signs 14 0x60a440a2a08260828062a04282a0a28064a982a94296a08692a5a894)) = box10732_12_gram6_run0 := by decide +kernel

private theorem box10732_12_gram6_run : box10732_12_gram4_right.bind (run row10732Orientation.signs 14 0x60a440a2a08260828062a04282a0a28064a982a94296a08692a5a894) = box10732_12_gram6_run0 :=
  box10732_12_gram6_run0_eq

def box10732_12_gram6 : Tree 12 := .close 14 0x60a440a2a08260828062a04282a0a28064a982a94296a08692a5a894
private theorem box10732_12_gram6_checked : box10732_12_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box10732_12_gram6_run (by decide +kernel)

def box10732_12_gram4 : Tree 12 := .split 9 0x82a58295854060a8a0425042429692a542a5 9 10 (92357034943677) box10732_12_gram5 box10732_12_gram6
private theorem box10732_12_gram4_checked : box10732_12_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box10732_12_gram4_run box10732_12_gram4_left_eq box10732_12_gram4_right_eq box10732_12_gram5_checked box10732_12_gram6_checked

def box10732_12_gram2 : Tree 12 := .split 4 0xa04164a992a6a194 5 10 (65414119864374) box10732_12_gram3 box10732_12_gram4
private theorem box10732_12_gram2_checked : box10732_12_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box10732_12_gram2_run box10732_12_gram2_left_eq box10732_12_gram2_right_eq box10732_12_gram3_checked box10732_12_gram4_checked

private def box10732_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram1_right.bind (run row10732Orientation.signs 4 0xa083a7b9a894a394))).map Grid.toRows)
private def box10732_12_gram7_run0 : Option (Grid 12) := box10732_12_gram7_run0Rows.map Grid.ofRows
private theorem box10732_12_gram7_run0_eq : (box10732_12_gram1_right.bind (run row10732Orientation.signs 4 0xa083a7b9a894a394)) = box10732_12_gram7_run0 := by decide +kernel

private theorem box10732_12_gram7_run : box10732_12_gram1_right.bind (run row10732Orientation.signs 4 0xa083a7b9a894a394) = box10732_12_gram7_run0 :=
  box10732_12_gram7_run0_eq

private def box10732_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram7_run0 0 0 5 10 (65414119864374) false).map Grid.toRows)
private def box10732_12_gram7_left : Option (Grid 12) := box10732_12_gram7_leftRows.map Grid.ofRows
private theorem box10732_12_gram7_left_eq : splitChild? row10732Orientation.signs box10732_12_gram7_run0 0 0 5 10 (65414119864374) false = box10732_12_gram7_left := by decide +kernel

private def box10732_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_12_gram7_run0 0 0 5 10 (65414119864374) true).map Grid.toRows)
private def box10732_12_gram7_right : Option (Grid 12) := box10732_12_gram7_rightRows.map Grid.ofRows
private theorem box10732_12_gram7_right_eq : splitChild? row10732Orientation.signs box10732_12_gram7_run0 0 0 5 10 (65414119864374) true = box10732_12_gram7_right := by decide +kernel

private def box10732_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram7_left.bind (run row10732Orientation.signs 21 0x409890a680a6a082608260a8a2868295a08282a0854082a58295a0545042854042a55042a29692a542a5))).map Grid.toRows)
private def box10732_12_gram8_run0 : Option (Grid 12) := box10732_12_gram8_run0Rows.map Grid.ofRows
private theorem box10732_12_gram8_run0_eq : (box10732_12_gram7_left.bind (run row10732Orientation.signs 21 0x409890a680a6a082608260a8a2868295a08282a0854082a58295a0545042854042a55042a29692a542a5)) = box10732_12_gram8_run0 := by decide +kernel

private theorem box10732_12_gram8_run : box10732_12_gram7_left.bind (run row10732Orientation.signs 21 0x409890a680a6a082608260a8a2868295a08282a0854082a58295a0545042854042a55042a29692a542a5) = box10732_12_gram8_run0 :=
  box10732_12_gram8_run0_eq

def box10732_12_gram8 : Tree 12 := .close 21 0x409890a680a6a082608260a8a2868295a08282a0854082a58295a0545042854042a55042a29692a542a5
private theorem box10732_12_gram8_checked : box10732_12_gram8.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box10732_12_gram8_run (by decide +kernel)

private def box10732_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram7_right.bind (run row10732Orientation.signs 20 0xa820a08682956084a083a0b2b0a2b04185a964a9b19797a6a296b9a5b4a5b2a592a5a894a394a954))).map Grid.toRows)
private def box10732_12_gram9_run0 : Option (Grid 12) := box10732_12_gram9_run0Rows.map Grid.ofRows
private theorem box10732_12_gram9_run0_eq : (box10732_12_gram7_right.bind (run row10732Orientation.signs 20 0xa820a08682956084a083a0b2b0a2b04185a964a9b19797a6a296b9a5b4a5b2a592a5a894a394a954)) = box10732_12_gram9_run0 := by decide +kernel

private theorem box10732_12_gram9_run : box10732_12_gram7_right.bind (run row10732Orientation.signs 20 0xa820a08682956084a083a0b2b0a2b04185a964a9b19797a6a296b9a5b4a5b2a592a5a894a394a954) = box10732_12_gram9_run0 :=
  box10732_12_gram9_run0_eq

def box10732_12_gram9 : Tree 12 := .close 20 0xa820a08682956084a083a0b2b0a2b04185a964a9b19797a6a296b9a5b4a5b2a592a5a894a394a954
private theorem box10732_12_gram9_checked : box10732_12_gram9.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box10732_12_gram9_run (by decide +kernel)

def box10732_12_gram7 : Tree 12 := .split 4 0xa083a7b9a894a394 5 10 (65414119864374) box10732_12_gram8 box10732_12_gram9
private theorem box10732_12_gram7_checked : box10732_12_gram7.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_12_gram7_run box10732_12_gram7_left_eq box10732_12_gram7_right_eq box10732_12_gram8_checked box10732_12_gram9_checked

def box10732_12_gram1 : Tree 12 := .split 8 0x40314398a38493849084403143989384 9 10 (129464795569416) box10732_12_gram2 box10732_12_gram7
private theorem box10732_12_gram1_checked : box10732_12_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_12_gram1_run box10732_12_gram1_left_eq box10732_12_gram1_right_eq box10732_12_gram2_checked box10732_12_gram7_checked

private def box10732_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_12_gram0_right.bind (run row10732Orientation.signs 19 0x806282a082a960a88295a894a954a054a04282414031214054ba85974296a2b564a592a542a5))).map Grid.toRows)
private def box10732_12_gram10_run0 : Option (Grid 12) := box10732_12_gram10_run0Rows.map Grid.ofRows
private theorem box10732_12_gram10_run0_eq : (box10732_12_gram0_right.bind (run row10732Orientation.signs 19 0x806282a082a960a88295a894a954a054a04282414031214054ba85974296a2b564a592a542a5)) = box10732_12_gram10_run0 := by decide +kernel

private theorem box10732_12_gram10_run : box10732_12_gram0_right.bind (run row10732Orientation.signs 19 0x806282a082a960a88295a894a954a054a04282414031214054ba85974296a2b564a592a542a5) = box10732_12_gram10_run0 :=
  box10732_12_gram10_run0_eq

def box10732_12_gram10 : Tree 12 := .close 19 0x806282a082a960a88295a894a954a054a04282414031214054ba85974296a2b564a592a542a5
private theorem box10732_12_gram10_checked : box10732_12_gram10.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_12_gram10_run (by decide +kernel)

def box10732_12_gram0 : Tree 12 := .split 12 0x43989384439893844398a986b194a954908343919371a041 5 10 (104240078244291) box10732_12_gram1 box10732_12_gram10
private theorem box10732_12_gram0_checked : box10732_12_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_12_start = true :=
  Tree.checkToFrom_split_eq box10732_12_gram0_run box10732_12_gram0_left_eq box10732_12_gram0_right_eq box10732_12_gram1_checked box10732_12_gram10_checked

def box10732_12 : CoherenceTree 12 := .box box10732_12_gram0

theorem box10732_12_checked : box10732_12.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10732_12_gram0)
    box10732_12_start_eq box10732_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
