module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12587_12_start : Option (Grid 12) := box12587_12_startRows.map Grid.ofRows
private theorem box12587_12_start_eq : (some (angleStart row12587Pattern row12587Cuts (208221114021707, 208590549928640))) = box12587_12_start := by decide +kernel

private def box12587_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_12_start.bind (run row12587Orientation.signs 20 0x324040313210439842a5a265b4939843814365a2439861a7a2655394b3849384b493908398434381))).map Grid.toRows)
private def box12587_12_gram0_run0 : Option (Grid 12) := box12587_12_gram0_run0Rows.map Grid.ofRows
private theorem box12587_12_gram0_run0_eq : (box12587_12_start.bind (run row12587Orientation.signs 20 0x324040313210439842a5a265b4939843814365a2439861a7a2655394b3849384b493908398434381)) = box12587_12_gram0_run0 := by decide +kernel

private theorem box12587_12_gram0_run : box12587_12_start.bind (run row12587Orientation.signs 20 0x324040313210439842a5a265b4939843814365a2439861a7a2655394b3849384b493908398434381) = box12587_12_gram0_run0 :=
  box12587_12_gram0_run0_eq

private def box12587_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_12_gram0_run0 0 0 3 10 (-126497433384411) false).map Grid.toRows)
private def box12587_12_gram0_left : Option (Grid 12) := box12587_12_gram0_leftRows.map Grid.ofRows
private theorem box12587_12_gram0_left_eq : splitChild? row12587Orientation.signs box12587_12_gram0_run0 0 0 3 10 (-126497433384411) false = box12587_12_gram0_left := by decide +kernel

private def box12587_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_12_gram0_run0 0 0 3 10 (-126497433384411) true).map Grid.toRows)
private def box12587_12_gram0_right : Option (Grid 12) := box12587_12_gram0_rightRows.map Grid.ofRows
private theorem box12587_12_gram0_right_eq : splitChild? row12587Orientation.signs box12587_12_gram0_run0 0 0 3 10 (-126497433384411) true = box12587_12_gram0_right := by decide +kernel

private def box12587_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_12_gram0_left.bind (run row12587Orientation.signs 4 0x96ba64baba98a943))).map Grid.toRows)
private def box12587_12_gram1_run0 : Option (Grid 12) := box12587_12_gram1_run0Rows.map Grid.ofRows
private theorem box12587_12_gram1_run0_eq : (box12587_12_gram0_left.bind (run row12587Orientation.signs 4 0x96ba64baba98a943)) = box12587_12_gram1_run0 := by decide +kernel

private theorem box12587_12_gram1_run : box12587_12_gram0_left.bind (run row12587Orientation.signs 4 0x96ba64baba98a943) = box12587_12_gram1_run0 :=
  box12587_12_gram1_run0_eq

private def box12587_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_12_gram1_run0 0 0 3 10 (-167298558005645) false).map Grid.toRows)
private def box12587_12_gram1_left : Option (Grid 12) := box12587_12_gram1_leftRows.map Grid.ofRows
private theorem box12587_12_gram1_left_eq : splitChild? row12587Orientation.signs box12587_12_gram1_run0 0 0 3 10 (-167298558005645) false = box12587_12_gram1_left := by decide +kernel

private def box12587_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_12_gram1_run0 0 0 3 10 (-167298558005645) true).map Grid.toRows)
private def box12587_12_gram1_right : Option (Grid 12) := box12587_12_gram1_rightRows.map Grid.ofRows
private theorem box12587_12_gram1_right_eq : splitChild? row12587Orientation.signs box12587_12_gram1_run0 0 0 3 10 (-167298558005645) true = box12587_12_gram1_right := by decide +kernel

private def box12587_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_12_gram1_left.bind (run row12587Orientation.signs 2 0xa098a943))).map Grid.toRows)
private def box12587_12_gram2_run0 : Option (Grid 12) := box12587_12_gram2_run0Rows.map Grid.ofRows
private theorem box12587_12_gram2_run0_eq : (box12587_12_gram1_left.bind (run row12587Orientation.signs 2 0xa098a943)) = box12587_12_gram2_run0 := by decide +kernel

private theorem box12587_12_gram2_run : box12587_12_gram1_left.bind (run row12587Orientation.signs 2 0xa098a943) = box12587_12_gram2_run0 :=
  box12587_12_gram2_run0_eq

def box12587_12_gram2 : Tree 12 := .close 2 0xa098a943
private theorem box12587_12_gram2_checked : box12587_12_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box12587_12_gram2_run (by decide +kernel)

private def box12587_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_12_gram1_right.bind (run row12587Orientation.signs 19 0xa0735394859364b9b498659742a5a26595a490848493a9835362708163a893a763a7659787a3))).map Grid.toRows)
private def box12587_12_gram3_run0 : Option (Grid 12) := box12587_12_gram3_run0Rows.map Grid.ofRows
private theorem box12587_12_gram3_run0_eq : (box12587_12_gram1_right.bind (run row12587Orientation.signs 19 0xa0735394859364b9b498659742a5a26595a490848493a9835362708163a893a763a7659787a3)) = box12587_12_gram3_run0 := by decide +kernel

private theorem box12587_12_gram3_run : box12587_12_gram1_right.bind (run row12587Orientation.signs 19 0xa0735394859364b9b498659742a5a26595a490848493a9835362708163a893a763a7659787a3) = box12587_12_gram3_run0 :=
  box12587_12_gram3_run0_eq

private def box12587_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_12_gram3_run0 0 0 3 4 (48262354558019) false).map Grid.toRows)
private def box12587_12_gram3_left : Option (Grid 12) := box12587_12_gram3_leftRows.map Grid.ofRows
private theorem box12587_12_gram3_left_eq : splitChild? row12587Orientation.signs box12587_12_gram3_run0 0 0 3 4 (48262354558019) false = box12587_12_gram3_left := by decide +kernel

private def box12587_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_12_gram3_run0 0 0 3 4 (48262354558019) true).map Grid.toRows)
private def box12587_12_gram3_right : Option (Grid 12) := box12587_12_gram3_rightRows.map Grid.ofRows
private theorem box12587_12_gram3_right_eq : splitChild? row12587Orientation.signs box12587_12_gram3_run0 0 0 3 4 (48262354558019) true = box12587_12_gram3_right := by decide +kernel

private def box12587_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_12_gram3_left.bind (run row12587Orientation.signs 31 0x3062635260523240659795a4a954507342539543536296a1324063a853a8425386438543536261523240213053a851947093854391439043536240313240))).map Grid.toRows)
private def box12587_12_gram4_run0 : Option (Grid 12) := box12587_12_gram4_run0Rows.map Grid.ofRows
private theorem box12587_12_gram4_run0_eq : (box12587_12_gram3_left.bind (run row12587Orientation.signs 31 0x3062635260523240659795a4a954507342539543536296a1324063a853a8425386438543536261523240213053a851947093854391439043536240313240)) = box12587_12_gram4_run0 := by decide +kernel

private theorem box12587_12_gram4_run : box12587_12_gram3_left.bind (run row12587Orientation.signs 31 0x3062635260523240659795a4a954507342539543536296a1324063a853a8425386438543536261523240213053a851947093854391439043536240313240) = box12587_12_gram4_run0 :=
  box12587_12_gram4_run0_eq

def box12587_12_gram4 : Tree 12 := .close 31 0x3062635260523240659795a4a954507342539543536296a1324063a853a8425386438543536261523240213053a851947093854391439043536240313240
private theorem box12587_12_gram4_checked : box12587_12_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12587_12_gram4_run (by decide +kernel)

private def box12587_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_12_gram3_right.bind (run row12587Orientation.signs 23 0x436063406430432064b9b49863a7a697609760a4a394a984938463849084b49384937093a9439843a04390434031))).map Grid.toRows)
private def box12587_12_gram5_run0 : Option (Grid 12) := box12587_12_gram5_run0Rows.map Grid.ofRows
private theorem box12587_12_gram5_run0_eq : (box12587_12_gram3_right.bind (run row12587Orientation.signs 23 0x436063406430432064b9b49863a7a697609760a4a394a984938463849084b49384937093a9439843a04390434031)) = box12587_12_gram5_run0 := by decide +kernel

private theorem box12587_12_gram5_run : box12587_12_gram3_right.bind (run row12587Orientation.signs 23 0x436063406430432064b9b49863a7a697609760a4a394a984938463849084b49384937093a9439843a04390434031) = box12587_12_gram5_run0 :=
  box12587_12_gram5_run0_eq

def box12587_12_gram5 : Tree 12 := .close 23 0x436063406430432064b9b49863a7a697609760a4a394a984938463849084b49384937093a9439843a04390434031
private theorem box12587_12_gram5_checked : box12587_12_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_12_gram5_run (by decide +kernel)

def box12587_12_gram3 : Tree 12 := .split 19 0xa0735394859364b9b498659742a5a26595a490848493a9835362708163a893a763a7659787a3 3 4 (48262354558019) box12587_12_gram4 box12587_12_gram5
private theorem box12587_12_gram3_checked : box12587_12_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12587_12_gram3_run box12587_12_gram3_left_eq box12587_12_gram3_right_eq box12587_12_gram4_checked box12587_12_gram5_checked

def box12587_12_gram1 : Tree 12 := .split 4 0x96ba64baba98a943 3 10 (-167298558005645) box12587_12_gram2 box12587_12_gram3
private theorem box12587_12_gram1_checked : box12587_12_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_12_gram1_run box12587_12_gram1_left_eq box12587_12_gram1_right_eq box12587_12_gram2_checked box12587_12_gram3_checked

private def box12587_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_12_gram0_right.bind (run row12587Orientation.signs 15 0x53a4a3945394935495a3a953536263a8a39863a76597968787a3a983a973))).map Grid.toRows)
private def box12587_12_gram6_run0 : Option (Grid 12) := box12587_12_gram6_run0Rows.map Grid.ofRows
private theorem box12587_12_gram6_run0_eq : (box12587_12_gram0_right.bind (run row12587Orientation.signs 15 0x53a4a3945394935495a3a953536263a8a39863a76597968787a3a983a973)) = box12587_12_gram6_run0 := by decide +kernel

private theorem box12587_12_gram6_run : box12587_12_gram0_right.bind (run row12587Orientation.signs 15 0x53a4a3945394935495a3a953536263a8a39863a76597968787a3a983a973) = box12587_12_gram6_run0 :=
  box12587_12_gram6_run0_eq

def box12587_12_gram6 : Tree 12 := .close 15 0x53a4a3945394935495a3a953536263a8a39863a76597968787a3a983a973
private theorem box12587_12_gram6_checked : box12587_12_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_12_gram6_run (by decide +kernel)

def box12587_12_gram0 : Tree 12 := .split 20 0x324040313210439842a5a265b4939843814365a2439861a7a2655394b3849384b493908398434381 3 10 (-126497433384411) box12587_12_gram1 box12587_12_gram6
private theorem box12587_12_gram0_checked : box12587_12_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_12_start = true :=
  Tree.checkToFrom_split_eq box12587_12_gram0_run box12587_12_gram0_left_eq box12587_12_gram0_right_eq box12587_12_gram1_checked box12587_12_gram6_checked

def box12587_12 : CoherenceTree 12 := .box box12587_12_gram0

theorem box12587_12_checked : box12587_12.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12587_12_gram0)
    box12587_12_start_eq box12587_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
