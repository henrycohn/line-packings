module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box20822_6_start : Option (Grid 12) := box20822_6_startRows.map Grid.ofRows
private theorem box20822_6_start_eq : (some (angleStart row20822Pattern row20822Cuts (207112806300908, 207482242207841))) = box20822_6_start := by decide +kernel

private def box20822_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_start.bind (run row20822Orientation.signs 18 0x21303210215340818490213032102153408121303210b397a26321533260723021303210))).map Grid.toRows)
private def box20822_6_gram0_run0 : Option (Grid 12) := box20822_6_gram0_run0Rows.map Grid.ofRows
private theorem box20822_6_gram0_run0_eq : (box20822_6_start.bind (run row20822Orientation.signs 18 0x21303210215340818490213032102153408121303210b397a26321533260723021303210)) = box20822_6_gram0_run0 := by decide +kernel

private theorem box20822_6_gram0_run : box20822_6_start.bind (run row20822Orientation.signs 18 0x21303210215340818490213032102153408121303210b397a26321533260723021303210) = box20822_6_gram0_run0 :=
  box20822_6_gram0_run0_eq

private def box20822_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_6_gram0_run0 0 0 1 9 (168372325711128) false).map Grid.toRows)
private def box20822_6_gram0_left : Option (Grid 12) := box20822_6_gram0_leftRows.map Grid.ofRows
private theorem box20822_6_gram0_left_eq : splitChild? row20822Orientation.signs box20822_6_gram0_run0 0 0 1 9 (168372325711128) false = box20822_6_gram0_left := by decide +kernel

private def box20822_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_6_gram0_run0 0 0 1 9 (168372325711128) true).map Grid.toRows)
private def box20822_6_gram0_right : Option (Grid 12) := box20822_6_gram0_rightRows.map Grid.ofRows
private theorem box20822_6_gram0_right_eq : splitChild? row20822Orientation.signs box20822_6_gram0_run0 0 0 1 9 (168372325711128) true = box20822_6_gram0_right := by decide +kernel

private def box20822_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram0_left.bind (run row20822Orientation.signs 32 0x106360326321213063206120321061946094216361324081643184902130612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210))).map Grid.toRows)
private def box20822_6_gram1_run0 : Option (Grid 12) := box20822_6_gram1_run0Rows.map Grid.ofRows
private theorem box20822_6_gram1_run0_eq : (box20822_6_gram0_left.bind (run row20822Orientation.signs 32 0x106360326321213063206120321061946094216361324081643184902130612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210)) = box20822_6_gram1_run0 := by decide +kernel

private def box20822_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram1_run0.bind (run row20822Orientation.signs 6 0x106360326321213063206120))).map Grid.toRows)
private def box20822_6_gram1_run32 : Option (Grid 12) := box20822_6_gram1_run32Rows.map Grid.ofRows
private theorem box20822_6_gram1_run32_eq : (box20822_6_gram1_run0.bind (run row20822Orientation.signs 6 0x106360326321213063206120)) = box20822_6_gram1_run32 := by decide +kernel

private theorem box20822_6_gram1_run : box20822_6_gram0_left.bind (run row20822Orientation.signs 38 0x106360326321213063206120321061946094216361324081643184902130612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210) = box20822_6_gram1_run32 :=
  run_from_eq row20822Orientation.signs 32 6 0x106360326321213063206120321061946094216361324081643184902130612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210 box20822_6_gram1_run0_eq (box20822_6_gram1_run32_eq)

def box20822_6_gram1 : Tree 12 := .close 38 0x106360326321213063206120321061946094216361324081643184902130612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210
private theorem box20822_6_gram1_checked : box20822_6_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_6_gram1_run (by decide +kernel)

private def box20822_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram0_right.bind (run row20822Orientation.signs 18 0x61526532b9833210b398b983849021303210b398b98340818031b3988193b98321539031))).map Grid.toRows)
private def box20822_6_gram2_run0 : Option (Grid 12) := box20822_6_gram2_run0Rows.map Grid.ofRows
private theorem box20822_6_gram2_run0_eq : (box20822_6_gram0_right.bind (run row20822Orientation.signs 18 0x61526532b9833210b398b983849021303210b398b98340818031b3988193b98321539031)) = box20822_6_gram2_run0 := by decide +kernel

private theorem box20822_6_gram2_run : box20822_6_gram0_right.bind (run row20822Orientation.signs 18 0x61526532b9833210b398b983849021303210b398b98340818031b3988193b98321539031) = box20822_6_gram2_run0 :=
  box20822_6_gram2_run0_eq

private def box20822_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_6_gram2_run0 0 0 1 7 (49134406954624) false).map Grid.toRows)
private def box20822_6_gram2_left : Option (Grid 12) := box20822_6_gram2_leftRows.map Grid.ofRows
private theorem box20822_6_gram2_left_eq : splitChild? row20822Orientation.signs box20822_6_gram2_run0 0 0 1 7 (49134406954624) false = box20822_6_gram2_left := by decide +kernel

private def box20822_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_6_gram2_run0 0 0 1 7 (49134406954624) true).map Grid.toRows)
private def box20822_6_gram2_right : Option (Grid 12) := box20822_6_gram2_rightRows.map Grid.ofRows
private theorem box20822_6_gram2_right_eq : splitChild? row20822Orientation.signs box20822_6_gram2_run0 0 0 1 7 (49134406954624) true = box20822_6_gram2_right := by decide +kernel

private def box20822_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram2_left.bind (run row20822Orientation.signs 32 0x7291726121303210619792762176726376a16197a184617276a1a8716197a184726376a1a87161a4a184a871a8b7a184ba71a871a8b7b197a1847683ba718490b980a8b7b197b0974081ba71a871b980b097a17497838073748187317031))).map Grid.toRows)
private def box20822_6_gram3_run0 : Option (Grid 12) := box20822_6_gram3_run0Rows.map Grid.ofRows
private theorem box20822_6_gram3_run0_eq : (box20822_6_gram2_left.bind (run row20822Orientation.signs 32 0x7291726121303210619792762176726376a16197a184617276a1a8716197a184726376a1a87161a4a184a871a8b7a184ba71a871a8b7b197a1847683ba718490b980a8b7b197b0974081ba71a871b980b097a17497838073748187317031)) = box20822_6_gram3_run0 := by decide +kernel

private def box20822_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram3_run0.bind (run row20822Orientation.signs 15 0x7291726121303210619792762176726376a16197a184617276a1a8716197))).map Grid.toRows)
private def box20822_6_gram3_run32 : Option (Grid 12) := box20822_6_gram3_run32Rows.map Grid.ofRows
private theorem box20822_6_gram3_run32_eq : (box20822_6_gram3_run0.bind (run row20822Orientation.signs 15 0x7291726121303210619792762176726376a16197a184617276a1a8716197)) = box20822_6_gram3_run32 := by decide +kernel

private theorem box20822_6_gram3_run : box20822_6_gram2_left.bind (run row20822Orientation.signs 47 0x7291726121303210619792762176726376a16197a184617276a1a8716197a184726376a1a87161a4a184a871a8b7a184ba71a871a8b7b197a1847683ba718490b980a8b7b197b0974081ba71a871b980b097a17497838073748187317031) = box20822_6_gram3_run32 :=
  run_from_eq row20822Orientation.signs 32 15 0x7291726121303210619792762176726376a16197a184617276a1a8716197a184726376a1a87161a4a184a871a8b7a184ba71a871a8b7b197a1847683ba718490b980a8b7b197b0974081ba71a871b980b097a17497838073748187317031 box20822_6_gram3_run0_eq (box20822_6_gram3_run32_eq)

def box20822_6_gram3 : Tree 12 := .close 47 0x7291726121303210619792762176726376a16197a184617276a1a8716197a184726376a1a87161a4a184a871a8b7a184ba71a871a8b7b197a1847683ba718490b980a8b7b197b0974081ba71a871b980b097a17497838073748187317031
private theorem box20822_6_gram3_checked : box20822_6_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box20822_6_gram3_run (by decide +kernel)

private def box20822_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram2_right.bind (run row20822Orientation.signs 28 0xa184a871a8b7a184ba71a871a8b7a184b193ba71b398a9b7a8b7b193ba71b980b398b097b193b980b398b097a174b9807230b09772517031))).map Grid.toRows)
private def box20822_6_gram4_run0 : Option (Grid 12) := box20822_6_gram4_run0Rows.map Grid.ofRows
private theorem box20822_6_gram4_run0_eq : (box20822_6_gram2_right.bind (run row20822Orientation.signs 28 0xa184a871a8b7a184ba71a871a8b7a184b193ba71b398a9b7a8b7b193ba71b980b398b097b193b980b398b097a174b9807230b09772517031)) = box20822_6_gram4_run0 := by decide +kernel

private theorem box20822_6_gram4_run : box20822_6_gram2_right.bind (run row20822Orientation.signs 28 0xa184a871a8b7a184ba71a871a8b7a184b193ba71b398a9b7a8b7b193ba71b980b398b097b193b980b398b097a174b9807230b09772517031) = box20822_6_gram4_run0 :=
  box20822_6_gram4_run0_eq

private def box20822_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_6_gram4_run0 0 0 1 9 (187927283959484) false).map Grid.toRows)
private def box20822_6_gram4_left : Option (Grid 12) := box20822_6_gram4_leftRows.map Grid.ofRows
private theorem box20822_6_gram4_left_eq : splitChild? row20822Orientation.signs box20822_6_gram4_run0 0 0 1 9 (187927283959484) false = box20822_6_gram4_left := by decide +kernel

private def box20822_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_6_gram4_run0 0 0 1 9 (187927283959484) true).map Grid.toRows)
private def box20822_6_gram4_right : Option (Grid 12) := box20822_6_gram4_rightRows.map Grid.ofRows
private theorem box20822_6_gram4_right_eq : splitChild? row20822Orientation.signs box20822_6_gram4_run0 0 0 1 9 (187927283959484) true = box20822_6_gram4_right := by decide +kernel

private def box20822_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram4_left.bind (run row20822Orientation.signs 32 0x9021219092402130321092a642a621a6a296a194619464324381a971a271a94142318490421042a6a296a184648143814081a971a871a271873180318490a19461948193809364534391a971a94192319031))).map Grid.toRows)
private def box20822_6_gram5_run0 : Option (Grid 12) := box20822_6_gram5_run0Rows.map Grid.ofRows
private theorem box20822_6_gram5_run0_eq : (box20822_6_gram4_left.bind (run row20822Orientation.signs 32 0x9021219092402130321092a642a621a6a296a194619464324381a971a271a94142318490421042a6a296a184648143814081a971a871a271873180318490a19461948193809364534391a971a94192319031)) = box20822_6_gram5_run0 := by decide +kernel

private def box20822_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram5_run0.bind (run row20822Orientation.signs 9 0x9021219092402130321092a642a621a6a296))).map Grid.toRows)
private def box20822_6_gram5_run32 : Option (Grid 12) := box20822_6_gram5_run32Rows.map Grid.ofRows
private theorem box20822_6_gram5_run32_eq : (box20822_6_gram5_run0.bind (run row20822Orientation.signs 9 0x9021219092402130321092a642a621a6a296)) = box20822_6_gram5_run32 := by decide +kernel

private theorem box20822_6_gram5_run : box20822_6_gram4_left.bind (run row20822Orientation.signs 41 0x9021219092402130321092a642a621a6a296a194619464324381a971a271a94142318490421042a6a296a184648143814081a971a871a271873180318490a19461948193809364534391a971a94192319031) = box20822_6_gram5_run32 :=
  run_from_eq row20822Orientation.signs 32 9 0x9021219092402130321092a642a621a6a296a194619464324381a971a271a94142318490421042a6a296a184648143814081a971a871a271873180318490a19461948193809364534391a971a94192319031 box20822_6_gram5_run0_eq (box20822_6_gram5_run32_eq)

def box20822_6_gram5 : Tree 12 := .close 41 0x9021219092402130321092a642a621a6a296a194619464324381a971a271a94142318490421042a6a296a184648143814081a971a871a271873180318490a19461948193809364534391a971a94192319031
private theorem box20822_6_gram5_checked : box20822_6_gram5.checkToFrom row20822Orientation.signs (fun _ => false) box20822_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box20822_6_gram5_run (by decide +kernel)

private def box20822_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_6_gram4_right.bind (run row20822Orientation.signs 25 0x21a7a296a184a971a8719271729092a6a896a194a971a271a941a18497838643a87187318490a19481934391a971a9419031))).map Grid.toRows)
private def box20822_6_gram6_run0 : Option (Grid 12) := box20822_6_gram6_run0Rows.map Grid.ofRows
private theorem box20822_6_gram6_run0_eq : (box20822_6_gram4_right.bind (run row20822Orientation.signs 25 0x21a7a296a184a971a8719271729092a6a896a194a971a271a941a18497838643a87187318490a19481934391a971a9419031)) = box20822_6_gram6_run0 := by decide +kernel

private theorem box20822_6_gram6_run : box20822_6_gram4_right.bind (run row20822Orientation.signs 25 0x21a7a296a184a971a8719271729092a6a896a194a971a271a941a18497838643a87187318490a19481934391a971a9419031) = box20822_6_gram6_run0 :=
  box20822_6_gram6_run0_eq

def box20822_6_gram6 : Tree 12 := .close 25 0x21a7a296a184a971a8719271729092a6a896a194a971a271a941a18497838643a87187318490a19481934391a971a9419031
private theorem box20822_6_gram6_checked : box20822_6_gram6.checkToFrom row20822Orientation.signs (fun _ => false) box20822_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box20822_6_gram6_run (by decide +kernel)

def box20822_6_gram4 : Tree 12 := .split 28 0xa184a871a8b7a184ba71a871a8b7a184b193ba71b398a9b7a8b7b193ba71b980b398b097b193b980b398b097a174b9807230b09772517031 1 9 (187927283959484) box20822_6_gram5 box20822_6_gram6
private theorem box20822_6_gram4_checked : box20822_6_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box20822_6_gram4_run box20822_6_gram4_left_eq box20822_6_gram4_right_eq box20822_6_gram5_checked box20822_6_gram6_checked

def box20822_6_gram2 : Tree 12 := .split 18 0x61526532b9833210b398b983849021303210b398b98340818031b3988193b98321539031 1 7 (49134406954624) box20822_6_gram3 box20822_6_gram4
private theorem box20822_6_gram2_checked : box20822_6_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_6_gram2_run box20822_6_gram2_left_eq box20822_6_gram2_right_eq box20822_6_gram3_checked box20822_6_gram4_checked

def box20822_6_gram0 : Tree 12 := .split 18 0x21303210215340818490213032102153408121303210b397a26321533260723021303210 1 9 (168372325711128) box20822_6_gram1 box20822_6_gram2
private theorem box20822_6_gram0_checked : box20822_6_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_6_start = true :=
  Tree.checkToFrom_split_eq box20822_6_gram0_run box20822_6_gram0_left_eq box20822_6_gram0_right_eq box20822_6_gram1_checked box20822_6_gram2_checked

def box20822_6 : CoherenceTree 12 := .box box20822_6_gram0

theorem box20822_6_checked : box20822_6.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box20822_6_gram0)
    box20822_6_start_eq box20822_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
