module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box13174_7_start : Option (Grid 12) := box13174_7_startRows.map Grid.ofRows
private theorem box13174_7_start_eq : (some (angleStart row13174Pattern row13174Cuts (208221114021707, 208590549928640))) = box13174_7_start := by decide +kernel

private def box13174_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_7_start.bind (run row13174Orientation.signs 4 0x54ba86b9a5b86072))).map Grid.toRows)
private def box13174_7_gram0_run0 : Option (Grid 12) := box13174_7_gram0_run0Rows.map Grid.ofRows
private theorem box13174_7_gram0_run0_eq : (box13174_7_start.bind (run row13174Orientation.signs 4 0x54ba86b9a5b86072)) = box13174_7_gram0_run0 := by decide +kernel

private theorem box13174_7_gram0_run : box13174_7_start.bind (run row13174Orientation.signs 4 0x54ba86b9a5b86072) = box13174_7_gram0_run0 :=
  box13174_7_gram0_run0_eq

private def box13174_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_7_gram0_run0 0 0 5 10 (122534037315236) false).map Grid.toRows)
private def box13174_7_gram0_left : Option (Grid 12) := box13174_7_gram0_leftRows.map Grid.ofRows
private theorem box13174_7_gram0_left_eq : splitChild? row13174Orientation.signs box13174_7_gram0_run0 0 0 5 10 (122534037315236) false = box13174_7_gram0_left := by decide +kernel

private def box13174_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_7_gram0_run0 0 0 5 10 (122534037315236) true).map Grid.toRows)
private def box13174_7_gram0_right : Option (Grid 12) := box13174_7_gram0_rightRows.map Grid.ofRows
private theorem box13174_7_gram0_right_eq : splitChild? row13174Orientation.signs box13174_7_gram0_run0 0 0 5 10 (122534037315236) true = box13174_7_gram0_right := by decide +kernel

private theorem box13174_7_gram1_run : box13174_7_gram0_left.bind (run row13174Orientation.signs 0 0x0) = box13174_7_gram0_left :=
  run_from_zero row13174Orientation.signs 0 box13174_7_gram0_left

private def box13174_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_7_gram0_left 0 0 5 10 (86188127717211) false).map Grid.toRows)
private def box13174_7_gram1_left : Option (Grid 12) := box13174_7_gram1_leftRows.map Grid.ofRows
private theorem box13174_7_gram1_left_eq : splitChild? row13174Orientation.signs box13174_7_gram0_left 0 0 5 10 (86188127717211) false = box13174_7_gram1_left := by decide +kernel

private def box13174_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_7_gram0_left 0 0 5 10 (86188127717211) true).map Grid.toRows)
private def box13174_7_gram1_right : Option (Grid 12) := box13174_7_gram1_rightRows.map Grid.ofRows
private theorem box13174_7_gram1_right_eq : splitChild? row13174Orientation.signs box13174_7_gram0_left 0 0 5 10 (86188127717211) true = box13174_7_gram1_right := by decide +kernel

private def box13174_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_7_gram1_left.bind (run row13174Orientation.signs 30 0x3041409890a680a6a086a0545062605286b960a8b9a4a974a0545043403174baa9b8b7a543a5b8758475a3754375a574a07374ba65a854a7a8b5b7a5))).map Grid.toRows)
private def box13174_7_gram2_run0 : Option (Grid 12) := box13174_7_gram2_run0Rows.map Grid.ofRows
private theorem box13174_7_gram2_run0_eq : (box13174_7_gram1_left.bind (run row13174Orientation.signs 30 0x3041409890a680a6a086a0545062605286b960a8b9a4a974a0545043403174baa9b8b7a543a5b8758475a3754375a574a07374ba65a854a7a8b5b7a5)) = box13174_7_gram2_run0 := by decide +kernel

private theorem box13174_7_gram2_run : box13174_7_gram1_left.bind (run row13174Orientation.signs 30 0x3041409890a680a6a086a0545062605286b960a8b9a4a974a0545043403174baa9b8b7a543a5b8758475a3754375a574a07374ba65a854a7a8b5b7a5) = box13174_7_gram2_run0 :=
  box13174_7_gram2_run0_eq

def box13174_7_gram2 : Tree 12 := .close 30 0x3041409890a680a6a086a0545062605286b960a8b9a4a974a0545043403174baa9b8b7a543a5b8758475a3754375a574a07374ba65a854a7a8b5b7a5
private theorem box13174_7_gram2_checked : box13174_7_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box13174_7_gram2_run (by decide +kernel)

private def box13174_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_7_gram1_right.bind (run row13174Orientation.signs 4 0xa0414031437554ba))).map Grid.toRows)
private def box13174_7_gram3_run0 : Option (Grid 12) := box13174_7_gram3_run0Rows.map Grid.ofRows
private theorem box13174_7_gram3_run0_eq : (box13174_7_gram1_right.bind (run row13174Orientation.signs 4 0xa0414031437554ba)) = box13174_7_gram3_run0 := by decide +kernel

private theorem box13174_7_gram3_run : box13174_7_gram1_right.bind (run row13174Orientation.signs 4 0xa0414031437554ba) = box13174_7_gram3_run0 :=
  box13174_7_gram3_run0_eq

private def box13174_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_7_gram3_run0 0 0 5 10 (104361082516223) false).map Grid.toRows)
private def box13174_7_gram3_left : Option (Grid 12) := box13174_7_gram3_leftRows.map Grid.ofRows
private theorem box13174_7_gram3_left_eq : splitChild? row13174Orientation.signs box13174_7_gram3_run0 0 0 5 10 (104361082516223) false = box13174_7_gram3_left := by decide +kernel

private def box13174_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_7_gram3_run0 0 0 5 10 (104361082516223) true).map Grid.toRows)
private def box13174_7_gram3_right : Option (Grid 12) := box13174_7_gram3_rightRows.map Grid.ofRows
private theorem box13174_7_gram3_right_eq : splitChild? row13174Orientation.signs box13174_7_gram3_run0 0 0 5 10 (104361082516223) true = box13174_7_gram3_right := by decide +kernel

private def box13174_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_7_gram3_left.bind (run row13174Orientation.signs 31 0xa086a05380535062605265a860a8a086a054504350626052431086b9b6a865a860a8b9a4a0545043403186b9a9b8b8754375a97474ba54bab7a5a875a375))).map Grid.toRows)
private def box13174_7_gram4_run0 : Option (Grid 12) := box13174_7_gram4_run0Rows.map Grid.ofRows
private theorem box13174_7_gram4_run0_eq : (box13174_7_gram3_left.bind (run row13174Orientation.signs 31 0xa086a05380535062605265a860a8a086a054504350626052431086b9b6a865a860a8b9a4a0545043403186b9a9b8b8754375a97474ba54bab7a5a875a375)) = box13174_7_gram4_run0 := by decide +kernel

private theorem box13174_7_gram4_run : box13174_7_gram3_left.bind (run row13174Orientation.signs 31 0xa086a05380535062605265a860a8a086a054504350626052431086b9b6a865a860a8b9a4a0545043403186b9a9b8b8754375a97474ba54bab7a5a875a375) = box13174_7_gram4_run0 :=
  box13174_7_gram4_run0_eq

def box13174_7_gram4 : Tree 12 := .close 31 0xa086a05380535062605265a860a8a086a054504350626052431086b9b6a865a860a8b9a4a0545043403186b9a9b8b8754375a97474ba54bab7a5a875a375
private theorem box13174_7_gram4_checked : box13174_7_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box13174_7_gram4_run (by decide +kernel)

private def box13174_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_7_gram3_right.bind (run row13174Orientation.signs 32 0xa086a875a5b48073a05370535043504270814031431054ba86b9b6a860a8429743a5b875a875a375a5b4b9a4a9749274a05481a34253427140312130431074ba54ba86b9a9b832a7b8a5b7a543a542a5a875a375))).map Grid.toRows)
private def box13174_7_gram5_run0 : Option (Grid 12) := box13174_7_gram5_run0Rows.map Grid.ofRows
private theorem box13174_7_gram5_run0_eq : (box13174_7_gram3_right.bind (run row13174Orientation.signs 32 0xa086a875a5b48073a05370535043504270814031431054ba86b9b6a860a8429743a5b875a875a375a5b4b9a4a9749274a05481a34253427140312130431074ba54ba86b9a9b832a7b8a5b7a543a542a5a875a375)) = box13174_7_gram5_run0 := by decide +kernel

private def box13174_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_7_gram5_run0.bind (run row13174Orientation.signs 10 0xa086a875a5b48073a05370535043504270814031))).map Grid.toRows)
private def box13174_7_gram5_run32 : Option (Grid 12) := box13174_7_gram5_run32Rows.map Grid.ofRows
private theorem box13174_7_gram5_run32_eq : (box13174_7_gram5_run0.bind (run row13174Orientation.signs 10 0xa086a875a5b48073a05370535043504270814031)) = box13174_7_gram5_run32 := by decide +kernel

private theorem box13174_7_gram5_run : box13174_7_gram3_right.bind (run row13174Orientation.signs 42 0xa086a875a5b48073a05370535043504270814031431054ba86b9b6a860a8429743a5b875a875a375a5b4b9a4a9749274a05481a34253427140312130431074ba54ba86b9a9b832a7b8a5b7a543a542a5a875a375) = box13174_7_gram5_run32 :=
  run_from_eq row13174Orientation.signs 32 10 0xa086a875a5b48073a05370535043504270814031431054ba86b9b6a860a8429743a5b875a875a375a5b4b9a4a9749274a05481a34253427140312130431074ba54ba86b9a9b832a7b8a5b7a543a542a5a875a375 box13174_7_gram5_run0_eq (box13174_7_gram5_run32_eq)

def box13174_7_gram5 : Tree 12 := .close 42 0xa086a875a5b48073a05370535043504270814031431054ba86b9b6a860a8429743a5b875a875a375a5b4b9a4a9749274a05481a34253427140312130431074ba54ba86b9a9b832a7b8a5b7a543a542a5a875a375
private theorem box13174_7_gram5_checked : box13174_7_gram5.checkToFrom row13174Orientation.signs (fun _ => false) box13174_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box13174_7_gram5_run (by decide +kernel)

def box13174_7_gram3 : Tree 12 := .split 4 0xa0414031437554ba 5 10 (104361082516223) box13174_7_gram4 box13174_7_gram5
private theorem box13174_7_gram3_checked : box13174_7_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box13174_7_gram3_run box13174_7_gram3_left_eq box13174_7_gram3_right_eq box13174_7_gram4_checked box13174_7_gram5_checked

def box13174_7_gram1 : Tree 12 := .split 0 0x0 5 10 (86188127717211) box13174_7_gram2 box13174_7_gram3
private theorem box13174_7_gram1_checked : box13174_7_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_7_gram1_run box13174_7_gram1_left_eq box13174_7_gram1_right_eq box13174_7_gram2_checked box13174_7_gram3_checked

private def box13174_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_7_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4))).map Grid.toRows)
private def box13174_7_gram6_run0 : Option (Grid 12) := box13174_7_gram6_run0Rows.map Grid.ofRows
private theorem box13174_7_gram6_run0_eq : (box13174_7_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4)) = box13174_7_gram6_run0 := by decide +kernel

private theorem box13174_7_gram6_run : box13174_7_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4) = box13174_7_gram6_run0 :=
  box13174_7_gram6_run0_eq

def box13174_7_gram6 : Tree 12 := .close 5 0xa5b454baa5b454baa5b4
private theorem box13174_7_gram6_checked : box13174_7_gram6.checkToFrom row13174Orientation.signs (fun _ => false) box13174_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_7_gram6_run (by decide +kernel)

def box13174_7_gram0 : Tree 12 := .split 4 0x54ba86b9a5b86072 5 10 (122534037315236) box13174_7_gram1 box13174_7_gram6
private theorem box13174_7_gram0_checked : box13174_7_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_7_start = true :=
  Tree.checkToFrom_split_eq box13174_7_gram0_run box13174_7_gram0_left_eq box13174_7_gram0_right_eq box13174_7_gram1_checked box13174_7_gram6_checked

def box13174_7 : CoherenceTree 12 := .box box13174_7_gram0

theorem box13174_7_checked : box13174_7.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13174_7_gram0)
    box13174_7_start_eq box13174_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
