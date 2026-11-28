module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27793_7_start : Option (Grid 12) := box27793_7_startRows.map Grid.ofRows
private theorem box27793_7_start_eq : (some (angleStart row27793Pattern row27793Cuts (206373934487043, 206743370393976))) = box27793_7_start := by decide +kernel

private def box27793_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_7_start.bind (run row27793Orientation.signs 15 0xa65363a971b4a653b781437163a9b69571b4a78495a3a093a65384b1b781))).map Grid.toRows)
private def box27793_7_gram0_run0 : Option (Grid 12) := box27793_7_gram0_run0Rows.map Grid.ofRows
private theorem box27793_7_gram0_run0_eq : (box27793_7_start.bind (run row27793Orientation.signs 15 0xa65363a971b4a653b781437163a9b69571b4a78495a3a093a65384b1b781)) = box27793_7_gram0_run0 := by decide +kernel

private theorem box27793_7_gram0_run : box27793_7_start.bind (run row27793Orientation.signs 15 0xa65363a971b4a653b781437163a9b69571b4a78495a3a093a65384b1b781) = box27793_7_gram0_run0 :=
  box27793_7_gram0_run0_eq

private def box27793_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_7_gram0_run0 0 0 1 9 (123810840723013) false).map Grid.toRows)
private def box27793_7_gram0_left : Option (Grid 12) := box27793_7_gram0_leftRows.map Grid.ofRows
private theorem box27793_7_gram0_left_eq : splitChild? row27793Orientation.signs box27793_7_gram0_run0 0 0 1 9 (123810840723013) false = box27793_7_gram0_left := by decide +kernel

private def box27793_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_7_gram0_run0 0 0 1 9 (123810840723013) true).map Grid.toRows)
private def box27793_7_gram0_right : Option (Grid 12) := box27793_7_gram0_rightRows.map Grid.ofRows
private theorem box27793_7_gram0_right_eq : splitChild? row27793Orientation.signs box27793_7_gram0_run0 0 0 1 9 (123810840723013) true = box27793_7_gram0_right := by decide +kernel

private def box27793_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_7_gram0_left.bind (run row27793Orientation.signs 32 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341b0415041a031403163b963a9b0a9a3b8b7a854b7a6b5b3a5b1a561a585b471a4a97476a375a354a360a3819398b197a14391a09180914371ba4173419731a0319140a3b8b7a8a6b586b5b1a585b4a1b471a461a4a78484b14391ba414031914085bab3a9a1b8b1a5ba65a1b4ba714371ba41403175a471a4a19454a3a1934391))).map Grid.toRows)
private def box27793_7_gram1_run0 : Option (Grid 12) := box27793_7_gram1_run0Rows.map Grid.ofRows
private theorem box27793_7_gram1_run0_eq : (box27793_7_gram0_left.bind (run row27793Orientation.signs 32 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341b0415041a031403163b963a9b0a9a3b8b7a854b7a6b5b3a5b1a561a585b471a4a97476a375a354a360a3819398b197a14391a09180914371ba4173419731a0319140a3b8b7a8a6b586b5b1a585b4a1b471a461a4a78484b14391ba414031914085bab3a9a1b8b1a5ba65a1b4ba714371ba41403175a471a4a19454a3a1934391)) = box27793_7_gram1_run0 := by decide +kernel

private def box27793_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_7_gram1_run0.bind (run row27793Orientation.signs 32 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341b0415041a031403163b963a9b0a9a3b8b7a854b7a6b5b3a5b1a561a585b471a4a97476a375a354a360a3819398b197a14391a09180914371ba4173419731a031))).map Grid.toRows)
private def box27793_7_gram1_run32 : Option (Grid 12) := box27793_7_gram1_run32Rows.map Grid.ofRows
private theorem box27793_7_gram1_run32_eq : (box27793_7_gram1_run0.bind (run row27793Orientation.signs 32 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341b0415041a031403163b963a9b0a9a3b8b7a854b7a6b5b3a5b1a561a585b471a4a97476a375a354a360a3819398b197a14391a09180914371ba4173419731a031)) = box27793_7_gram1_run32 := by decide +kernel

private def box27793_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_7_gram1_run32.bind (run row27793Orientation.signs 32 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341))).map Grid.toRows)
private def box27793_7_gram1_run64 : Option (Grid 12) := box27793_7_gram1_run64Rows.map Grid.ofRows
private theorem box27793_7_gram1_run64_eq : (box27793_7_gram1_run32.bind (run row27793Orientation.signs 32 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341)) = box27793_7_gram1_run64 := by decide +kernel

private theorem box27793_7_gram1_run : box27793_7_gram0_left.bind (run row27793Orientation.signs 96 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341b0415041a031403163b963a9b0a9a3b8b7a854b7a6b5b3a5b1a561a585b471a4a97476a375a354a360a3819398b197a14391a09180914371ba4173419731a0319140a3b8b7a8a6b586b5b1a585b4a1b471a461a4a78484b14391ba414031914085bab3a9a1b8b1a5ba65a1b4ba714371ba41403175a471a4a19454a3a1934391) = box27793_7_gram1_run64 :=
  run_from_eq row27793Orientation.signs 32 64 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341b0415041a031403163b963a9b0a9a3b8b7a854b7a6b5b3a5b1a561a585b471a4a97476a375a354a360a3819398b197a14391a09180914371ba4173419731a0319140a3b8b7a8a6b586b5b1a585b4a1b471a461a4a78484b14391ba414031914085bab3a9a1b8b1a5ba65a1b4ba714371ba41403175a471a4a19454a3a1934391 box27793_7_gram1_run0_eq (run_from_eq row27793Orientation.signs 32 32 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341b0415041a031403163b963a9b0a9a3b8b7a854b7a6b5b3a5b1a561a585b471a4a97476a375a354a360a3819398b197a14391a09180914371ba4173419731a031 box27793_7_gram1_run32_eq (box27793_7_gram1_run64_eq))

def box27793_7_gram1 : Tree 12 := .close 96 0x763232707360762063b960b9b3a963a9b0a870a8a08780a6a6b5b3a5ba65b06550a4a784a97476a360a3a063a65386536072706286b184b170b1ba4197417341b0415041a031403163b963a9b0a9a3b8b7a854b7a6b5b3a5b1a561a585b471a4a97476a375a354a360a3819398b197a14391a09180914371ba4173419731a0319140a3b8b7a8a6b586b5b1a585b4a1b471a461a4a78484b14391ba414031914085bab3a9a1b8b1a5ba65a1b4ba714371ba41403175a471a4a19454a3a1934391
private theorem box27793_7_gram1_checked : box27793_7_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27793_7_gram1_run (by decide +kernel)

private theorem box27793_7_gram2_run : box27793_7_gram0_right.bind (run row27793Orientation.signs 0 0x0) = box27793_7_gram0_right :=
  run_from_zero row27793Orientation.signs 0 box27793_7_gram0_right

private def box27793_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_7_gram0_right 0 0 1 9 (162708841283310) false).map Grid.toRows)
private def box27793_7_gram2_left : Option (Grid 12) := box27793_7_gram2_leftRows.map Grid.ofRows
private theorem box27793_7_gram2_left_eq : splitChild? row27793Orientation.signs box27793_7_gram0_right 0 0 1 9 (162708841283310) false = box27793_7_gram2_left := by decide +kernel

private def box27793_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_7_gram0_right 0 0 1 9 (162708841283310) true).map Grid.toRows)
private def box27793_7_gram2_right : Option (Grid 12) := box27793_7_gram2_rightRows.map Grid.ofRows
private theorem box27793_7_gram2_right_eq : splitChild? row27793Orientation.signs box27793_7_gram0_right 0 0 1 9 (162708841283310) true = box27793_7_gram2_right := by decide +kernel

private def box27793_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_7_gram2_left.bind (run row27793Orientation.signs 6 0x7091ba71a19397b1b0919031))).map Grid.toRows)
private def box27793_7_gram3_run0 : Option (Grid 12) := box27793_7_gram3_run0Rows.map Grid.ofRows
private theorem box27793_7_gram3_run0_eq : (box27793_7_gram2_left.bind (run row27793Orientation.signs 6 0x7091ba71a19397b1b0919031)) = box27793_7_gram3_run0 := by decide +kernel

private theorem box27793_7_gram3_run : box27793_7_gram2_left.bind (run row27793Orientation.signs 6 0x7091ba71a19397b1b0919031) = box27793_7_gram3_run0 :=
  box27793_7_gram3_run0_eq

private def box27793_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_7_gram3_run0 0 0 5 9 (-54702565096145) false).map Grid.toRows)
private def box27793_7_gram3_left : Option (Grid 12) := box27793_7_gram3_leftRows.map Grid.ofRows
private theorem box27793_7_gram3_left_eq : splitChild? row27793Orientation.signs box27793_7_gram3_run0 0 0 5 9 (-54702565096145) false = box27793_7_gram3_left := by decide +kernel

private def box27793_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_7_gram3_run0 0 0 5 9 (-54702565096145) true).map Grid.toRows)
private def box27793_7_gram3_right : Option (Grid 12) := box27793_7_gram3_rightRows.map Grid.ofRows
private theorem box27793_7_gram3_right_eq : splitChild? row27793Orientation.signs box27793_7_gram3_run0 0 0 5 9 (-54702565096145) true = box27793_7_gram3_right := by decide +kernel

private def box27793_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_7_gram3_left.bind (run row27793Orientation.signs 20 0x706276b170b1b7a8b06571a460a3607276b1a051ba41503153a9b1a5ba95a395a1956195a9535091))).map Grid.toRows)
private def box27793_7_gram4_run0 : Option (Grid 12) := box27793_7_gram4_run0Rows.map Grid.ofRows
private theorem box27793_7_gram4_run0_eq : (box27793_7_gram3_left.bind (run row27793Orientation.signs 20 0x706276b170b1b7a8b06571a460a3607276b1a051ba41503153a9b1a5ba95a395a1956195a9535091)) = box27793_7_gram4_run0 := by decide +kernel

private theorem box27793_7_gram4_run : box27793_7_gram3_left.bind (run row27793Orientation.signs 20 0x706276b170b1b7a8b06571a460a3607276b1a051ba41503153a9b1a5ba95a395a1956195a9535091) = box27793_7_gram4_run0 :=
  box27793_7_gram4_run0_eq

def box27793_7_gram4 : Tree 12 := .close 20 0x706276b170b1b7a8b06571a460a3607276b1a051ba41503153a9b1a5ba95a395a1956195a9535091
private theorem box27793_7_gram4_checked : box27793_7_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27793_7_gram4_run (by decide +kernel)

private def box27793_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_7_gram3_right.bind (run row27793Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27793_7_gram5_run0 : Option (Grid 12) := box27793_7_gram5_run0Rows.map Grid.ofRows
private theorem box27793_7_gram5_run0_eq : (box27793_7_gram3_right.bind (run row27793Orientation.signs 1 0xb695)) = box27793_7_gram5_run0 := by decide +kernel

private theorem box27793_7_gram5_run : box27793_7_gram3_right.bind (run row27793Orientation.signs 1 0xb695) = box27793_7_gram5_run0 :=
  box27793_7_gram5_run0_eq

def box27793_7_gram5 : Tree 12 := .close 1 0xb695
private theorem box27793_7_gram5_checked : box27793_7_gram5.checkToFrom row27793Orientation.signs (fun _ => false) box27793_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27793_7_gram5_run (by decide +kernel)

def box27793_7_gram3 : Tree 12 := .split 6 0x7091ba71a19397b1b0919031 5 9 (-54702565096145) box27793_7_gram4 box27793_7_gram5
private theorem box27793_7_gram3_checked : box27793_7_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27793_7_gram3_run box27793_7_gram3_left_eq box27793_7_gram3_right_eq box27793_7_gram4_checked box27793_7_gram5_checked

private def box27793_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_7_gram2_right.bind (run row27793Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27793_7_gram6_run0 : Option (Grid 12) := box27793_7_gram6_run0Rows.map Grid.ofRows
private theorem box27793_7_gram6_run0_eq : (box27793_7_gram2_right.bind (run row27793Orientation.signs 1 0xb691)) = box27793_7_gram6_run0 := by decide +kernel

private theorem box27793_7_gram6_run : box27793_7_gram2_right.bind (run row27793Orientation.signs 1 0xb691) = box27793_7_gram6_run0 :=
  box27793_7_gram6_run0_eq

def box27793_7_gram6 : Tree 12 := .close 1 0xb691
private theorem box27793_7_gram6_checked : box27793_7_gram6.checkToFrom row27793Orientation.signs (fun _ => false) box27793_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27793_7_gram6_run (by decide +kernel)

def box27793_7_gram2 : Tree 12 := .split 0 0x0 1 9 (162708841283310) box27793_7_gram3 box27793_7_gram6
private theorem box27793_7_gram2_checked : box27793_7_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_7_gram2_run box27793_7_gram2_left_eq box27793_7_gram2_right_eq box27793_7_gram3_checked box27793_7_gram6_checked

def box27793_7_gram0 : Tree 12 := .split 15 0xa65363a971b4a653b781437163a9b69571b4a78495a3a093a65384b1b781 1 9 (123810840723013) box27793_7_gram1 box27793_7_gram2
private theorem box27793_7_gram0_checked : box27793_7_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_7_start = true :=
  Tree.checkToFrom_split_eq box27793_7_gram0_run box27793_7_gram0_left_eq box27793_7_gram0_right_eq box27793_7_gram1_checked box27793_7_gram2_checked

def box27793_7 : CoherenceTree 12 := .box box27793_7_gram0

theorem box27793_7_checked : box27793_7.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27793_7_gram0)
    box27793_7_start_eq box27793_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
