module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27793_6_start : Option (Grid 12) := box27793_6_startRows.map Grid.ofRows
private theorem box27793_6_start_eq : (some (angleStart row27793Pattern row27793Cuts (206004498580110, 206373934487043))) = box27793_6_start := by decide +kernel

private def box27793_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_start.bind (run row27793Orientation.signs 14 0x71b4a653b78163a971b4a653b78163a9b695a78495a3a093a65384b1))).map Grid.toRows)
private def box27793_6_gram0_run0 : Option (Grid 12) := box27793_6_gram0_run0Rows.map Grid.ofRows
private theorem box27793_6_gram0_run0_eq : (box27793_6_start.bind (run row27793Orientation.signs 14 0x71b4a653b78163a971b4a653b78163a9b695a78495a3a093a65384b1)) = box27793_6_gram0_run0 := by decide +kernel

private theorem box27793_6_gram0_run : box27793_6_start.bind (run row27793Orientation.signs 14 0x71b4a653b78163a971b4a653b78163a9b695a78495a3a093a65384b1) = box27793_6_gram0_run0 :=
  box27793_6_gram0_run0_eq

private def box27793_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_6_gram0_run0 0 0 1 9 (124331750457528) false).map Grid.toRows)
private def box27793_6_gram0_left : Option (Grid 12) := box27793_6_gram0_leftRows.map Grid.ofRows
private theorem box27793_6_gram0_left_eq : splitChild? row27793Orientation.signs box27793_6_gram0_run0 0 0 1 9 (124331750457528) false = box27793_6_gram0_left := by decide +kernel

private def box27793_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_6_gram0_run0 0 0 1 9 (124331750457528) true).map Grid.toRows)
private def box27793_6_gram0_right : Option (Grid 12) := box27793_6_gram0_rightRows.map Grid.ofRows
private theorem box27793_6_gram0_right_eq : splitChild? row27793Orientation.signs box27793_6_gram0_run0 0 0 1 9 (124331750457528) true = box27793_6_gram0_right := by decide +kernel

private def box27793_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram0_left.bind (run row27793Orientation.signs 32 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031914086b986a9a3b8a1b854b7a6b5b1a571b471a47094a78476a375a360a3819398b184b14391a0918091b781b4714371ba419741b341734198319731a0314031a3b8a6b5b1a5a1b471b4a78491a3819398b184b14391b4714371ba41a3b8b7a8b1a571a491a3ba41b1a5a1b4ba41b3a9b1a5ba6575a4ba71a19454a3a1934391))).map Grid.toRows)
private def box27793_6_gram1_run0 : Option (Grid 12) := box27793_6_gram1_run0Rows.map Grid.ofRows
private theorem box27793_6_gram1_run0_eq : (box27793_6_gram0_left.bind (run row27793Orientation.signs 32 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031914086b986a9a3b8a1b854b7a6b5b1a571b471a47094a78476a375a360a3819398b184b14391a0918091b781b4714371ba419741b341734198319731a0314031a3b8a6b5b1a5a1b471b4a78491a3819398b184b14391b4714371ba41a3b8b7a8b1a571a491a3ba41b1a5a1b4ba41b3a9b1a5ba6575a4ba71a19454a3a1934391)) = box27793_6_gram1_run0 := by decide +kernel

private def box27793_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram1_run0.bind (run row27793Orientation.signs 32 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031914086b986a9a3b8a1b854b7a6b5b1a571b471a47094a78476a375a360a3819398b184b14391a0918091b781b4714371ba419741b341734198319731a0314031))).map Grid.toRows)
private def box27793_6_gram1_run32 : Option (Grid 12) := box27793_6_gram1_run32Rows.map Grid.ofRows
private theorem box27793_6_gram1_run32_eq : (box27793_6_gram1_run0.bind (run row27793Orientation.signs 32 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031914086b986a9a3b8a1b854b7a6b5b1a571b471a47094a78476a375a360a3819398b184b14391a0918091b781b4714371ba419741b341734198319731a0314031)) = box27793_6_gram1_run32 := by decide +kernel

private def box27793_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram1_run32.bind (run row27793Orientation.signs 32 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031))).map Grid.toRows)
private def box27793_6_gram1_run64 : Option (Grid 12) := box27793_6_gram1_run64Rows.map Grid.ofRows
private theorem box27793_6_gram1_run64_eq : (box27793_6_gram1_run32.bind (run row27793Orientation.signs 32 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031)) = box27793_6_gram1_run64 := by decide +kernel

private def box27793_6_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram1_run64.bind (run row27793Orientation.signs 6 0x70636072706270b1b0617341))).map Grid.toRows)
private def box27793_6_gram1_run96 : Option (Grid 12) := box27793_6_gram1_run96Rows.map Grid.ofRows
private theorem box27793_6_gram1_run96_eq : (box27793_6_gram1_run64.bind (run row27793Orientation.signs 6 0x70636072706270b1b0617341)) = box27793_6_gram1_run96 := by decide +kernel

private theorem box27793_6_gram1_run : box27793_6_gram0_left.bind (run row27793Orientation.signs 102 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031914086b986a9a3b8a1b854b7a6b5b1a571b471a47094a78476a375a360a3819398b184b14391a0918091b781b4714371ba419741b341734198319731a0314031a3b8a6b5b1a5a1b471b4a78491a3819398b184b14391b4714371ba41a3b8b7a8b1a571a491a3ba41b1a5a1b4ba41b3a9b1a5ba6575a4ba71a19454a3a1934391) = box27793_6_gram1_run96 :=
  run_from_eq row27793Orientation.signs 32 70 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031914086b986a9a3b8a1b854b7a6b5b1a571b471a47094a78476a375a360a3819398b184b14391a0918091b781b4714371ba419741b341734198319731a0314031a3b8a6b5b1a5a1b471b4a78491a3819398b184b14391b4714371ba41a3b8b7a8b1a571a491a3ba41b1a5a1b4ba41b3a9b1a5ba6575a4ba71a19454a3a1934391 box27793_6_gram1_run0_eq (run_from_eq row27793Orientation.signs 32 38 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031914086b986a9a3b8a1b854b7a6b5b1a571b471a47094a78476a375a360a3819398b184b14391a0918091b781b4714371ba419741b341734198319731a0314031 box27793_6_gram1_run32_eq (run_from_eq row27793Orientation.signs 32 6 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031 box27793_6_gram1_run64_eq (box27793_6_gram1_run96_eq)))

def box27793_6_gram1 : Tree 12 := .close 102 0x70636072706270b1b061734161406130762060b9b7a8b0a8a08780a6a6b5b1a5b06571b471a450a47094a78476a360a3a0636072706284b14391b781b471ba4197417341b0415041a0314031914086b986a9a3b8a1b854b7a6b5b1a571b471a47094a78476a375a360a3819398b184b14391a0918091b781b4714371ba419741b341734198319731a0314031a3b8a6b5b1a5a1b471b4a78491a3819398b184b14391b4714371ba41a3b8b7a8b1a571a491a3ba41b1a5a1b4ba41b3a9b1a5ba6575a4ba71a19454a3a1934391
private theorem box27793_6_gram1_checked : box27793_6_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box27793_6_gram1_run (by decide +kernel)

private def box27793_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram0_right.bind (run row27793Orientation.signs 2 0x85a998b1))).map Grid.toRows)
private def box27793_6_gram2_run0 : Option (Grid 12) := box27793_6_gram2_run0Rows.map Grid.ofRows
private theorem box27793_6_gram2_run0_eq : (box27793_6_gram0_right.bind (run row27793Orientation.signs 2 0x85a998b1)) = box27793_6_gram2_run0 := by decide +kernel

private theorem box27793_6_gram2_run : box27793_6_gram0_right.bind (run row27793Orientation.signs 2 0x85a998b1) = box27793_6_gram2_run0 :=
  box27793_6_gram2_run0_eq

private def box27793_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_6_gram2_run0 0 0 1 9 (163868982514823) false).map Grid.toRows)
private def box27793_6_gram2_left : Option (Grid 12) := box27793_6_gram2_leftRows.map Grid.ofRows
private theorem box27793_6_gram2_left_eq : splitChild? row27793Orientation.signs box27793_6_gram2_run0 0 0 1 9 (163868982514823) false = box27793_6_gram2_left := by decide +kernel

private def box27793_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_6_gram2_run0 0 0 1 9 (163868982514823) true).map Grid.toRows)
private def box27793_6_gram2_right : Option (Grid 12) := box27793_6_gram2_rightRows.map Grid.ofRows
private theorem box27793_6_gram2_right_eq : splitChild? row27793Orientation.signs box27793_6_gram2_run0 0 0 1 9 (163868982514823) true = box27793_6_gram2_right := by decide +kernel

private def box27793_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram2_left.bind (run row27793Orientation.signs 6 0x7581b34154a34391b0919031))).map Grid.toRows)
private def box27793_6_gram3_run0 : Option (Grid 12) := box27793_6_gram3_run0Rows.map Grid.ofRows
private theorem box27793_6_gram3_run0_eq : (box27793_6_gram2_left.bind (run row27793Orientation.signs 6 0x7581b34154a34391b0919031)) = box27793_6_gram3_run0 := by decide +kernel

private theorem box27793_6_gram3_run : box27793_6_gram2_left.bind (run row27793Orientation.signs 6 0x7581b34154a34391b0919031) = box27793_6_gram3_run0 :=
  box27793_6_gram3_run0_eq

private def box27793_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_6_gram3_run0 0 0 5 9 (-55839208629749) false).map Grid.toRows)
private def box27793_6_gram3_left : Option (Grid 12) := box27793_6_gram3_leftRows.map Grid.ofRows
private theorem box27793_6_gram3_left_eq : splitChild? row27793Orientation.signs box27793_6_gram3_run0 0 0 5 9 (-55839208629749) false = box27793_6_gram3_left := by decide +kernel

private def box27793_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_6_gram3_run0 0 0 5 9 (-55839208629749) true).map Grid.toRows)
private def box27793_6_gram3_right : Option (Grid 12) := box27793_6_gram3_rightRows.map Grid.ofRows
private theorem box27793_6_gram3_right_eq : splitChild? row27793Orientation.signs box27793_6_gram3_run0 0 0 5 9 (-55839208629749) true = box27793_6_gram3_right := by decide +kernel

private def box27793_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram3_left.bind (run row27793Orientation.signs 31 0x706276b170b1b1a5ba95b6956195b06571a495a360a3a193a953607276b1ba61a0517051503163b953a9b695a395a1956195b36575a4a193a95354915091))).map Grid.toRows)
private def box27793_6_gram4_run0 : Option (Grid 12) := box27793_6_gram4_run0Rows.map Grid.ofRows
private theorem box27793_6_gram4_run0_eq : (box27793_6_gram3_left.bind (run row27793Orientation.signs 31 0x706276b170b1b1a5ba95b6956195b06571a495a360a3a193a953607276b1ba61a0517051503163b953a9b695a395a1956195b36575a4a193a95354915091)) = box27793_6_gram4_run0 := by decide +kernel

private theorem box27793_6_gram4_run : box27793_6_gram3_left.bind (run row27793Orientation.signs 31 0x706276b170b1b1a5ba95b6956195b06571a495a360a3a193a953607276b1ba61a0517051503163b953a9b695a395a1956195b36575a4a193a95354915091) = box27793_6_gram4_run0 :=
  box27793_6_gram4_run0_eq

def box27793_6_gram4 : Tree 12 := .close 31 0x706276b170b1b1a5ba95b6956195b06571a495a360a3a193a953607276b1ba61a0517051503163b953a9b695a395a1956195b36575a4a193a95354915091
private theorem box27793_6_gram4_checked : box27793_6_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27793_6_gram4_run (by decide +kernel)

private def box27793_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram3_right.bind (run row27793Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27793_6_gram5_run0 : Option (Grid 12) := box27793_6_gram5_run0Rows.map Grid.ofRows
private theorem box27793_6_gram5_run0_eq : (box27793_6_gram3_right.bind (run row27793Orientation.signs 1 0xb695)) = box27793_6_gram5_run0 := by decide +kernel

private theorem box27793_6_gram5_run : box27793_6_gram3_right.bind (run row27793Orientation.signs 1 0xb695) = box27793_6_gram5_run0 :=
  box27793_6_gram5_run0_eq

def box27793_6_gram5 : Tree 12 := .close 1 0xb695
private theorem box27793_6_gram5_checked : box27793_6_gram5.checkToFrom row27793Orientation.signs (fun _ => false) box27793_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27793_6_gram5_run (by decide +kernel)

def box27793_6_gram3 : Tree 12 := .split 6 0x7581b34154a34391b0919031 5 9 (-55839208629749) box27793_6_gram4 box27793_6_gram5
private theorem box27793_6_gram3_checked : box27793_6_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27793_6_gram3_run box27793_6_gram3_left_eq box27793_6_gram3_right_eq box27793_6_gram4_checked box27793_6_gram5_checked

private def box27793_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_6_gram2_right.bind (run row27793Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27793_6_gram6_run0 : Option (Grid 12) := box27793_6_gram6_run0Rows.map Grid.ofRows
private theorem box27793_6_gram6_run0_eq : (box27793_6_gram2_right.bind (run row27793Orientation.signs 1 0xb691)) = box27793_6_gram6_run0 := by decide +kernel

private theorem box27793_6_gram6_run : box27793_6_gram2_right.bind (run row27793Orientation.signs 1 0xb691) = box27793_6_gram6_run0 :=
  box27793_6_gram6_run0_eq

def box27793_6_gram6 : Tree 12 := .close 1 0xb691
private theorem box27793_6_gram6_checked : box27793_6_gram6.checkToFrom row27793Orientation.signs (fun _ => false) box27793_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27793_6_gram6_run (by decide +kernel)

def box27793_6_gram2 : Tree 12 := .split 2 0x85a998b1 1 9 (163868982514823) box27793_6_gram3 box27793_6_gram6
private theorem box27793_6_gram2_checked : box27793_6_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_6_gram2_run box27793_6_gram2_left_eq box27793_6_gram2_right_eq box27793_6_gram3_checked box27793_6_gram6_checked

def box27793_6_gram0 : Tree 12 := .split 14 0x71b4a653b78163a971b4a653b78163a9b695a78495a3a093a65384b1 1 9 (124331750457528) box27793_6_gram1 box27793_6_gram2
private theorem box27793_6_gram0_checked : box27793_6_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_6_start = true :=
  Tree.checkToFrom_split_eq box27793_6_gram0_run box27793_6_gram0_left_eq box27793_6_gram0_right_eq box27793_6_gram1_checked box27793_6_gram2_checked

def box27793_6 : CoherenceTree 12 := .box box27793_6_gram0

theorem box27793_6_checked : box27793_6.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27793_6_gram0)
    box27793_6_start_eq box27793_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
