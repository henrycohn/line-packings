module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27793_4_start : Option (Grid 12) := box27793_4_startRows.map Grid.ofRows
private theorem box27793_4_start_eq : (some (angleStart row27793Pattern row27793Cuts (205265626766245, 205635062673177))) = box27793_4_start := by decide +kernel

private def box27793_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_start.bind (run row27793Orientation.signs 6 0x71b4a78495a3a09384b1b781))).map Grid.toRows)
private def box27793_4_gram0_run0 : Option (Grid 12) := box27793_4_gram0_run0Rows.map Grid.ofRows
private theorem box27793_4_gram0_run0_eq : (box27793_4_start.bind (run row27793Orientation.signs 6 0x71b4a78495a3a09384b1b781)) = box27793_4_gram0_run0 := by decide +kernel

private theorem box27793_4_gram0_run : box27793_4_start.bind (run row27793Orientation.signs 6 0x71b4a78495a3a09384b1b781) = box27793_4_gram0_run0 :=
  box27793_4_gram0_run0_eq

private def box27793_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram0_run0 0 0 1 9 (124692501956672) false).map Grid.toRows)
private def box27793_4_gram0_left : Option (Grid 12) := box27793_4_gram0_leftRows.map Grid.ofRows
private theorem box27793_4_gram0_left_eq : splitChild? row27793Orientation.signs box27793_4_gram0_run0 0 0 1 9 (124692501956672) false = box27793_4_gram0_left := by decide +kernel

private def box27793_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram0_run0 0 0 1 9 (124692501956672) true).map Grid.toRows)
private def box27793_4_gram0_right : Option (Grid 12) := box27793_4_gram0_rightRows.map Grid.ofRows
private theorem box27793_4_gram0_right_eq : splitChild? row27793Orientation.signs box27793_4_gram0_run0 0 0 1 9 (124692501956672) true = box27793_4_gram0_right := by decide +kernel

private def box27793_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram0_left.bind (run row27793Orientation.signs 1 0xa193))).map Grid.toRows)
private def box27793_4_gram1_run0 : Option (Grid 12) := box27793_4_gram1_run0Rows.map Grid.ofRows
private theorem box27793_4_gram1_run0_eq : (box27793_4_gram0_left.bind (run row27793Orientation.signs 1 0xa193)) = box27793_4_gram1_run0 := by decide +kernel

private theorem box27793_4_gram1_run : box27793_4_gram0_left.bind (run row27793Orientation.signs 1 0xa193) = box27793_4_gram1_run0 :=
  box27793_4_gram1_run0_eq

private def box27793_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram1_run0 0 0 1 9 (84221221598420) false).map Grid.toRows)
private def box27793_4_gram1_left : Option (Grid 12) := box27793_4_gram1_leftRows.map Grid.ofRows
private theorem box27793_4_gram1_left_eq : splitChild? row27793Orientation.signs box27793_4_gram1_run0 0 0 1 9 (84221221598420) false = box27793_4_gram1_left := by decide +kernel

private def box27793_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram1_run0 0 0 1 9 (84221221598420) true).map Grid.toRows)
private def box27793_4_gram1_right : Option (Grid 12) := box27793_4_gram1_rightRows.map Grid.ofRows
private theorem box27793_4_gram1_right_eq : splitChild? row27793Orientation.signs box27793_4_gram1_run0 0 0 1 9 (84221221598420) true = box27793_4_gram1_right := by decide +kernel

private def box27793_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram1_left.bind (run row27793Orientation.signs 2 0xa7434391))).map Grid.toRows)
private def box27793_4_gram2_run0 : Option (Grid 12) := box27793_4_gram2_run0Rows.map Grid.ofRows
private theorem box27793_4_gram2_run0_eq : (box27793_4_gram1_left.bind (run row27793Orientation.signs 2 0xa7434391)) = box27793_4_gram2_run0 := by decide +kernel

private theorem box27793_4_gram2_run : box27793_4_gram1_left.bind (run row27793Orientation.signs 2 0xa7434391) = box27793_4_gram2_run0 :=
  box27793_4_gram2_run0_eq

def box27793_4_gram2 : Tree 12 := .close 2 0xa7434391
private theorem box27793_4_gram2_checked : box27793_4_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27793_4_gram2_run (by decide +kernel)

private def box27793_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram1_right.bind (run row27793Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27793_4_gram3_run0 : Option (Grid 12) := box27793_4_gram3_run0Rows.map Grid.ofRows
private theorem box27793_4_gram3_run0_eq : (box27793_4_gram1_right.bind (run row27793Orientation.signs 1 0x4391)) = box27793_4_gram3_run0 := by decide +kernel

private theorem box27793_4_gram3_run : box27793_4_gram1_right.bind (run row27793Orientation.signs 1 0x4391) = box27793_4_gram3_run0 :=
  box27793_4_gram3_run0_eq

private def box27793_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram3_run0 0 0 5 9 (-58029984667680) false).map Grid.toRows)
private def box27793_4_gram3_left : Option (Grid 12) := box27793_4_gram3_leftRows.map Grid.ofRows
private theorem box27793_4_gram3_left_eq : splitChild? row27793Orientation.signs box27793_4_gram3_run0 0 0 5 9 (-58029984667680) false = box27793_4_gram3_left := by decide +kernel

private def box27793_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram3_run0 0 0 5 9 (-58029984667680) true).map Grid.toRows)
private def box27793_4_gram3_right : Option (Grid 12) := box27793_4_gram3_rightRows.map Grid.ofRows
private theorem box27793_4_gram3_right_eq : splitChild? row27793Orientation.signs box27793_4_gram3_run0 0 0 5 9 (-58029984667680) true = box27793_4_gram3_right := by decide +kernel

private def box27793_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram3_left.bind (run row27793Orientation.signs 14 0x76a3a6537341973163a971a4b695a395a19595a3a953a65353a9a395))).map Grid.toRows)
private def box27793_4_gram4_run0 : Option (Grid 12) := box27793_4_gram4_run0Rows.map Grid.ofRows
private theorem box27793_4_gram4_run0_eq : (box27793_4_gram3_left.bind (run row27793Orientation.signs 14 0x76a3a6537341973163a971a4b695a395a19595a3a953a65353a9a395)) = box27793_4_gram4_run0 := by decide +kernel

private theorem box27793_4_gram4_run : box27793_4_gram3_left.bind (run row27793Orientation.signs 14 0x76a3a6537341973163a971a4b695a395a19595a3a953a65353a9a395) = box27793_4_gram4_run0 :=
  box27793_4_gram4_run0_eq

private def box27793_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram4_run0 0 0 1 9 (104456861777546) false).map Grid.toRows)
private def box27793_4_gram4_left : Option (Grid 12) := box27793_4_gram4_leftRows.map Grid.ofRows
private theorem box27793_4_gram4_left_eq : splitChild? row27793Orientation.signs box27793_4_gram4_run0 0 0 1 9 (104456861777546) false = box27793_4_gram4_left := by decide +kernel

private def box27793_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram4_run0 0 0 1 9 (104456861777546) true).map Grid.toRows)
private def box27793_4_gram4_right : Option (Grid 12) := box27793_4_gram4_rightRows.map Grid.ofRows
private theorem box27793_4_gram4_right_eq : splitChild? row27793Orientation.signs box27793_4_gram4_run0 0 0 1 9 (104456861777546) true = box27793_4_gram4_right := by decide +kernel

private def box27793_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram4_left.bind (run row27793Orientation.signs 20 0x762060b970a8b06550a4709476a3a063a7436072549173914391b091a09180917091974197319031))).map Grid.toRows)
private def box27793_4_gram5_run0 : Option (Grid 12) := box27793_4_gram5_run0Rows.map Grid.ofRows
private theorem box27793_4_gram5_run0_eq : (box27793_4_gram4_left.bind (run row27793Orientation.signs 20 0x762060b970a8b06550a4709476a3a063a7436072549173914391b091a09180917091974197319031)) = box27793_4_gram5_run0 := by decide +kernel

private theorem box27793_4_gram5_run : box27793_4_gram4_left.bind (run row27793Orientation.signs 20 0x762060b970a8b06550a4709476a3a063a7436072549173914391b091a09180917091974197319031) = box27793_4_gram5_run0 :=
  box27793_4_gram5_run0_eq

def box27793_4_gram5 : Tree 12 := .close 20 0x762060b970a8b06550a4709476a3a063a7436072549173914391b091a09180917091974197319031
private theorem box27793_4_gram5_checked : box27793_4_gram5.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27793_4_gram5_run (by decide +kernel)

private def box27793_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram4_right.bind (run row27793Orientation.signs 20 0x706276b170b1b0616190613060b9b06550a460a3a06360725491b091a09170915091409197419031))).map Grid.toRows)
private def box27793_4_gram6_run0 : Option (Grid 12) := box27793_4_gram6_run0Rows.map Grid.ofRows
private theorem box27793_4_gram6_run0_eq : (box27793_4_gram4_right.bind (run row27793Orientation.signs 20 0x706276b170b1b0616190613060b9b06550a460a3a06360725491b091a09170915091409197419031)) = box27793_4_gram6_run0 := by decide +kernel

private theorem box27793_4_gram6_run : box27793_4_gram4_right.bind (run row27793Orientation.signs 20 0x706276b170b1b0616190613060b9b06550a460a3a06360725491b091a09170915091409197419031) = box27793_4_gram6_run0 :=
  box27793_4_gram6_run0_eq

def box27793_4_gram6 : Tree 12 := .close 20 0x706276b170b1b0616190613060b9b06550a460a3a06360725491b091a09170915091409197419031
private theorem box27793_4_gram6_checked : box27793_4_gram6.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27793_4_gram6_run (by decide +kernel)

def box27793_4_gram4 : Tree 12 := .split 14 0x76a3a6537341973163a971a4b695a395a19595a3a953a65353a9a395 1 9 (104456861777546) box27793_4_gram5 box27793_4_gram6
private theorem box27793_4_gram4_checked : box27793_4_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27793_4_gram4_run box27793_4_gram4_left_eq box27793_4_gram4_right_eq box27793_4_gram5_checked box27793_4_gram6_checked

private def box27793_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram3_right.bind (run row27793Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27793_4_gram7_run0 : Option (Grid 12) := box27793_4_gram7_run0Rows.map Grid.ofRows
private theorem box27793_4_gram7_run0_eq : (box27793_4_gram3_right.bind (run row27793Orientation.signs 1 0xb695)) = box27793_4_gram7_run0 := by decide +kernel

private theorem box27793_4_gram7_run : box27793_4_gram3_right.bind (run row27793Orientation.signs 1 0xb695) = box27793_4_gram7_run0 :=
  box27793_4_gram7_run0_eq

def box27793_4_gram7 : Tree 12 := .close 1 0xb695
private theorem box27793_4_gram7_checked : box27793_4_gram7.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27793_4_gram7_run (by decide +kernel)

def box27793_4_gram3 : Tree 12 := .split 1 0x4391 5 9 (-58029984667680) box27793_4_gram4 box27793_4_gram7
private theorem box27793_4_gram3_checked : box27793_4_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27793_4_gram3_run box27793_4_gram3_left_eq box27793_4_gram3_right_eq box27793_4_gram4_checked box27793_4_gram7_checked

def box27793_4_gram1 : Tree 12 := .split 1 0xa193 1 9 (84221221598420) box27793_4_gram2 box27793_4_gram3
private theorem box27793_4_gram1_checked : box27793_4_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27793_4_gram1_run box27793_4_gram1_left_eq box27793_4_gram1_right_eq box27793_4_gram2_checked box27793_4_gram3_checked

private theorem box27793_4_gram8_run : box27793_4_gram0_right.bind (run row27793Orientation.signs 0 0x0) = box27793_4_gram0_right :=
  run_from_zero row27793Orientation.signs 0 box27793_4_gram0_right

private def box27793_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram0_right 0 0 1 9 (165163782314924) false).map Grid.toRows)
private def box27793_4_gram8_left : Option (Grid 12) := box27793_4_gram8_leftRows.map Grid.ofRows
private theorem box27793_4_gram8_left_eq : splitChild? row27793Orientation.signs box27793_4_gram0_right 0 0 1 9 (165163782314924) false = box27793_4_gram8_left := by decide +kernel

private def box27793_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram0_right 0 0 1 9 (165163782314924) true).map Grid.toRows)
private def box27793_4_gram8_right : Option (Grid 12) := box27793_4_gram8_rightRows.map Grid.ofRows
private theorem box27793_4_gram8_right_eq : splitChild? row27793Orientation.signs box27793_4_gram0_right 0 0 1 9 (165163782314924) true = box27793_4_gram8_right := by decide +kernel

private def box27793_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram8_left.bind (run row27793Orientation.signs 5 0x75b454a34391b0919031))).map Grid.toRows)
private def box27793_4_gram9_run0 : Option (Grid 12) := box27793_4_gram9_run0Rows.map Grid.ofRows
private theorem box27793_4_gram9_run0_eq : (box27793_4_gram8_left.bind (run row27793Orientation.signs 5 0x75b454a34391b0919031)) = box27793_4_gram9_run0 := by decide +kernel

private theorem box27793_4_gram9_run : box27793_4_gram8_left.bind (run row27793Orientation.signs 5 0x75b454a34391b0919031) = box27793_4_gram9_run0 :=
  box27793_4_gram9_run0_eq

private def box27793_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram9_run0 0 0 5 9 (-58029984667680) false).map Grid.toRows)
private def box27793_4_gram9_left : Option (Grid 12) := box27793_4_gram9_leftRows.map Grid.ofRows
private theorem box27793_4_gram9_left_eq : splitChild? row27793Orientation.signs box27793_4_gram9_run0 0 0 5 9 (-58029984667680) false = box27793_4_gram9_left := by decide +kernel

private def box27793_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_4_gram9_run0 0 0 5 9 (-58029984667680) true).map Grid.toRows)
private def box27793_4_gram9_right : Option (Grid 12) := box27793_4_gram9_rightRows.map Grid.ofRows
private theorem box27793_4_gram9_right_eq : splitChild? row27793Orientation.signs box27793_4_gram9_run0 0 0 5 9 (-58029984667680) true = box27793_4_gram9_right := by decide +kernel

private def box27793_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram9_left.bind (run row27793Orientation.signs 26 0x1063607276b170b163b963a9b365b06571a460a3a193a953a653607276b1a0517051b341503153a9b695a195619575a454915091))).map Grid.toRows)
private def box27793_4_gram10_run0 : Option (Grid 12) := box27793_4_gram10_run0Rows.map Grid.ofRows
private theorem box27793_4_gram10_run0_eq : (box27793_4_gram9_left.bind (run row27793Orientation.signs 26 0x1063607276b170b163b963a9b365b06571a460a3a193a953a653607276b1a0517051b341503153a9b695a195619575a454915091)) = box27793_4_gram10_run0 := by decide +kernel

private theorem box27793_4_gram10_run : box27793_4_gram9_left.bind (run row27793Orientation.signs 26 0x1063607276b170b163b963a9b365b06571a460a3a193a953a653607276b1a0517051b341503153a9b695a195619575a454915091) = box27793_4_gram10_run0 :=
  box27793_4_gram10_run0_eq

def box27793_4_gram10 : Tree 12 := .close 26 0x1063607276b170b163b963a9b365b06571a460a3a193a953a653607276b1a0517051b341503153a9b695a195619575a454915091
private theorem box27793_4_gram10_checked : box27793_4_gram10.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27793_4_gram10_run (by decide +kernel)

private def box27793_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram9_right.bind (run row27793Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27793_4_gram11_run0 : Option (Grid 12) := box27793_4_gram11_run0Rows.map Grid.ofRows
private theorem box27793_4_gram11_run0_eq : (box27793_4_gram9_right.bind (run row27793Orientation.signs 1 0xb695)) = box27793_4_gram11_run0 := by decide +kernel

private theorem box27793_4_gram11_run : box27793_4_gram9_right.bind (run row27793Orientation.signs 1 0xb695) = box27793_4_gram11_run0 :=
  box27793_4_gram11_run0_eq

def box27793_4_gram11 : Tree 12 := .close 1 0xb695
private theorem box27793_4_gram11_checked : box27793_4_gram11.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27793_4_gram11_run (by decide +kernel)

def box27793_4_gram9 : Tree 12 := .split 5 0x75b454a34391b0919031 5 9 (-58029984667680) box27793_4_gram10 box27793_4_gram11
private theorem box27793_4_gram9_checked : box27793_4_gram9.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27793_4_gram9_run box27793_4_gram9_left_eq box27793_4_gram9_right_eq box27793_4_gram10_checked box27793_4_gram11_checked

private def box27793_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_4_gram8_right.bind (run row27793Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27793_4_gram12_run0 : Option (Grid 12) := box27793_4_gram12_run0Rows.map Grid.ofRows
private theorem box27793_4_gram12_run0_eq : (box27793_4_gram8_right.bind (run row27793Orientation.signs 1 0xb691)) = box27793_4_gram12_run0 := by decide +kernel

private theorem box27793_4_gram12_run : box27793_4_gram8_right.bind (run row27793Orientation.signs 1 0xb691) = box27793_4_gram12_run0 :=
  box27793_4_gram12_run0_eq

def box27793_4_gram12 : Tree 12 := .close 1 0xb691
private theorem box27793_4_gram12_checked : box27793_4_gram12.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27793_4_gram12_run (by decide +kernel)

def box27793_4_gram8 : Tree 12 := .split 0 0x0 1 9 (165163782314924) box27793_4_gram9 box27793_4_gram12
private theorem box27793_4_gram8_checked : box27793_4_gram8.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_4_gram8_run box27793_4_gram8_left_eq box27793_4_gram8_right_eq box27793_4_gram9_checked box27793_4_gram12_checked

def box27793_4_gram0 : Tree 12 := .split 6 0x71b4a78495a3a09384b1b781 1 9 (124692501956672) box27793_4_gram1 box27793_4_gram8
private theorem box27793_4_gram0_checked : box27793_4_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_4_start = true :=
  Tree.checkToFrom_split_eq box27793_4_gram0_run box27793_4_gram0_left_eq box27793_4_gram0_right_eq box27793_4_gram1_checked box27793_4_gram8_checked

def box27793_4 : CoherenceTree 12 := .box box27793_4_gram0

theorem box27793_4_checked : box27793_4.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27793_4_gram0)
    box27793_4_start_eq box27793_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
