module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Box15.Bounds

/-! # Gram checks for row 28022 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28022_15_gram10_run : box28022_15_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_15_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_15_gram0_right

private def box28022_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram0_right 0 0 1 11 (86944948479259) false).map Grid.toRows)
private def box28022_15_gram10_left : Option (Grid 12) := box28022_15_gram10_leftRows.map Grid.ofRows
private theorem box28022_15_gram10_left_eq : splitChild? row28022Orientation.signs box28022_15_gram0_right 0 0 1 11 (86944948479259) false = box28022_15_gram10_left := by decide +kernel

private def box28022_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram0_right 0 0 1 11 (86944948479259) true).map Grid.toRows)
private def box28022_15_gram10_right : Option (Grid 12) := box28022_15_gram10_rightRows.map Grid.ofRows
private theorem box28022_15_gram10_right_eq : splitChild? row28022Orientation.signs box28022_15_gram0_right 0 0 1 11 (86944948479259) true = box28022_15_gram10_right := by decide +kernel

private def box28022_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram10_left.bind (run row28022Orientation.signs 1 0xb091))).map Grid.toRows)
private def box28022_15_gram11_run0 : Option (Grid 12) := box28022_15_gram11_run0Rows.map Grid.ofRows
private theorem box28022_15_gram11_run0_eq : (box28022_15_gram10_left.bind (run row28022Orientation.signs 1 0xb091)) = box28022_15_gram11_run0 := by decide +kernel

private theorem box28022_15_gram11_run : box28022_15_gram10_left.bind (run row28022Orientation.signs 1 0xb091) = box28022_15_gram11_run0 :=
  box28022_15_gram11_run0_eq

private def box28022_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram11_run0 0 0 3 11 (-74831993377562) false).map Grid.toRows)
private def box28022_15_gram11_left : Option (Grid 12) := box28022_15_gram11_leftRows.map Grid.ofRows
private theorem box28022_15_gram11_left_eq : splitChild? row28022Orientation.signs box28022_15_gram11_run0 0 0 3 11 (-74831993377562) false = box28022_15_gram11_left := by decide +kernel

private def box28022_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram11_run0 0 0 3 11 (-74831993377562) true).map Grid.toRows)
private def box28022_15_gram11_right : Option (Grid 12) := box28022_15_gram11_rightRows.map Grid.ofRows
private theorem box28022_15_gram11_right_eq : splitChild? row28022Orientation.signs box28022_15_gram11_run0 0 0 3 11 (-74831993377562) true = box28022_15_gram11_right := by decide +kernel

private def box28022_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram11_left.bind (run row28022Orientation.signs 1 0xb083))).map Grid.toRows)
private def box28022_15_gram12_run0 : Option (Grid 12) := box28022_15_gram12_run0Rows.map Grid.ofRows
private theorem box28022_15_gram12_run0_eq : (box28022_15_gram11_left.bind (run row28022Orientation.signs 1 0xb083)) = box28022_15_gram12_run0 := by decide +kernel

private theorem box28022_15_gram12_run : box28022_15_gram11_left.bind (run row28022Orientation.signs 1 0xb083) = box28022_15_gram12_run0 :=
  box28022_15_gram12_run0_eq

private def box28022_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram12_run0 0 0 1 11 (58410660216430) false).map Grid.toRows)
private def box28022_15_gram12_left : Option (Grid 12) := box28022_15_gram12_leftRows.map Grid.ofRows
private theorem box28022_15_gram12_left_eq : splitChild? row28022Orientation.signs box28022_15_gram12_run0 0 0 1 11 (58410660216430) false = box28022_15_gram12_left := by decide +kernel

private def box28022_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram12_run0 0 0 1 11 (58410660216430) true).map Grid.toRows)
private def box28022_15_gram12_right : Option (Grid 12) := box28022_15_gram12_rightRows.map Grid.ofRows
private theorem box28022_15_gram12_right_eq : splitChild? row28022Orientation.signs box28022_15_gram12_run0 0 0 1 11 (58410660216430) true = box28022_15_gram12_right := by decide +kernel

private def box28022_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram12_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_15_gram13_run0 : Option (Grid 12) := box28022_15_gram13_run0Rows.map Grid.ofRows
private theorem box28022_15_gram13_run0_eq : (box28022_15_gram12_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_15_gram13_run0 := by decide +kernel

private theorem box28022_15_gram13_run : box28022_15_gram12_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_15_gram13_run0 :=
  box28022_15_gram13_run0_eq

def box28022_15_gram13 : Tree 12 := .close 1 0xb031
private theorem box28022_15_gram13_checked : box28022_15_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram13_run (by decide +kernel)

private def box28022_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram12_right.bind (run row28022Orientation.signs 6 0xb481b49094308493908398b1))).map Grid.toRows)
private def box28022_15_gram14_run0 : Option (Grid 12) := box28022_15_gram14_run0Rows.map Grid.ofRows
private theorem box28022_15_gram14_run0_eq : (box28022_15_gram12_right.bind (run row28022Orientation.signs 6 0xb481b49094308493908398b1)) = box28022_15_gram14_run0 := by decide +kernel

private theorem box28022_15_gram14_run : box28022_15_gram12_right.bind (run row28022Orientation.signs 6 0xb481b49094308493908398b1) = box28022_15_gram14_run0 :=
  box28022_15_gram14_run0_eq

private def box28022_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram14_run0 0 0 3 11 (-97309804089542) false).map Grid.toRows)
private def box28022_15_gram14_left : Option (Grid 12) := box28022_15_gram14_leftRows.map Grid.ofRows
private theorem box28022_15_gram14_left_eq : splitChild? row28022Orientation.signs box28022_15_gram14_run0 0 0 3 11 (-97309804089542) false = box28022_15_gram14_left := by decide +kernel

private def box28022_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram14_run0 0 0 3 11 (-97309804089542) true).map Grid.toRows)
private def box28022_15_gram14_right : Option (Grid 12) := box28022_15_gram14_rightRows.map Grid.ofRows
private theorem box28022_15_gram14_right_eq : splitChild? row28022Orientation.signs box28022_15_gram14_run0 0 0 3 11 (-97309804089542) true = box28022_15_gram14_right := by decide +kernel

private def box28022_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram14_left.bind (run row28022Orientation.signs 7 0x659195b1b0916091914394b3b083))).map Grid.toRows)
private def box28022_15_gram15_run0 : Option (Grid 12) := box28022_15_gram15_run0Rows.map Grid.ofRows
private theorem box28022_15_gram15_run0_eq : (box28022_15_gram14_left.bind (run row28022Orientation.signs 7 0x659195b1b0916091914394b3b083)) = box28022_15_gram15_run0 := by decide +kernel

private theorem box28022_15_gram15_run : box28022_15_gram14_left.bind (run row28022Orientation.signs 7 0x659195b1b0916091914394b3b083) = box28022_15_gram15_run0 :=
  box28022_15_gram15_run0_eq

private def box28022_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram15_run0 0 0 1 11 (72677804347844) false).map Grid.toRows)
private def box28022_15_gram15_left : Option (Grid 12) := box28022_15_gram15_leftRows.map Grid.ofRows
private theorem box28022_15_gram15_left_eq : splitChild? row28022Orientation.signs box28022_15_gram15_run0 0 0 1 11 (72677804347844) false = box28022_15_gram15_left := by decide +kernel

private def box28022_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram15_run0 0 0 1 11 (72677804347844) true).map Grid.toRows)
private def box28022_15_gram15_right : Option (Grid 12) := box28022_15_gram15_rightRows.map Grid.ofRows
private theorem box28022_15_gram15_right_eq : splitChild? row28022Orientation.signs box28022_15_gram15_run0 0 0 1 11 (72677804347844) true = box28022_15_gram15_right := by decide +kernel

private def box28022_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram15_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_15_gram16_run0 : Option (Grid 12) := box28022_15_gram16_run0Rows.map Grid.ofRows
private theorem box28022_15_gram16_run0_eq : (box28022_15_gram15_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_15_gram16_run0 := by decide +kernel

private theorem box28022_15_gram16_run : box28022_15_gram15_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_15_gram16_run0 :=
  box28022_15_gram16_run0_eq

def box28022_15_gram16 : Tree 12 := .close 1 0xb031
private theorem box28022_15_gram16_checked : box28022_15_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram16_run (by decide +kernel)

private def box28022_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram15_right.bind (run row28022Orientation.signs 4 0x541065b150b1b691))).map Grid.toRows)
private def box28022_15_gram17_run0 : Option (Grid 12) := box28022_15_gram17_run0Rows.map Grid.ofRows
private theorem box28022_15_gram17_run0_eq : (box28022_15_gram15_right.bind (run row28022Orientation.signs 4 0x541065b150b1b691)) = box28022_15_gram17_run0 := by decide +kernel

private theorem box28022_15_gram17_run : box28022_15_gram15_right.bind (run row28022Orientation.signs 4 0x541065b150b1b691) = box28022_15_gram17_run0 :=
  box28022_15_gram17_run0_eq

private def box28022_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram17_run0 0 0 3 11 (-108548709445532) false).map Grid.toRows)
private def box28022_15_gram17_left : Option (Grid 12) := box28022_15_gram17_leftRows.map Grid.ofRows
private theorem box28022_15_gram17_left_eq : splitChild? row28022Orientation.signs box28022_15_gram17_run0 0 0 3 11 (-108548709445532) false = box28022_15_gram17_left := by decide +kernel

private def box28022_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram17_run0 0 0 3 11 (-108548709445532) true).map Grid.toRows)
private def box28022_15_gram17_right : Option (Grid 12) := box28022_15_gram17_rightRows.map Grid.ofRows
private theorem box28022_15_gram17_right_eq : splitChild? row28022Orientation.signs box28022_15_gram17_run0 0 0 3 11 (-108548709445532) true = box28022_15_gram17_right := by decide +kernel

private def box28022_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram17_left.bind (run row28022Orientation.signs 32 0x50a4a062a29192612190a287a1b5ba64a893a953a65382919261504195b0216065a46184a964849381939083a653914354b1869163b460b498b394b3b493b083))).map Grid.toRows)
private def box28022_15_gram18_run0 : Option (Grid 12) := box28022_15_gram18_run0Rows.map Grid.ofRows
private theorem box28022_15_gram18_run0_eq : (box28022_15_gram17_left.bind (run row28022Orientation.signs 32 0x50a4a062a29192612190a287a1b5ba64a893a953a65382919261504195b0216065a46184a964849381939083a653914354b1869163b460b498b394b3b493b083)) = box28022_15_gram18_run0 := by decide +kernel

private theorem box28022_15_gram18_run : box28022_15_gram17_left.bind (run row28022Orientation.signs 32 0x50a4a062a29192612190a287a1b5ba64a893a953a65382919261504195b0216065a46184a964849381939083a653914354b1869163b460b498b394b3b493b083) = box28022_15_gram18_run0 :=
  box28022_15_gram18_run0_eq

def box28022_15_gram18 : Tree 12 := .close 32 0x50a4a062a29192612190a287a1b5ba64a893a953a65382919261504195b0216065a46184a964849381939083a653914354b1869163b460b498b394b3b493b083
private theorem box28022_15_gram18_checked : box28022_15_gram18.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram18_run (by decide +kernel)

private def box28022_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram17_right.bind (run row28022Orientation.signs 3 0xb041b431b031))).map Grid.toRows)
private def box28022_15_gram19_run0 : Option (Grid 12) := box28022_15_gram19_run0Rows.map Grid.ofRows
private theorem box28022_15_gram19_run0_eq : (box28022_15_gram17_right.bind (run row28022Orientation.signs 3 0xb041b431b031)) = box28022_15_gram19_run0 := by decide +kernel

private theorem box28022_15_gram19_run : box28022_15_gram17_right.bind (run row28022Orientation.signs 3 0xb041b431b031) = box28022_15_gram19_run0 :=
  box28022_15_gram19_run0_eq

def box28022_15_gram19 : Tree 12 := .close 3 0xb041b431b031
private theorem box28022_15_gram19_checked : box28022_15_gram19.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram19_run (by decide +kernel)

def box28022_15_gram17 : Tree 12 := .split 4 0x541065b150b1b691 3 11 (-108548709445532) box28022_15_gram18 box28022_15_gram19
private theorem box28022_15_gram17_checked : box28022_15_gram17.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram17_run box28022_15_gram17_left_eq box28022_15_gram17_right_eq box28022_15_gram18_checked box28022_15_gram19_checked

def box28022_15_gram15 : Tree 12 := .split 7 0x659195b1b0916091914394b3b083 1 11 (72677804347844) box28022_15_gram16 box28022_15_gram17
private theorem box28022_15_gram15_checked : box28022_15_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram15_run box28022_15_gram15_left_eq box28022_15_gram15_right_eq box28022_15_gram16_checked box28022_15_gram17_checked

private def box28022_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram14_right.bind (run row28022Orientation.signs 2 0xb431b430))).map Grid.toRows)
private def box28022_15_gram20_run0 : Option (Grid 12) := box28022_15_gram20_run0Rows.map Grid.ofRows
private theorem box28022_15_gram20_run0_eq : (box28022_15_gram14_right.bind (run row28022Orientation.signs 2 0xb431b430)) = box28022_15_gram20_run0 := by decide +kernel

private theorem box28022_15_gram20_run : box28022_15_gram14_right.bind (run row28022Orientation.signs 2 0xb431b430) = box28022_15_gram20_run0 :=
  box28022_15_gram20_run0_eq

def box28022_15_gram20 : Tree 12 := .close 2 0xb431b430
private theorem box28022_15_gram20_checked : box28022_15_gram20.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram20_run (by decide +kernel)

def box28022_15_gram14 : Tree 12 := .split 6 0xb481b49094308493908398b1 3 11 (-97309804089542) box28022_15_gram15 box28022_15_gram20
private theorem box28022_15_gram14_checked : box28022_15_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram14_run box28022_15_gram14_left_eq box28022_15_gram14_right_eq box28022_15_gram15_checked box28022_15_gram20_checked

def box28022_15_gram12 : Tree 12 := .split 1 0xb083 1 11 (58410660216430) box28022_15_gram13 box28022_15_gram14
private theorem box28022_15_gram12_checked : box28022_15_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram12_run box28022_15_gram12_left_eq box28022_15_gram12_right_eq box28022_15_gram13_checked box28022_15_gram14_checked

private def box28022_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram11_right.bind (run row28022Orientation.signs 2 0xb093b031))).map Grid.toRows)
private def box28022_15_gram21_run0 : Option (Grid 12) := box28022_15_gram21_run0Rows.map Grid.ofRows
private theorem box28022_15_gram21_run0_eq : (box28022_15_gram11_right.bind (run row28022Orientation.signs 2 0xb093b031)) = box28022_15_gram21_run0 := by decide +kernel

private theorem box28022_15_gram21_run : box28022_15_gram11_right.bind (run row28022Orientation.signs 2 0xb093b031) = box28022_15_gram21_run0 :=
  box28022_15_gram21_run0_eq

def box28022_15_gram21 : Tree 12 := .close 2 0xb093b031
private theorem box28022_15_gram21_checked : box28022_15_gram21.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram21_run (by decide +kernel)

def box28022_15_gram11 : Tree 12 := .split 1 0xb091 3 11 (-74831993377562) box28022_15_gram12 box28022_15_gram21
private theorem box28022_15_gram11_checked : box28022_15_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram11_run box28022_15_gram11_left_eq box28022_15_gram11_right_eq box28022_15_gram12_checked box28022_15_gram21_checked

private def box28022_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram10_right.bind (run row28022Orientation.signs 1 0xb195))).map Grid.toRows)
private def box28022_15_gram22_run0 : Option (Grid 12) := box28022_15_gram22_run0Rows.map Grid.ofRows
private theorem box28022_15_gram22_run0_eq : (box28022_15_gram10_right.bind (run row28022Orientation.signs 1 0xb195)) = box28022_15_gram22_run0 := by decide +kernel

private theorem box28022_15_gram22_run : box28022_15_gram10_right.bind (run row28022Orientation.signs 1 0xb195) = box28022_15_gram22_run0 :=
  box28022_15_gram22_run0_eq

private def box28022_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram22_run0 0 0 3 11 (-74831993377562) false).map Grid.toRows)
private def box28022_15_gram22_left : Option (Grid 12) := box28022_15_gram22_leftRows.map Grid.ofRows
private theorem box28022_15_gram22_left_eq : splitChild? row28022Orientation.signs box28022_15_gram22_run0 0 0 3 11 (-74831993377562) false = box28022_15_gram22_left := by decide +kernel

private def box28022_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram22_run0 0 0 3 11 (-74831993377562) true).map Grid.toRows)
private def box28022_15_gram22_right : Option (Grid 12) := box28022_15_gram22_rightRows.map Grid.ofRows
private theorem box28022_15_gram22_right_eq : splitChild? row28022Orientation.signs box28022_15_gram22_run0 0 0 3 11 (-74831993377562) true = box28022_15_gram22_right := by decide +kernel

private theorem box28022_15_gram23_run : box28022_15_gram22_left.bind (run row28022Orientation.signs 0 0x0) = box28022_15_gram22_left :=
  run_from_zero row28022Orientation.signs 0 box28022_15_gram22_left

private def box28022_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram22_left 0 0 1 11 (111016955390759) false).map Grid.toRows)
private def box28022_15_gram23_left : Option (Grid 12) := box28022_15_gram23_leftRows.map Grid.ofRows
private theorem box28022_15_gram23_left_eq : splitChild? row28022Orientation.signs box28022_15_gram22_left 0 0 1 11 (111016955390759) false = box28022_15_gram23_left := by decide +kernel

private def box28022_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram22_left 0 0 1 11 (111016955390759) true).map Grid.toRows)
private def box28022_15_gram23_right : Option (Grid 12) := box28022_15_gram23_rightRows.map Grid.ofRows
private theorem box28022_15_gram23_right_eq : splitChild? row28022Orientation.signs box28022_15_gram22_left 0 0 1 11 (111016955390759) true = box28022_15_gram23_right := by decide +kernel

private def box28022_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram23_left.bind (run row28022Orientation.signs 5 0x54106591509195b1b091))).map Grid.toRows)
private def box28022_15_gram24_run0 : Option (Grid 12) := box28022_15_gram24_run0Rows.map Grid.ofRows
private theorem box28022_15_gram24_run0_eq : (box28022_15_gram23_left.bind (run row28022Orientation.signs 5 0x54106591509195b1b091)) = box28022_15_gram24_run0 := by decide +kernel

private theorem box28022_15_gram24_run : box28022_15_gram23_left.bind (run row28022Orientation.signs 5 0x54106591509195b1b091) = box28022_15_gram24_run0 :=
  box28022_15_gram24_run0_eq

private def box28022_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram24_run0 0 0 3 11 (-97309804089542) false).map Grid.toRows)
private def box28022_15_gram24_left : Option (Grid 12) := box28022_15_gram24_leftRows.map Grid.ofRows
private theorem box28022_15_gram24_left_eq : splitChild? row28022Orientation.signs box28022_15_gram24_run0 0 0 3 11 (-97309804089542) false = box28022_15_gram24_left := by decide +kernel

private def box28022_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram24_run0 0 0 3 11 (-97309804089542) true).map Grid.toRows)
private def box28022_15_gram24_right : Option (Grid 12) := box28022_15_gram24_rightRows.map Grid.ofRows
private theorem box28022_15_gram24_right_eq : splitChild? row28022Orientation.signs box28022_15_gram24_run0 0 0 3 11 (-97309804089542) true = box28022_15_gram24_right := by decide +kernel

private def box28022_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram24_left.bind (run row28022Orientation.signs 1 0xb083))).map Grid.toRows)
private def box28022_15_gram25_run0 : Option (Grid 12) := box28022_15_gram25_run0Rows.map Grid.ofRows
private theorem box28022_15_gram25_run0_eq : (box28022_15_gram24_left.bind (run row28022Orientation.signs 1 0xb083)) = box28022_15_gram25_run0 := by decide +kernel

private theorem box28022_15_gram25_run : box28022_15_gram24_left.bind (run row28022Orientation.signs 1 0xb083) = box28022_15_gram25_run0 :=
  box28022_15_gram25_run0_eq

private def box28022_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram25_run0 0 0 1 11 (98980951935009) false).map Grid.toRows)
private def box28022_15_gram25_left : Option (Grid 12) := box28022_15_gram25_leftRows.map Grid.ofRows
private theorem box28022_15_gram25_left_eq : splitChild? row28022Orientation.signs box28022_15_gram25_run0 0 0 1 11 (98980951935009) false = box28022_15_gram25_left := by decide +kernel

private def box28022_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram25_run0 0 0 1 11 (98980951935009) true).map Grid.toRows)
private def box28022_15_gram25_right : Option (Grid 12) := box28022_15_gram25_rightRows.map Grid.ofRows
private theorem box28022_15_gram25_right_eq : splitChild? row28022Orientation.signs box28022_15_gram25_run0 0 0 1 11 (98980951935009) true = box28022_15_gram25_right := by decide +kernel

private def box28022_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram25_left.bind (run row28022Orientation.signs 7 0xa6405410a05350b1b091b481b451))).map Grid.toRows)
private def box28022_15_gram26_run0 : Option (Grid 12) := box28022_15_gram26_run0Rows.map Grid.ofRows
private theorem box28022_15_gram26_run0_eq : (box28022_15_gram25_left.bind (run row28022Orientation.signs 7 0xa6405410a05350b1b091b481b451)) = box28022_15_gram26_run0 := by decide +kernel

private theorem box28022_15_gram26_run : box28022_15_gram25_left.bind (run row28022Orientation.signs 7 0xa6405410a05350b1b091b481b451) = box28022_15_gram26_run0 :=
  box28022_15_gram26_run0_eq

private def box28022_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram26_run0 0 0 3 11 (-108548709445532) false).map Grid.toRows)
private def box28022_15_gram26_left : Option (Grid 12) := box28022_15_gram26_leftRows.map Grid.ofRows
private theorem box28022_15_gram26_left_eq : splitChild? row28022Orientation.signs box28022_15_gram26_run0 0 0 3 11 (-108548709445532) false = box28022_15_gram26_left := by decide +kernel

private def box28022_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram26_run0 0 0 3 11 (-108548709445532) true).map Grid.toRows)
private def box28022_15_gram26_right : Option (Grid 12) := box28022_15_gram26_rightRows.map Grid.ofRows
private theorem box28022_15_gram26_right_eq : splitChild? row28022Orientation.signs box28022_15_gram26_run0 0 0 3 11 (-108548709445532) true = box28022_15_gram26_right := by decide +kernel

private def box28022_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram26_left.bind (run row28022Orientation.signs 32 0xa35252b1b26121906120b21092105210321021a9a287926182615261b29021906184b691869192612160a1b56184ba93a893a95395b1869160916184a9648193a653914365b1b69186916391823063946184849381938093948391839083869198b394b380b3b083))).map Grid.toRows)
private def box28022_15_gram27_run0 : Option (Grid 12) := box28022_15_gram27_run0Rows.map Grid.ofRows
private theorem box28022_15_gram27_run0_eq : (box28022_15_gram26_left.bind (run row28022Orientation.signs 32 0xa35252b1b26121906120b21092105210321021a9a287926182615261b29021906184b691869192612160a1b56184ba93a893a95395b1869160916184a9648193a653914365b1b69186916391823063946184849381938093948391839083869198b394b380b3b083)) = box28022_15_gram27_run0 := by decide +kernel

private def box28022_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram27_run0.bind (run row28022Orientation.signs 20 0xa35252b1b26121906120b21092105210321021a9a287926182615261b29021906184b69186919261))).map Grid.toRows)
private def box28022_15_gram27_run32 : Option (Grid 12) := box28022_15_gram27_run32Rows.map Grid.ofRows
private theorem box28022_15_gram27_run32_eq : (box28022_15_gram27_run0.bind (run row28022Orientation.signs 20 0xa35252b1b26121906120b21092105210321021a9a287926182615261b29021906184b69186919261)) = box28022_15_gram27_run32 := by decide +kernel

private theorem box28022_15_gram27_run : box28022_15_gram26_left.bind (run row28022Orientation.signs 52 0xa35252b1b26121906120b21092105210321021a9a287926182615261b29021906184b691869192612160a1b56184ba93a893a95395b1869160916184a9648193a653914365b1b69186916391823063946184849381938093948391839083869198b394b380b3b083) = box28022_15_gram27_run32 :=
  run_from_eq row28022Orientation.signs 32 20 0xa35252b1b26121906120b21092105210321021a9a287926182615261b29021906184b691869192612160a1b56184ba93a893a95395b1869160916184a9648193a653914365b1b69186916391823063946184849381938093948391839083869198b394b380b3b083 box28022_15_gram27_run0_eq (box28022_15_gram27_run32_eq)

def box28022_15_gram27 : Tree 12 := .close 52 0xa35252b1b26121906120b21092105210321021a9a287926182615261b29021906184b691869192612160a1b56184ba93a893a95395b1869160916184a9648193a653914365b1b69186916391823063946184849381938093948391839083869198b394b380b3b083
private theorem box28022_15_gram27_checked : box28022_15_gram27.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram27_run (by decide +kernel)

private def box28022_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram26_right.bind (run row28022Orientation.signs 5 0x9143b4818493948398b3))).map Grid.toRows)
private def box28022_15_gram28_run0 : Option (Grid 12) := box28022_15_gram28_run0Rows.map Grid.ofRows
private theorem box28022_15_gram28_run0_eq : (box28022_15_gram26_right.bind (run row28022Orientation.signs 5 0x9143b4818493948398b3)) = box28022_15_gram28_run0 := by decide +kernel

private theorem box28022_15_gram28_run : box28022_15_gram26_right.bind (run row28022Orientation.signs 5 0x9143b4818493948398b3) = box28022_15_gram28_run0 :=
  box28022_15_gram28_run0_eq

private def box28022_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram28_run0 0 0 1 11 (92962950207134) false).map Grid.toRows)
private def box28022_15_gram28_left : Option (Grid 12) := box28022_15_gram28_leftRows.map Grid.ofRows
private theorem box28022_15_gram28_left_eq : splitChild? row28022Orientation.signs box28022_15_gram28_run0 0 0 1 11 (92962950207134) false = box28022_15_gram28_left := by decide +kernel

private def box28022_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram28_run0 0 0 1 11 (92962950207134) true).map Grid.toRows)
private def box28022_15_gram28_right : Option (Grid 12) := box28022_15_gram28_rightRows.map Grid.ofRows
private theorem box28022_15_gram28_right_eq : splitChild? row28022Orientation.signs box28022_15_gram28_run0 0 0 1 11 (92962950207134) true = box28022_15_gram28_right := by decide +kernel

private def box28022_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram28_left.bind (run row28022Orientation.signs 7 0x618465b1b6918691b0916091b481))).map Grid.toRows)
private def box28022_15_gram29_run0 : Option (Grid 12) := box28022_15_gram29_run0Rows.map Grid.ofRows
private theorem box28022_15_gram29_run0_eq : (box28022_15_gram28_left.bind (run row28022Orientation.signs 7 0x618465b1b6918691b0916091b481)) = box28022_15_gram29_run0 := by decide +kernel

private theorem box28022_15_gram29_run : box28022_15_gram28_left.bind (run row28022Orientation.signs 7 0x618465b1b6918691b0916091b481) = box28022_15_gram29_run0 :=
  box28022_15_gram29_run0_eq

private def box28022_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram29_run0 0 0 3 11 (-102929256767537) false).map Grid.toRows)
private def box28022_15_gram29_left : Option (Grid 12) := box28022_15_gram29_leftRows.map Grid.ofRows
private theorem box28022_15_gram29_left_eq : splitChild? row28022Orientation.signs box28022_15_gram29_run0 0 0 3 11 (-102929256767537) false = box28022_15_gram29_left := by decide +kernel

private def box28022_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram29_run0 0 0 3 11 (-102929256767537) true).map Grid.toRows)
private def box28022_15_gram29_right : Option (Grid 12) := box28022_15_gram29_rightRows.map Grid.ofRows
private theorem box28022_15_gram29_right_eq : splitChild? row28022Orientation.signs box28022_15_gram29_run0 0 0 3 11 (-102929256767537) true = box28022_15_gram29_right := by decide +kernel

private def box28022_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram29_left.bind (run row28022Orientation.signs 32 0x50a4a062a291609192612190a287a195a964a864a65395b165b1926182615341504165a46184849381939083a653914354b18691216063b460b498b394b3b493b083))).map Grid.toRows)
private def box28022_15_gram30_run0 : Option (Grid 12) := box28022_15_gram30_run0Rows.map Grid.ofRows
private theorem box28022_15_gram30_run0_eq : (box28022_15_gram29_left.bind (run row28022Orientation.signs 32 0x50a4a062a291609192612190a287a195a964a864a65395b165b1926182615341504165a46184849381939083a653914354b18691216063b460b498b394b3b493b083)) = box28022_15_gram30_run0 := by decide +kernel

private def box28022_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram30_run0.bind (run row28022Orientation.signs 1 0x50a4))).map Grid.toRows)
private def box28022_15_gram30_run32 : Option (Grid 12) := box28022_15_gram30_run32Rows.map Grid.ofRows
private theorem box28022_15_gram30_run32_eq : (box28022_15_gram30_run0.bind (run row28022Orientation.signs 1 0x50a4)) = box28022_15_gram30_run32 := by decide +kernel

private theorem box28022_15_gram30_run : box28022_15_gram29_left.bind (run row28022Orientation.signs 33 0x50a4a062a291609192612190a287a195a964a864a65395b165b1926182615341504165a46184849381939083a653914354b18691216063b460b498b394b3b493b083) = box28022_15_gram30_run32 :=
  run_from_eq row28022Orientation.signs 32 1 0x50a4a062a291609192612190a287a195a964a864a65395b165b1926182615341504165a46184849381939083a653914354b18691216063b460b498b394b3b493b083 box28022_15_gram30_run0_eq (box28022_15_gram30_run32_eq)

def box28022_15_gram30 : Tree 12 := .close 33 0x50a4a062a291609192612190a287a195a964a864a65395b165b1926182615341504165a46184849381939083a653914354b18691216063b460b498b394b3b493b083
private theorem box28022_15_gram30_checked : box28022_15_gram30.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram30_run (by decide +kernel)

private def box28022_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram29_right.bind (run row28022Orientation.signs 3 0xb041b431b031))).map Grid.toRows)
private def box28022_15_gram31_run0 : Option (Grid 12) := box28022_15_gram31_run0Rows.map Grid.ofRows
private theorem box28022_15_gram31_run0_eq : (box28022_15_gram29_right.bind (run row28022Orientation.signs 3 0xb041b431b031)) = box28022_15_gram31_run0 := by decide +kernel

private theorem box28022_15_gram31_run : box28022_15_gram29_right.bind (run row28022Orientation.signs 3 0xb041b431b031) = box28022_15_gram31_run0 :=
  box28022_15_gram31_run0_eq

def box28022_15_gram31 : Tree 12 := .close 3 0xb041b431b031
private theorem box28022_15_gram31_checked : box28022_15_gram31.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram31_run (by decide +kernel)

def box28022_15_gram29 : Tree 12 := .split 7 0x618465b1b6918691b0916091b481 3 11 (-102929256767537) box28022_15_gram30 box28022_15_gram31
private theorem box28022_15_gram29_checked : box28022_15_gram29.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram29_run box28022_15_gram29_left_eq box28022_15_gram29_right_eq box28022_15_gram30_checked box28022_15_gram31_checked

private def box28022_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram28_right.bind (run row28022Orientation.signs 8 0x618465b1b691869160916184869191b5))).map Grid.toRows)
private def box28022_15_gram32_run0 : Option (Grid 12) := box28022_15_gram32_run0Rows.map Grid.ofRows
private theorem box28022_15_gram32_run0_eq : (box28022_15_gram28_right.bind (run row28022Orientation.signs 8 0x618465b1b691869160916184869191b5)) = box28022_15_gram32_run0 := by decide +kernel

private theorem box28022_15_gram32_run : box28022_15_gram28_right.bind (run row28022Orientation.signs 8 0x618465b1b691869160916184869191b5) = box28022_15_gram32_run0 :=
  box28022_15_gram32_run0_eq

private def box28022_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram32_run0 0 0 3 11 (-102929256767537) false).map Grid.toRows)
private def box28022_15_gram32_left : Option (Grid 12) := box28022_15_gram32_leftRows.map Grid.ofRows
private theorem box28022_15_gram32_left_eq : splitChild? row28022Orientation.signs box28022_15_gram32_run0 0 0 3 11 (-102929256767537) false = box28022_15_gram32_left := by decide +kernel

private def box28022_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram32_run0 0 0 3 11 (-102929256767537) true).map Grid.toRows)
private def box28022_15_gram32_right : Option (Grid 12) := box28022_15_gram32_rightRows.map Grid.ofRows
private theorem box28022_15_gram32_right_eq : splitChild? row28022Orientation.signs box28022_15_gram32_run0 0 0 3 11 (-102929256767537) true = box28022_15_gram32_right := by decide +kernel

private def box28022_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram32_left.bind (run row28022Orientation.signs 32 0xa062a291609192612190a287a1956184a864a953a653a053914395b165b1b69186919261826153415041216063b965a461846084a96484938193809394839083a653914354b1869163b498b394b3b493b483))).map Grid.toRows)
private def box28022_15_gram33_run0 : Option (Grid 12) := box28022_15_gram33_run0Rows.map Grid.ofRows
private theorem box28022_15_gram33_run0_eq : (box28022_15_gram32_left.bind (run row28022Orientation.signs 32 0xa062a291609192612190a287a1956184a864a953a653a053914395b165b1b69186919261826153415041216063b965a461846084a96484938193809394839083a653914354b1869163b498b394b3b493b483)) = box28022_15_gram33_run0 := by decide +kernel

private def box28022_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram33_run0.bind (run row28022Orientation.signs 9 0xa062a291609192612190a287a1956184a864))).map Grid.toRows)
private def box28022_15_gram33_run32 : Option (Grid 12) := box28022_15_gram33_run32Rows.map Grid.ofRows
private theorem box28022_15_gram33_run32_eq : (box28022_15_gram33_run0.bind (run row28022Orientation.signs 9 0xa062a291609192612190a287a1956184a864)) = box28022_15_gram33_run32 := by decide +kernel

private theorem box28022_15_gram33_run : box28022_15_gram32_left.bind (run row28022Orientation.signs 41 0xa062a291609192612190a287a1956184a864a953a653a053914395b165b1b69186919261826153415041216063b965a461846084a96484938193809394839083a653914354b1869163b498b394b3b493b483) = box28022_15_gram33_run32 :=
  run_from_eq row28022Orientation.signs 32 9 0xa062a291609192612190a287a1956184a864a953a653a053914395b165b1b69186919261826153415041216063b965a461846084a96484938193809394839083a653914354b1869163b498b394b3b493b483 box28022_15_gram33_run0_eq (box28022_15_gram33_run32_eq)

def box28022_15_gram33 : Tree 12 := .close 41 0xa062a291609192612190a287a1956184a864a953a653a053914395b165b1b69186919261826153415041216063b965a461846084a96484938193809394839083a653914354b1869163b498b394b3b493b483
private theorem box28022_15_gram33_checked : box28022_15_gram33.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram33_run (by decide +kernel)

private def box28022_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram32_right.bind (run row28022Orientation.signs 32 0xa054a06260b1a2919261a651b051504154a0a1902190a950a287a062a291926182612160a287a1956184a864a953a65395b165b1b69186916091826153415041216065a461846084a96484939083a653914354b1869163b963b498b394b380b3b493))).map Grid.toRows)
private def box28022_15_gram34_run0 : Option (Grid 12) := box28022_15_gram34_run0Rows.map Grid.ofRows
private theorem box28022_15_gram34_run0_eq : (box28022_15_gram32_right.bind (run row28022Orientation.signs 32 0xa054a06260b1a2919261a651b051504154a0a1902190a950a287a062a291926182612160a287a1956184a864a953a65395b165b1b69186916091826153415041216065a461846084a96484939083a653914354b1869163b963b498b394b380b3b493)) = box28022_15_gram34_run0 := by decide +kernel

private def box28022_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram34_run0.bind (run row28022Orientation.signs 17 0xa054a06260b1a2919261a651b051504154a0a1902190a950a287a062a29192618261))).map Grid.toRows)
private def box28022_15_gram34_run32 : Option (Grid 12) := box28022_15_gram34_run32Rows.map Grid.ofRows
private theorem box28022_15_gram34_run32_eq : (box28022_15_gram34_run0.bind (run row28022Orientation.signs 17 0xa054a06260b1a2919261a651b051504154a0a1902190a950a287a062a29192618261)) = box28022_15_gram34_run32 := by decide +kernel

private theorem box28022_15_gram34_run : box28022_15_gram32_right.bind (run row28022Orientation.signs 49 0xa054a06260b1a2919261a651b051504154a0a1902190a950a287a062a291926182612160a287a1956184a864a953a65395b165b1b69186916091826153415041216065a461846084a96484939083a653914354b1869163b963b498b394b380b3b493) = box28022_15_gram34_run32 :=
  run_from_eq row28022Orientation.signs 32 17 0xa054a06260b1a2919261a651b051504154a0a1902190a950a287a062a291926182612160a287a1956184a864a953a65395b165b1b69186916091826153415041216065a461846084a96484939083a653914354b1869163b963b498b394b380b3b493 box28022_15_gram34_run0_eq (box28022_15_gram34_run32_eq)

def box28022_15_gram34 : Tree 12 := .close 49 0xa054a06260b1a2919261a651b051504154a0a1902190a950a287a062a291926182612160a287a1956184a864a953a65395b165b1b69186916091826153415041216065a461846084a96484939083a653914354b1869163b963b498b394b380b3b493
private theorem box28022_15_gram34_checked : box28022_15_gram34.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram34_run (by decide +kernel)

def box28022_15_gram32 : Tree 12 := .split 8 0x618465b1b691869160916184869191b5 3 11 (-102929256767537) box28022_15_gram33 box28022_15_gram34
private theorem box28022_15_gram32_checked : box28022_15_gram32.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram32_run box28022_15_gram32_left_eq box28022_15_gram32_right_eq box28022_15_gram33_checked box28022_15_gram34_checked

def box28022_15_gram28 : Tree 12 := .split 5 0x9143b4818493948398b3 1 11 (92962950207134) box28022_15_gram29 box28022_15_gram32
private theorem box28022_15_gram28_checked : box28022_15_gram28.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram28_run box28022_15_gram28_left_eq box28022_15_gram28_right_eq box28022_15_gram29_checked box28022_15_gram32_checked

def box28022_15_gram26 : Tree 12 := .split 7 0xa6405410a05350b1b091b481b451 3 11 (-108548709445532) box28022_15_gram27 box28022_15_gram28
private theorem box28022_15_gram26_checked : box28022_15_gram26.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram26_run box28022_15_gram26_left_eq box28022_15_gram26_right_eq box28022_15_gram27_checked box28022_15_gram28_checked

private def box28022_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram25_right.bind (run row28022Orientation.signs 15 0x65a465b154b1b6916391b4519431a640541091b5a05350b1b051b431b031))).map Grid.toRows)
private def box28022_15_gram35_run0 : Option (Grid 12) := box28022_15_gram35_run0Rows.map Grid.ofRows
private theorem box28022_15_gram35_run0_eq : (box28022_15_gram25_right.bind (run row28022Orientation.signs 15 0x65a465b154b1b6916391b4519431a640541091b5a05350b1b051b431b031)) = box28022_15_gram35_run0 := by decide +kernel

private theorem box28022_15_gram35_run : box28022_15_gram25_right.bind (run row28022Orientation.signs 15 0x65a465b154b1b6916391b4519431a640541091b5a05350b1b051b431b031) = box28022_15_gram35_run0 :=
  box28022_15_gram35_run0_eq

private def box28022_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram35_run0 0 0 3 11 (-108548709445532) false).map Grid.toRows)
private def box28022_15_gram35_left : Option (Grid 12) := box28022_15_gram35_leftRows.map Grid.ofRows
private theorem box28022_15_gram35_left_eq : splitChild? row28022Orientation.signs box28022_15_gram35_run0 0 0 3 11 (-108548709445532) false = box28022_15_gram35_left := by decide +kernel

private def box28022_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram35_run0 0 0 3 11 (-108548709445532) true).map Grid.toRows)
private def box28022_15_gram35_right : Option (Grid 12) := box28022_15_gram35_rightRows.map Grid.ofRows
private theorem box28022_15_gram35_right_eq : splitChild? row28022Orientation.signs box28022_15_gram35_run0 0 0 3 11 (-108548709445532) true = box28022_15_gram35_right := by decide +kernel

private def box28022_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram35_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_15_gram36_run0 : Option (Grid 12) := box28022_15_gram36_run0Rows.map Grid.ofRows
private theorem box28022_15_gram36_run0_eq : (box28022_15_gram35_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_15_gram36_run0 := by decide +kernel

private theorem box28022_15_gram36_run : box28022_15_gram35_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_15_gram36_run0 :=
  box28022_15_gram36_run0_eq

def box28022_15_gram36 : Tree 12 := .close 1 0xb031
private theorem box28022_15_gram36_checked : box28022_15_gram36.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram36_run (by decide +kernel)

private def box28022_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram35_right.bind (run row28022Orientation.signs 32 0x50a4a06254b1a2916091509192612160a287a1956184a964a864b4938493a953a65395b165b1b6918691609182619431216063b96184a964914386916091b651534165a461848493819394839083a65354b1869163b498b3b493))).map Grid.toRows)
private def box28022_15_gram37_run0 : Option (Grid 12) := box28022_15_gram37_run0Rows.map Grid.ofRows
private theorem box28022_15_gram37_run0_eq : (box28022_15_gram35_right.bind (run row28022Orientation.signs 32 0x50a4a06254b1a2916091509192612160a287a1956184a964a864b4938493a953a65395b165b1b6918691609182619431216063b96184a964914386916091b651534165a461848493819394839083a65354b1869163b498b3b493)) = box28022_15_gram37_run0 := by decide +kernel

private def box28022_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram37_run0.bind (run row28022Orientation.signs 13 0x50a4a06254b1a2916091509192612160a287a1956184a964a864))).map Grid.toRows)
private def box28022_15_gram37_run32 : Option (Grid 12) := box28022_15_gram37_run32Rows.map Grid.ofRows
private theorem box28022_15_gram37_run32_eq : (box28022_15_gram37_run0.bind (run row28022Orientation.signs 13 0x50a4a06254b1a2916091509192612160a287a1956184a964a864)) = box28022_15_gram37_run32 := by decide +kernel

private theorem box28022_15_gram37_run : box28022_15_gram35_right.bind (run row28022Orientation.signs 45 0x50a4a06254b1a2916091509192612160a287a1956184a964a864b4938493a953a65395b165b1b6918691609182619431216063b96184a964914386916091b651534165a461848493819394839083a65354b1869163b498b3b493) = box28022_15_gram37_run32 :=
  run_from_eq row28022Orientation.signs 32 13 0x50a4a06254b1a2916091509192612160a287a1956184a964a864b4938493a953a65395b165b1b6918691609182619431216063b96184a964914386916091b651534165a461848493819394839083a65354b1869163b498b3b493 box28022_15_gram37_run0_eq (box28022_15_gram37_run32_eq)

def box28022_15_gram37 : Tree 12 := .close 45 0x50a4a06254b1a2916091509192612160a287a1956184a964a864b4938493a953a65395b165b1b6918691609182619431216063b96184a964914386916091b651534165a461848493819394839083a65354b1869163b498b3b493
private theorem box28022_15_gram37_checked : box28022_15_gram37.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram37_run (by decide +kernel)

def box28022_15_gram35 : Tree 12 := .split 15 0x65a465b154b1b6916391b4519431a640541091b5a05350b1b051b431b031 3 11 (-108548709445532) box28022_15_gram36 box28022_15_gram37
private theorem box28022_15_gram35_checked : box28022_15_gram35.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram35_run box28022_15_gram35_left_eq box28022_15_gram35_right_eq box28022_15_gram36_checked box28022_15_gram37_checked

def box28022_15_gram25 : Tree 12 := .split 1 0xb083 1 11 (98980951935009) box28022_15_gram26 box28022_15_gram35
private theorem box28022_15_gram25_checked : box28022_15_gram25.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram25_run box28022_15_gram25_left_eq box28022_15_gram25_right_eq box28022_15_gram26_checked box28022_15_gram35_checked

private def box28022_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram24_right.bind (run row28022Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box28022_15_gram38_run0 : Option (Grid 12) := box28022_15_gram38_run0Rows.map Grid.ofRows
private theorem box28022_15_gram38_run0_eq : (box28022_15_gram24_right.bind (run row28022Orientation.signs 1 0x98b3)) = box28022_15_gram38_run0 := by decide +kernel

private theorem box28022_15_gram38_run : box28022_15_gram24_right.bind (run row28022Orientation.signs 1 0x98b3) = box28022_15_gram38_run0 :=
  box28022_15_gram38_run0_eq

private def box28022_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram38_run0 0 0 1 11 (98980951935009) false).map Grid.toRows)
private def box28022_15_gram38_left : Option (Grid 12) := box28022_15_gram38_leftRows.map Grid.ofRows
private theorem box28022_15_gram38_left_eq : splitChild? row28022Orientation.signs box28022_15_gram38_run0 0 0 1 11 (98980951935009) false = box28022_15_gram38_left := by decide +kernel

private def box28022_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram38_run0 0 0 1 11 (98980951935009) true).map Grid.toRows)
private def box28022_15_gram38_right : Option (Grid 12) := box28022_15_gram38_rightRows.map Grid.ofRows
private theorem box28022_15_gram38_right_eq : splitChild? row28022Orientation.signs box28022_15_gram38_run0 0 0 1 11 (98980951935009) true = box28022_15_gram38_right := by decide +kernel

private def box28022_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram38_left.bind (run row28022Orientation.signs 3 0xb043b481b451))).map Grid.toRows)
private def box28022_15_gram39_run0 : Option (Grid 12) := box28022_15_gram39_run0Rows.map Grid.ofRows
private theorem box28022_15_gram39_run0_eq : (box28022_15_gram38_left.bind (run row28022Orientation.signs 3 0xb043b481b451)) = box28022_15_gram39_run0 := by decide +kernel

private theorem box28022_15_gram39_run : box28022_15_gram38_left.bind (run row28022Orientation.signs 3 0xb043b481b451) = box28022_15_gram39_run0 :=
  box28022_15_gram39_run0_eq

private def box28022_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram39_run0 0 0 3 11 (-86070898733552) false).map Grid.toRows)
private def box28022_15_gram39_left : Option (Grid 12) := box28022_15_gram39_leftRows.map Grid.ofRows
private theorem box28022_15_gram39_left_eq : splitChild? row28022Orientation.signs box28022_15_gram39_run0 0 0 3 11 (-86070898733552) false = box28022_15_gram39_left := by decide +kernel

private def box28022_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram39_run0 0 0 3 11 (-86070898733552) true).map Grid.toRows)
private def box28022_15_gram39_right : Option (Grid 12) := box28022_15_gram39_rightRows.map Grid.ofRows
private theorem box28022_15_gram39_right_eq : splitChild? row28022Orientation.signs box28022_15_gram39_run0 0 0 3 11 (-86070898733552) true = box28022_15_gram39_right := by decide +kernel

private def box28022_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram39_left.bind (run row28022Orientation.signs 1 0xb091))).map Grid.toRows)
private def box28022_15_gram40_run0 : Option (Grid 12) := box28022_15_gram40_run0Rows.map Grid.ofRows
private theorem box28022_15_gram40_run0_eq : (box28022_15_gram39_left.bind (run row28022Orientation.signs 1 0xb091)) = box28022_15_gram40_run0 := by decide +kernel

private theorem box28022_15_gram40_run : box28022_15_gram39_left.bind (run row28022Orientation.signs 1 0xb091) = box28022_15_gram40_run0 :=
  box28022_15_gram40_run0_eq

private def box28022_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram40_run0 0 0 1 11 (92962950207134) false).map Grid.toRows)
private def box28022_15_gram40_left : Option (Grid 12) := box28022_15_gram40_leftRows.map Grid.ofRows
private theorem box28022_15_gram40_left_eq : splitChild? row28022Orientation.signs box28022_15_gram40_run0 0 0 1 11 (92962950207134) false = box28022_15_gram40_left := by decide +kernel

private def box28022_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram40_run0 0 0 1 11 (92962950207134) true).map Grid.toRows)
private def box28022_15_gram40_right : Option (Grid 12) := box28022_15_gram40_rightRows.map Grid.ofRows
private theorem box28022_15_gram40_right_eq : splitChild? row28022Orientation.signs box28022_15_gram40_run0 0 0 1 11 (92962950207134) true = box28022_15_gram40_right := by decide +kernel

private def box28022_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram40_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_15_gram41_run0 : Option (Grid 12) := box28022_15_gram41_run0Rows.map Grid.ofRows
private theorem box28022_15_gram41_run0_eq : (box28022_15_gram40_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_15_gram41_run0 := by decide +kernel

private theorem box28022_15_gram41_run : box28022_15_gram40_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_15_gram41_run0 :=
  box28022_15_gram41_run0_eq

def box28022_15_gram41 : Tree 12 := .close 1 0xb031
private theorem box28022_15_gram41_checked : box28022_15_gram41.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram41_run (by decide +kernel)

private def box28022_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram40_right.bind (run row28022Orientation.signs 6 0x30b1b031b05350b1b09191b5))).map Grid.toRows)
private def box28022_15_gram42_run0 : Option (Grid 12) := box28022_15_gram42_run0Rows.map Grid.ofRows
private theorem box28022_15_gram42_run0_eq : (box28022_15_gram40_right.bind (run row28022Orientation.signs 6 0x30b1b031b05350b1b09191b5)) = box28022_15_gram42_run0 := by decide +kernel

private theorem box28022_15_gram42_run : box28022_15_gram40_right.bind (run row28022Orientation.signs 6 0x30b1b031b05350b1b09191b5) = box28022_15_gram42_run0 :=
  box28022_15_gram42_run0_eq

def box28022_15_gram42 : Tree 12 := .close 6 0x30b1b031b05350b1b09191b5
private theorem box28022_15_gram42_checked : box28022_15_gram42.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram42_run (by decide +kernel)

def box28022_15_gram40 : Tree 12 := .split 1 0xb091 1 11 (92962950207134) box28022_15_gram41 box28022_15_gram42
private theorem box28022_15_gram40_checked : box28022_15_gram40.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram40_run box28022_15_gram40_left_eq box28022_15_gram40_right_eq box28022_15_gram41_checked box28022_15_gram42_checked

private def box28022_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram39_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_15_gram43_run0 : Option (Grid 12) := box28022_15_gram43_run0Rows.map Grid.ofRows
private theorem box28022_15_gram43_run0_eq : (box28022_15_gram39_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_15_gram43_run0 := by decide +kernel

private theorem box28022_15_gram43_run : box28022_15_gram39_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_15_gram43_run0 :=
  box28022_15_gram43_run0_eq

def box28022_15_gram43 : Tree 12 := .close 1 0xb031
private theorem box28022_15_gram43_checked : box28022_15_gram43.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram43_run (by decide +kernel)

def box28022_15_gram39 : Tree 12 := .split 3 0xb043b481b451 3 11 (-86070898733552) box28022_15_gram40 box28022_15_gram43
private theorem box28022_15_gram39_checked : box28022_15_gram39.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram39_run box28022_15_gram39_left_eq box28022_15_gram39_right_eq box28022_15_gram40_checked box28022_15_gram43_checked

private def box28022_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram38_right.bind (run row28022Orientation.signs 32 0xb691ba51a1956184a95386916184a964a653b0538691534163b465a46184a65365b154b163915091b451541063b4b493849395b1b6918691b09160915091b4519431a640541091b5a05395b150b1b051))).map Grid.toRows)
private def box28022_15_gram44_run0 : Option (Grid 12) := box28022_15_gram44_run0Rows.map Grid.ofRows
private theorem box28022_15_gram44_run0_eq : (box28022_15_gram38_right.bind (run row28022Orientation.signs 32 0xb691ba51a1956184a95386916184a964a653b0538691534163b465a46184a65365b154b163915091b451541063b4b493849395b1b6918691b09160915091b4519431a640541091b5a05395b150b1b051)) = box28022_15_gram44_run0 := by decide +kernel

private def box28022_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram44_run0.bind (run row28022Orientation.signs 8 0xb691ba51a1956184a95386916184a964))).map Grid.toRows)
private def box28022_15_gram44_run32 : Option (Grid 12) := box28022_15_gram44_run32Rows.map Grid.ofRows
private theorem box28022_15_gram44_run32_eq : (box28022_15_gram44_run0.bind (run row28022Orientation.signs 8 0xb691ba51a1956184a95386916184a964)) = box28022_15_gram44_run32 := by decide +kernel

private theorem box28022_15_gram44_run : box28022_15_gram38_right.bind (run row28022Orientation.signs 40 0xb691ba51a1956184a95386916184a964a653b0538691534163b465a46184a65365b154b163915091b451541063b4b493849395b1b6918691b09160915091b4519431a640541091b5a05395b150b1b051) = box28022_15_gram44_run32 :=
  run_from_eq row28022Orientation.signs 32 8 0xb691ba51a1956184a95386916184a964a653b0538691534163b465a46184a65365b154b163915091b451541063b4b493849395b1b6918691b09160915091b4519431a640541091b5a05395b150b1b051 box28022_15_gram44_run0_eq (box28022_15_gram44_run32_eq)

private def box28022_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram44_run32 0 0 3 11 (-86070898733552) false).map Grid.toRows)
private def box28022_15_gram44_left : Option (Grid 12) := box28022_15_gram44_leftRows.map Grid.ofRows
private theorem box28022_15_gram44_left_eq : splitChild? row28022Orientation.signs box28022_15_gram44_run32 0 0 3 11 (-86070898733552) false = box28022_15_gram44_left := by decide +kernel

private def box28022_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram44_run32 0 0 3 11 (-86070898733552) true).map Grid.toRows)
private def box28022_15_gram44_right : Option (Grid 12) := box28022_15_gram44_rightRows.map Grid.ofRows
private theorem box28022_15_gram44_right_eq : splitChild? row28022Orientation.signs box28022_15_gram44_run32 0 0 3 11 (-86070898733552) true = box28022_15_gram44_right := by decide +kernel

private def box28022_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram44_left.bind (run row28022Orientation.signs 22 0xb0538691a1956184b493849395b186916091509153419431618484939083914354b18691a96498b394b3b493))).map Grid.toRows)
private def box28022_15_gram45_run0 : Option (Grid 12) := box28022_15_gram45_run0Rows.map Grid.ofRows
private theorem box28022_15_gram45_run0_eq : (box28022_15_gram44_left.bind (run row28022Orientation.signs 22 0xb0538691a1956184b493849395b186916091509153419431618484939083914354b18691a96498b394b3b493)) = box28022_15_gram45_run0 := by decide +kernel

private theorem box28022_15_gram45_run : box28022_15_gram44_left.bind (run row28022Orientation.signs 22 0xb0538691a1956184b493849395b186916091509153419431618484939083914354b18691a96498b394b3b493) = box28022_15_gram45_run0 :=
  box28022_15_gram45_run0_eq

private def box28022_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram45_run0 0 0 1 11 (104998953662884) false).map Grid.toRows)
private def box28022_15_gram45_left : Option (Grid 12) := box28022_15_gram45_leftRows.map Grid.ofRows
private theorem box28022_15_gram45_left_eq : splitChild? row28022Orientation.signs box28022_15_gram45_run0 0 0 1 11 (104998953662884) false = box28022_15_gram45_left := by decide +kernel

private def box28022_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram45_run0 0 0 1 11 (104998953662884) true).map Grid.toRows)
private def box28022_15_gram45_right : Option (Grid 12) := box28022_15_gram45_rightRows.map Grid.ofRows
private theorem box28022_15_gram45_right_eq : splitChild? row28022Orientation.signs box28022_15_gram45_run0 0 0 1 11 (104998953662884) true = box28022_15_gram45_right := by decide +kernel

private def box28022_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram45_left.bind (run row28022Orientation.signs 32 0x6021214021306120421032104286218660b461848493b053b691869150918261943142b082a7a8649143a291926153412160a1b5a165a6b460b465a4a964a9b394b3ba5395b165b154b1b691b091ba51b451))).map Grid.toRows)
private def box28022_15_gram46_run0 : Option (Grid 12) := box28022_15_gram46_run0Rows.map Grid.ofRows
private theorem box28022_15_gram46_run0_eq : (box28022_15_gram45_left.bind (run row28022Orientation.signs 32 0x6021214021306120421032104286218660b461848493b053b691869150918261943142b082a7a8649143a291926153412160a1b5a165a6b460b465a4a964a9b394b3ba5395b165b154b1b691b091ba51b451)) = box28022_15_gram46_run0 := by decide +kernel

private def box28022_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram46_run0.bind (run row28022Orientation.signs 9 0x6021214021306120421032104286218660b4))).map Grid.toRows)
private def box28022_15_gram46_run32 : Option (Grid 12) := box28022_15_gram46_run32Rows.map Grid.ofRows
private theorem box28022_15_gram46_run32_eq : (box28022_15_gram46_run0.bind (run row28022Orientation.signs 9 0x6021214021306120421032104286218660b4)) = box28022_15_gram46_run32 := by decide +kernel

private theorem box28022_15_gram46_run : box28022_15_gram45_left.bind (run row28022Orientation.signs 41 0x6021214021306120421032104286218660b461848493b053b691869150918261943142b082a7a8649143a291926153412160a1b5a165a6b460b465a4a964a9b394b3ba5395b165b154b1b691b091ba51b451) = box28022_15_gram46_run32 :=
  run_from_eq row28022Orientation.signs 32 9 0x6021214021306120421032104286218660b461848493b053b691869150918261943142b082a7a8649143a291926153412160a1b5a165a6b460b465a4a964a9b394b3ba5395b165b154b1b691b091ba51b451 box28022_15_gram46_run0_eq (box28022_15_gram46_run32_eq)

def box28022_15_gram46 : Tree 12 := .close 41 0x6021214021306120421032104286218660b461848493b053b691869150918261943142b082a7a8649143a291926153412160a1b5a165a6b460b465a4a964a9b394b3ba5395b165b154b1b691b091ba51b451
private theorem box28022_15_gram46_checked : box28022_15_gram46.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box28022_15_gram46_run (by decide +kernel)

private def box28022_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram45_right.bind (run row28022Orientation.signs 32 0x8671762171902160762071ba70ba97b871b8b7a8a1b5a195a0b460b4b7846184ba64a964a864a893b49384938193ba53a953a653904395b165b1b6918691b0916091943174b891b594b3ba51b451b051))).map Grid.toRows)
private def box28022_15_gram47_run0 : Option (Grid 12) := box28022_15_gram47_run0Rows.map Grid.ofRows
private theorem box28022_15_gram47_run0_eq : (box28022_15_gram45_right.bind (run row28022Orientation.signs 32 0x8671762171902160762071ba70ba97b871b8b7a8a1b5a195a0b460b4b7846184ba64a964a864a893b49384938193ba53a953a653904395b165b1b6918691b0916091943174b891b594b3ba51b451b051)) = box28022_15_gram47_run0 := by decide +kernel

private def box28022_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram47_run0.bind (run row28022Orientation.signs 8 0x8671762171902160762071ba70ba97b8))).map Grid.toRows)
private def box28022_15_gram47_run32 : Option (Grid 12) := box28022_15_gram47_run32Rows.map Grid.ofRows
private theorem box28022_15_gram47_run32_eq : (box28022_15_gram47_run0.bind (run row28022Orientation.signs 8 0x8671762171902160762071ba70ba97b8)) = box28022_15_gram47_run32 := by decide +kernel

private theorem box28022_15_gram47_run : box28022_15_gram45_right.bind (run row28022Orientation.signs 40 0x8671762171902160762071ba70ba97b871b8b7a8a1b5a195a0b460b4b7846184ba64a964a864a893b49384938193ba53a953a653904395b165b1b6918691b0916091943174b891b594b3ba51b451b051) = box28022_15_gram47_run32 :=
  run_from_eq row28022Orientation.signs 32 8 0x8671762171902160762071ba70ba97b871b8b7a8a1b5a195a0b460b4b7846184ba64a964a864a893b49384938193ba53a953a653904395b165b1b6918691b0916091943174b891b594b3ba51b451b051 box28022_15_gram47_run0_eq (box28022_15_gram47_run32_eq)

def box28022_15_gram47 : Tree 12 := .close 40 0x8671762171902160762071ba70ba97b871b8b7a8a1b5a195a0b460b4b7846184ba64a964a864a893b49384938193ba53a953a653904395b165b1b6918691b0916091943174b891b594b3ba51b451b051
private theorem box28022_15_gram47_checked : box28022_15_gram47.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram47_run (by decide +kernel)

def box28022_15_gram45 : Tree 12 := .split 22 0xb0538691a1956184b493849395b186916091509153419431618484939083914354b18691a96498b394b3b493 1 11 (104998953662884) box28022_15_gram46 box28022_15_gram47
private theorem box28022_15_gram45_checked : box28022_15_gram45.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram45_run box28022_15_gram45_left_eq box28022_15_gram45_right_eq box28022_15_gram46_checked box28022_15_gram47_checked

private def box28022_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram44_right.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b0915091926153412160b43070ba63b971b8b7a8a1b5a6b4a1b4a0b460b46184a964a864a364a9b3a8b380b384939083ba53b053a06295b154b1b6918691a291b091609150919261534194312160b430a6b4a1b460b46184a364a9b380b3ba53b0539143904354b18691b43063b953b9a6b463b498b394b3ba53b053b430))).map Grid.toRows)
private def box28022_15_gram48_run0 : Option (Grid 12) := box28022_15_gram48_run0Rows.map Grid.ofRows
private theorem box28022_15_gram48_run0_eq : (box28022_15_gram44_right.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b0915091926153412160b43070ba63b971b8b7a8a1b5a6b4a1b4a0b460b46184a964a864a364a9b3a8b380b384939083ba53b053a06295b154b1b6918691a291b091609150919261534194312160b430a6b4a1b460b46184a364a9b380b3ba53b0539143904354b18691b43063b953b9a6b463b498b394b3ba53b053b430)) = box28022_15_gram48_run0 := by decide +kernel

private def box28022_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram48_run0.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b0915091926153412160b43070ba63b971b8b7a8a1b5a6b4a1b4a0b460b46184a964a864a364a9b3a8b380b384939083ba53b053a06295b154b1b6918691))).map Grid.toRows)
private def box28022_15_gram48_run32 : Option (Grid 12) := box28022_15_gram48_run32Rows.map Grid.ofRows
private theorem box28022_15_gram48_run32_eq : (box28022_15_gram48_run0.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b0915091926153412160b43070ba63b971b8b7a8a1b5a6b4a1b4a0b460b46184a964a864a364a9b3a8b380b384939083ba53b053a06295b154b1b6918691)) = box28022_15_gram48_run32 := by decide +kernel

private def box28022_15_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram48_run32.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691))).map Grid.toRows)
private def box28022_15_gram48_run64 : Option (Grid 12) := box28022_15_gram48_run64Rows.map Grid.ofRows
private theorem box28022_15_gram48_run64_eq : (box28022_15_gram48_run32.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691)) = box28022_15_gram48_run64 := by decide +kernel

private def box28022_15_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram48_run64.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691))).map Grid.toRows)
private def box28022_15_gram48_run96 : Option (Grid 12) := box28022_15_gram48_run96Rows.map Grid.ofRows
private theorem box28022_15_gram48_run96_eq : (box28022_15_gram48_run64.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691)) = box28022_15_gram48_run96 := by decide +kernel

private def box28022_15_gram48_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram48_run96.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691))).map Grid.toRows)
private def box28022_15_gram48_run128 : Option (Grid 12) := box28022_15_gram48_run128Rows.map Grid.ofRows
private theorem box28022_15_gram48_run128_eq : (box28022_15_gram48_run96.bind (run row28022Orientation.signs 32 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691)) = box28022_15_gram48_run128 := by decide +kernel

private def box28022_15_gram48_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram48_run128.bind (run row28022Orientation.signs 2 0xb06260b1))).map Grid.toRows)
private def box28022_15_gram48_run160 : Option (Grid 12) := box28022_15_gram48_run160Rows.map Grid.ofRows
private theorem box28022_15_gram48_run160_eq : (box28022_15_gram48_run128.bind (run row28022Orientation.signs 2 0xb06260b1)) = box28022_15_gram48_run160 := by decide +kernel

private theorem box28022_15_gram48_run : box28022_15_gram44_right.bind (run row28022Orientation.signs 162 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b0915091926153412160b43070ba63b971b8b7a8a1b5a6b4a1b4a0b460b46184a964a864a364a9b3a8b380b384939083ba53b053a06295b154b1b6918691a291b091609150919261534194312160b430a6b4a1b460b46184a364a9b380b3ba53b0539143904354b18691b43063b953b9a6b463b498b394b3ba53b053b430) = box28022_15_gram48_run160 :=
  run_from_eq row28022Orientation.signs 32 130 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b0915091926153412160b43070ba63b971b8b7a8a1b5a6b4a1b4a0b460b46184a964a864a364a9b3a8b380b384939083ba53b053a06295b154b1b6918691a291b091609150919261534194312160b430a6b4a1b460b46184a364a9b380b3ba53b0539143904354b18691b43063b953b9a6b463b498b394b3ba53b053b430 box28022_15_gram48_run0_eq (run_from_eq row28022Orientation.signs 32 98 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b0915091926153412160b43070ba63b971b8b7a8a1b5a6b4a1b4a0b460b46184a964a864a364a9b3a8b380b384939083ba53b053a06295b154b1b6918691 box28022_15_gram48_run32_eq (run_from_eq row28022Orientation.signs 32 66 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691 box28022_15_gram48_run64_eq (run_from_eq row28022Orientation.signs 32 34 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691 box28022_15_gram48_run96_eq (run_from_eq row28022Orientation.signs 32 2 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691 box28022_15_gram48_run128_eq (box28022_15_gram48_run160_eq)))))

def box28022_15_gram48 : Tree 12 := .close 162 0xb06260b1b041b431b4a0b240b430a087b2964286b28470628691b09176819261b4a07190216071ba97b882a7a087428660b46184a864a8b380b3b2839083ba53b0538691a291b091509192615341b4a02160ba40a140b4307120321070bab7a882a7a0872186a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b09150919261534142b02160ba40b43070ba63b9b7a882a7a087b296a1b5a6b4a1b4a0b460b46184a864a364a9b3a8b380b39083ba53b05354b1b6918691a291b0915091926153412160b43070ba63b971b8b7a8a1b5a6b4a1b4a0b460b46184a964a864a364a9b3a8b380b384939083ba53b053a06295b154b1b6918691a291b091609150919261534194312160b430a6b4a1b460b46184a364a9b380b3ba53b0539143904354b18691b43063b953b9a6b463b498b394b3ba53b053b430
private theorem box28022_15_gram48_checked : box28022_15_gram48.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram48_run (by decide +kernel)

def box28022_15_gram44 : Tree 12 := .split 40 0xb691ba51a1956184a95386916184a964a653b0538691534163b465a46184a65365b154b163915091b451541063b4b493849395b1b6918691b09160915091b4519431a640541091b5a05395b150b1b051 3 11 (-86070898733552) box28022_15_gram45 box28022_15_gram48
private theorem box28022_15_gram44_checked : box28022_15_gram44.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram44_run box28022_15_gram44_left_eq box28022_15_gram44_right_eq box28022_15_gram45_checked box28022_15_gram48_checked

def box28022_15_gram38 : Tree 12 := .split 1 0x98b3 1 11 (98980951935009) box28022_15_gram39 box28022_15_gram44
private theorem box28022_15_gram38_checked : box28022_15_gram38.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram38_run box28022_15_gram38_left_eq box28022_15_gram38_right_eq box28022_15_gram39_checked box28022_15_gram44_checked

def box28022_15_gram24 : Tree 12 := .split 5 0x54106591509195b1b091 3 11 (-97309804089542) box28022_15_gram25 box28022_15_gram38
private theorem box28022_15_gram24_checked : box28022_15_gram24.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram24_run box28022_15_gram24_left_eq box28022_15_gram24_right_eq box28022_15_gram25_checked box28022_15_gram38_checked

private def box28022_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram23_right.bind (run row28022Orientation.signs 32 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b691a951b45192608230b19563946184b493849354938093904395b186916591b3916391b091609198319431903191b5b19595b1b051))).map Grid.toRows)
private def box28022_15_gram49_run0 : Option (Grid 12) := box28022_15_gram49_run0Rows.map Grid.ofRows
private theorem box28022_15_gram49_run0_eq : (box28022_15_gram23_right.bind (run row28022Orientation.signs 32 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b691a951b45192608230b19563946184b493849354938093904395b186916591b3916391b091609198319431903191b5b19595b1b051)) = box28022_15_gram49_run0 := by decide +kernel

private def box28022_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram49_run0.bind (run row28022Orientation.signs 8 0x612021a9a287a19560b4a964a864a654))).map Grid.toRows)
private def box28022_15_gram49_run32 : Option (Grid 12) := box28022_15_gram49_run32Rows.map Grid.ofRows
private theorem box28022_15_gram49_run32_eq : (box28022_15_gram49_run0.bind (run row28022Orientation.signs 8 0x612021a9a287a19560b4a964a864a654)) = box28022_15_gram49_run32 := by decide +kernel

private theorem box28022_15_gram49_run : box28022_15_gram23_right.bind (run row28022Orientation.signs 40 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b691a951b45192608230b19563946184b493849354938093904395b186916591b3916391b091609198319431903191b5b19595b1b051) = box28022_15_gram49_run32 :=
  run_from_eq row28022Orientation.signs 32 8 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b691a951b45192608230b19563946184b493849354938093904395b186916591b3916391b091609198319431903191b5b19595b1b051 box28022_15_gram49_run0_eq (box28022_15_gram49_run32_eq)

def box28022_15_gram49 : Tree 12 := .close 40 0x612021a9a287a19560b4a964a864a654a953a65395b165b154b1b691a951b45192608230b19563946184b493849354938093904395b186916591b3916391b091609198319431903191b5b19595b1b051
private theorem box28022_15_gram49_checked : box28022_15_gram49.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram49_run (by decide +kernel)

def box28022_15_gram23 : Tree 12 := .split 0 0x0 1 11 (111016955390759) box28022_15_gram24 box28022_15_gram49
private theorem box28022_15_gram23_checked : box28022_15_gram23.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box28022_15_gram23_run box28022_15_gram23_left_eq box28022_15_gram23_right_eq box28022_15_gram24_checked box28022_15_gram49_checked

private def box28022_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_gram22_right.bind (run row28022Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box28022_15_gram50_run0 : Option (Grid 12) := box28022_15_gram50_run0Rows.map Grid.ofRows
private theorem box28022_15_gram50_run0_eq : (box28022_15_gram22_right.bind (run row28022Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3)) = box28022_15_gram50_run0 := by decide +kernel

private theorem box28022_15_gram50_run : box28022_15_gram22_right.bind (run row28022Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3) = box28022_15_gram50_run0 :=
  box28022_15_gram50_run0_eq

def box28022_15_gram50 : Tree 12 := .close 9 0x98b3b39898b3b39898b3b39898b3b39898b3
private theorem box28022_15_gram50_checked : box28022_15_gram50.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box28022_15_gram50_run (by decide +kernel)

def box28022_15_gram22 : Tree 12 := .split 1 0xb195 3 11 (-74831993377562) box28022_15_gram23 box28022_15_gram50
private theorem box28022_15_gram22_checked : box28022_15_gram22.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram22_run box28022_15_gram22_left_eq box28022_15_gram22_right_eq box28022_15_gram23_checked box28022_15_gram50_checked

def box28022_15_gram10 : Tree 12 := .split 0 0x0 1 11 (86944948479259) box28022_15_gram11 box28022_15_gram22
theorem box28022_15_gram10_checked : box28022_15_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_15_gram10_run box28022_15_gram10_left_eq box28022_15_gram10_right_eq box28022_15_gram11_checked box28022_15_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
