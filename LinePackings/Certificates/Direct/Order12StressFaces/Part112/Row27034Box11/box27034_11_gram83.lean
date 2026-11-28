module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

/-! # Gram checks for row 27034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_11_gram83_run : box27034_11_gram5_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram5_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram5_right

private def box27034_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram5_right 0 0 0 6 (91422947176586) false).map Grid.toRows)
private def box27034_11_gram83_left : Option (Grid 12) := box27034_11_gram83_leftRows.map Grid.ofRows
private theorem box27034_11_gram83_left_eq : splitChild? row27034Orientation.signs box27034_11_gram5_right 0 0 0 6 (91422947176586) false = box27034_11_gram83_left := by decide +kernel

private def box27034_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram5_right 0 0 0 6 (91422947176586) true).map Grid.toRows)
private def box27034_11_gram83_right : Option (Grid 12) := box27034_11_gram83_rightRows.map Grid.ofRows
private theorem box27034_11_gram83_right_eq : splitChild? row27034Orientation.signs box27034_11_gram5_right 0 0 0 6 (91422947176586) true = box27034_11_gram83_right := by decide +kernel

private theorem box27034_11_gram84_run : box27034_11_gram83_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram83_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram83_left

private def box27034_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram83_left 0 0 0 11 (-25701491096078) false).map Grid.toRows)
private def box27034_11_gram84_left : Option (Grid 12) := box27034_11_gram84_leftRows.map Grid.ofRows
private theorem box27034_11_gram84_left_eq : splitChild? row27034Orientation.signs box27034_11_gram83_left 0 0 0 11 (-25701491096078) false = box27034_11_gram84_left := by decide +kernel

private def box27034_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram83_left 0 0 0 11 (-25701491096078) true).map Grid.toRows)
private def box27034_11_gram84_right : Option (Grid 12) := box27034_11_gram84_rightRows.map Grid.ofRows
private theorem box27034_11_gram84_right_eq : splitChild? row27034Orientation.signs box27034_11_gram83_left 0 0 0 11 (-25701491096078) true = box27034_11_gram84_right := by decide +kernel

private def box27034_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram84_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410))).map Grid.toRows)
private def box27034_11_gram85_run0 : Option (Grid 12) := box27034_11_gram85_run0Rows.map Grid.ofRows
private theorem box27034_11_gram85_run0_eq : (box27034_11_gram84_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410)) = box27034_11_gram85_run0 := by decide +kernel

private theorem box27034_11_gram85_run : box27034_11_gram84_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410) = box27034_11_gram85_run0 :=
  box27034_11_gram85_run0_eq

private def box27034_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram85_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram85_left : Option (Grid 12) := box27034_11_gram85_leftRows.map Grid.ofRows
private theorem box27034_11_gram85_left_eq : splitChild? row27034Orientation.signs box27034_11_gram85_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram85_left := by decide +kernel

private def box27034_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram85_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram85_right : Option (Grid 12) := box27034_11_gram85_rightRows.map Grid.ofRows
private theorem box27034_11_gram85_right_eq : splitChild? row27034Orientation.signs box27034_11_gram85_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram85_right := by decide +kernel

private def box27034_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram85_left.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_11_gram86_run0 : Option (Grid 12) := box27034_11_gram86_run0Rows.map Grid.ofRows
private theorem box27034_11_gram86_run0_eq : (box27034_11_gram85_left.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_11_gram86_run0 := by decide +kernel

private theorem box27034_11_gram86_run : box27034_11_gram85_left.bind (run row27034Orientation.signs 2 0x61436340) = box27034_11_gram86_run0 :=
  box27034_11_gram86_run0_eq

private def box27034_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram86_run0 0 0 0 6 (58459458790842) false).map Grid.toRows)
private def box27034_11_gram86_left : Option (Grid 12) := box27034_11_gram86_leftRows.map Grid.ofRows
private theorem box27034_11_gram86_left_eq : splitChild? row27034Orientation.signs box27034_11_gram86_run0 0 0 0 6 (58459458790842) false = box27034_11_gram86_left := by decide +kernel

private def box27034_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram86_run0 0 0 0 6 (58459458790842) true).map Grid.toRows)
private def box27034_11_gram86_right : Option (Grid 12) := box27034_11_gram86_rightRows.map Grid.ofRows
private theorem box27034_11_gram86_right_eq : splitChild? row27034Orientation.signs box27034_11_gram86_run0 0 0 0 6 (58459458790842) true = box27034_11_gram86_right := by decide +kernel

private def box27034_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram86_left.bind (run row27034Orientation.signs 32 0x319493649162643292312130632061204210321093646342423121402130631032104296923121306120321091439364423121306320321021303210216063406140))).map Grid.toRows)
private def box27034_11_gram87_run0 : Option (Grid 12) := box27034_11_gram87_run0Rows.map Grid.ofRows
private theorem box27034_11_gram87_run0_eq : (box27034_11_gram86_left.bind (run row27034Orientation.signs 32 0x319493649162643292312130632061204210321093646342423121402130631032104296923121306120321091439364423121306320321021303210216063406140)) = box27034_11_gram87_run0 := by decide +kernel

private def box27034_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram87_run0.bind (run row27034Orientation.signs 1 0x3194))).map Grid.toRows)
private def box27034_11_gram87_run32 : Option (Grid 12) := box27034_11_gram87_run32Rows.map Grid.ofRows
private theorem box27034_11_gram87_run32_eq : (box27034_11_gram87_run0.bind (run row27034Orientation.signs 1 0x3194)) = box27034_11_gram87_run32 := by decide +kernel

private theorem box27034_11_gram87_run : box27034_11_gram86_left.bind (run row27034Orientation.signs 33 0x319493649162643292312130632061204210321093646342423121402130631032104296923121306120321091439364423121306320321021303210216063406140) = box27034_11_gram87_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x319493649162643292312130632061204210321093646342423121402130631032104296923121306120321091439364423121306320321021303210216063406140 box27034_11_gram87_run0_eq (box27034_11_gram87_run32_eq)

def box27034_11_gram87 : Tree 12 := .close 33 0x319493649162643292312130632061204210321093646342423121402130631032104296923121306120321091439364423121306320321021303210216063406140
private theorem box27034_11_gram87_checked : box27034_11_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram87_run (by decide +kernel)

private theorem box27034_11_gram88_run : box27034_11_gram86_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram86_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram86_right

private def box27034_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram86_right 0 0 0 11 (-49093751607857) false).map Grid.toRows)
private def box27034_11_gram88_left : Option (Grid 12) := box27034_11_gram88_leftRows.map Grid.ofRows
private theorem box27034_11_gram88_left_eq : splitChild? row27034Orientation.signs box27034_11_gram86_right 0 0 0 11 (-49093751607857) false = box27034_11_gram88_left := by decide +kernel

private def box27034_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram86_right 0 0 0 11 (-49093751607857) true).map Grid.toRows)
private def box27034_11_gram88_right : Option (Grid 12) := box27034_11_gram88_rightRows.map Grid.ofRows
private theorem box27034_11_gram88_right_eq : splitChild? row27034Orientation.signs box27034_11_gram86_right 0 0 0 11 (-49093751607857) true = box27034_11_gram88_right := by decide +kernel

private def box27034_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram88_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram89_run0 : Option (Grid 12) := box27034_11_gram89_run0Rows.map Grid.ofRows
private theorem box27034_11_gram89_run0_eq : (box27034_11_gram88_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram89_run0 := by decide +kernel

private theorem box27034_11_gram89_run : box27034_11_gram88_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram89_run0 :=
  box27034_11_gram89_run0_eq

private def box27034_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram89_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram89_left : Option (Grid 12) := box27034_11_gram89_leftRows.map Grid.ofRows
private theorem box27034_11_gram89_left_eq : splitChild? row27034Orientation.signs box27034_11_gram89_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram89_left := by decide +kernel

private def box27034_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram89_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram89_right : Option (Grid 12) := box27034_11_gram89_rightRows.map Grid.ofRows
private theorem box27034_11_gram89_right_eq : splitChild? row27034Orientation.signs box27034_11_gram89_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram89_right := by decide +kernel

private def box27034_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram89_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_11_gram90_run0 : Option (Grid 12) := box27034_11_gram90_run0Rows.map Grid.ofRows
private theorem box27034_11_gram90_run0_eq : (box27034_11_gram89_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_11_gram90_run0 := by decide +kernel

private theorem box27034_11_gram90_run : box27034_11_gram89_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_11_gram90_run0 :=
  box27034_11_gram90_run0_eq

def box27034_11_gram90 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_11_gram90_checked : box27034_11_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram89_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram90_run (by decide +kernel)

private def box27034_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram89_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_11_gram91_run0 : Option (Grid 12) := box27034_11_gram91_run0Rows.map Grid.ofRows
private theorem box27034_11_gram91_run0_eq : (box27034_11_gram89_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340)) = box27034_11_gram91_run0 := by decide +kernel

private theorem box27034_11_gram91_run : box27034_11_gram89_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340) = box27034_11_gram91_run0 :=
  box27034_11_gram91_run0_eq

def box27034_11_gram91 : Tree 12 := .close 10 0x609490b39062b34092b690b6b9649364b4606340
private theorem box27034_11_gram91_checked : box27034_11_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram91_run (by decide +kernel)

def box27034_11_gram89 : Tree 12 := .split 1 0xb260 4 6 (-94017899261327) box27034_11_gram90 box27034_11_gram91
private theorem box27034_11_gram89_checked : box27034_11_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram89_run box27034_11_gram89_left_eq box27034_11_gram89_right_eq box27034_11_gram90_checked box27034_11_gram91_checked

private def box27034_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram88_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram92_run0 : Option (Grid 12) := box27034_11_gram92_run0Rows.map Grid.ofRows
private theorem box27034_11_gram92_run0_eq : (box27034_11_gram88_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram92_run0 := by decide +kernel

private theorem box27034_11_gram92_run : box27034_11_gram88_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram92_run0 :=
  box27034_11_gram92_run0_eq

private def box27034_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram92_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram92_left : Option (Grid 12) := box27034_11_gram92_leftRows.map Grid.ofRows
private theorem box27034_11_gram92_left_eq : splitChild? row27034Orientation.signs box27034_11_gram92_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram92_left := by decide +kernel

private def box27034_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram92_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram92_right : Option (Grid 12) := box27034_11_gram92_rightRows.map Grid.ofRows
private theorem box27034_11_gram92_right_eq : splitChild? row27034Orientation.signs box27034_11_gram92_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram92_right := by decide +kernel

private def box27034_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram92_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460))).map Grid.toRows)
private def box27034_11_gram93_run0 : Option (Grid 12) := box27034_11_gram93_run0Rows.map Grid.ofRows
private theorem box27034_11_gram93_run0_eq : (box27034_11_gram92_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460)) = box27034_11_gram93_run0 := by decide +kernel

private theorem box27034_11_gram93_run : box27034_11_gram92_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460) = box27034_11_gram93_run0 :=
  box27034_11_gram93_run0_eq

def box27034_11_gram93 : Tree 12 := .close 7 0xb0949064906292b690b6b964b460
private theorem box27034_11_gram93_checked : box27034_11_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram92_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram93_run (by decide +kernel)

private def box27034_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram92_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_11_gram94_run0 : Option (Grid 12) := box27034_11_gram94_run0Rows.map Grid.ofRows
private theorem box27034_11_gram94_run0_eq : (box27034_11_gram92_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340)) = box27034_11_gram94_run0 := by decide +kernel

private theorem box27034_11_gram94_run : box27034_11_gram92_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340) = box27034_11_gram94_run0 :=
  box27034_11_gram94_run0_eq

def box27034_11_gram94 : Tree 12 := .close 10 0x609490b39062b34092b690b6b9649364b4606340
private theorem box27034_11_gram94_checked : box27034_11_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram94_run (by decide +kernel)

def box27034_11_gram92 : Tree 12 := .split 1 0xb260 4 6 (-94017899261327) box27034_11_gram93 box27034_11_gram94
private theorem box27034_11_gram92_checked : box27034_11_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram92_run box27034_11_gram92_left_eq box27034_11_gram92_right_eq box27034_11_gram93_checked box27034_11_gram94_checked

def box27034_11_gram88 : Tree 12 := .split 0 0x0 0 11 (-49093751607857) box27034_11_gram89 box27034_11_gram92
private theorem box27034_11_gram88_checked : box27034_11_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram86_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram88_run box27034_11_gram88_left_eq box27034_11_gram88_right_eq box27034_11_gram89_checked box27034_11_gram92_checked

def box27034_11_gram86 : Tree 12 := .split 2 0x61436340 0 6 (58459458790842) box27034_11_gram87 box27034_11_gram88
private theorem box27034_11_gram86_checked : box27034_11_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram86_run box27034_11_gram86_left_eq box27034_11_gram86_right_eq box27034_11_gram87_checked box27034_11_gram88_checked

private def box27034_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram85_right.bind (run row27034Orientation.signs 28 0x9341903121303210914393412130321091439341914393412130914393419143934191439341904191439341914321606140936461436340))).map Grid.toRows)
private def box27034_11_gram95_run0 : Option (Grid 12) := box27034_11_gram95_run0Rows.map Grid.ofRows
private theorem box27034_11_gram95_run0_eq : (box27034_11_gram85_right.bind (run row27034Orientation.signs 28 0x9341903121303210914393412130321091439341914393412130914393419143934191439341904191439341914321606140936461436340)) = box27034_11_gram95_run0 := by decide +kernel

private theorem box27034_11_gram95_run : box27034_11_gram85_right.bind (run row27034Orientation.signs 28 0x9341903121303210914393412130321091439341914393412130914393419143934191439341904191439341914321606140936461436340) = box27034_11_gram95_run0 :=
  box27034_11_gram95_run0_eq

private def box27034_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram95_run0 0 0 0 6 (58459458790842) false).map Grid.toRows)
private def box27034_11_gram95_left : Option (Grid 12) := box27034_11_gram95_leftRows.map Grid.ofRows
private theorem box27034_11_gram95_left_eq : splitChild? row27034Orientation.signs box27034_11_gram95_run0 0 0 0 6 (58459458790842) false = box27034_11_gram95_left := by decide +kernel

private def box27034_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram95_run0 0 0 0 6 (58459458790842) true).map Grid.toRows)
private def box27034_11_gram95_right : Option (Grid 12) := box27034_11_gram95_rightRows.map Grid.ofRows
private theorem box27034_11_gram95_right_eq : splitChild? row27034Orientation.signs box27034_11_gram95_run0 0 0 0 6 (58459458790842) true = box27034_11_gram95_right := by decide +kernel

private def box27034_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram95_left.bind (run row27034Orientation.signs 5 0x31949162923121606120))).map Grid.toRows)
private def box27034_11_gram96_run0 : Option (Grid 12) := box27034_11_gram96_run0Rows.map Grid.ofRows
private theorem box27034_11_gram96_run0_eq : (box27034_11_gram95_left.bind (run row27034Orientation.signs 5 0x31949162923121606120)) = box27034_11_gram96_run0 := by decide +kernel

private theorem box27034_11_gram96_run : box27034_11_gram95_left.bind (run row27034Orientation.signs 5 0x31949162923121606120) = box27034_11_gram96_run0 :=
  box27034_11_gram96_run0_eq

def box27034_11_gram96 : Tree 12 := .close 5 0x31949162923121606120
private theorem box27034_11_gram96_checked : box27034_11_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram96_run (by decide +kernel)

private def box27034_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram95_right.bind (run row27034Orientation.signs 9 0x934193409140931090439062923121606140))).map Grid.toRows)
private def box27034_11_gram97_run0 : Option (Grid 12) := box27034_11_gram97_run0Rows.map Grid.ofRows
private theorem box27034_11_gram97_run0_eq : (box27034_11_gram95_right.bind (run row27034Orientation.signs 9 0x934193409140931090439062923121606140)) = box27034_11_gram97_run0 := by decide +kernel

private theorem box27034_11_gram97_run : box27034_11_gram95_right.bind (run row27034Orientation.signs 9 0x934193409140931090439062923121606140) = box27034_11_gram97_run0 :=
  box27034_11_gram97_run0_eq

def box27034_11_gram97 : Tree 12 := .close 9 0x934193409140931090439062923121606140
private theorem box27034_11_gram97_checked : box27034_11_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram97_run (by decide +kernel)

def box27034_11_gram95 : Tree 12 := .split 28 0x9341903121303210914393412130321091439341914393412130914393419143934191439341904191439341914321606140936461436340 0 6 (58459458790842) box27034_11_gram96 box27034_11_gram97
private theorem box27034_11_gram95_checked : box27034_11_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram95_run box27034_11_gram95_left_eq box27034_11_gram95_right_eq box27034_11_gram96_checked box27034_11_gram97_checked

def box27034_11_gram85 : Tree 12 := .split 4 0x6320321021b0b410 4 6 (-71177256309251) box27034_11_gram86 box27034_11_gram95
private theorem box27034_11_gram85_checked : box27034_11_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram84_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram85_run box27034_11_gram85_left_eq box27034_11_gram85_right_eq box27034_11_gram86_checked box27034_11_gram95_checked

private def box27034_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram84_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410))).map Grid.toRows)
private def box27034_11_gram98_run0 : Option (Grid 12) := box27034_11_gram98_run0Rows.map Grid.ofRows
private theorem box27034_11_gram98_run0_eq : (box27034_11_gram84_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410)) = box27034_11_gram98_run0 := by decide +kernel

private theorem box27034_11_gram98_run : box27034_11_gram84_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410) = box27034_11_gram98_run0 :=
  box27034_11_gram98_run0_eq

private def box27034_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram98_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram98_left : Option (Grid 12) := box27034_11_gram98_leftRows.map Grid.ofRows
private theorem box27034_11_gram98_left_eq : splitChild? row27034Orientation.signs box27034_11_gram98_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram98_left := by decide +kernel

private def box27034_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram98_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram98_right : Option (Grid 12) := box27034_11_gram98_rightRows.map Grid.ofRows
private theorem box27034_11_gram98_right_eq : splitChild? row27034Orientation.signs box27034_11_gram98_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram98_right := by decide +kernel

private def box27034_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram98_left.bind (run row27034Orientation.signs 26 0x60b4504154b0b450504154b0b450504154b0504154b0504154b0504154b05460614365b06340631050b161b0b140b496b4606140))).map Grid.toRows)
private def box27034_11_gram99_run0 : Option (Grid 12) := box27034_11_gram99_run0Rows.map Grid.ofRows
private theorem box27034_11_gram99_run0_eq : (box27034_11_gram98_left.bind (run row27034Orientation.signs 26 0x60b4504154b0b450504154b0b450504154b0504154b0504154b0504154b05460614365b06340631050b161b0b140b496b4606140)) = box27034_11_gram99_run0 := by decide +kernel

private theorem box27034_11_gram99_run : box27034_11_gram98_left.bind (run row27034Orientation.signs 26 0x60b4504154b0b450504154b0b450504154b0504154b0504154b0504154b05460614365b06340631050b161b0b140b496b4606140) = box27034_11_gram99_run0 :=
  box27034_11_gram99_run0_eq

private def box27034_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram99_run0 0 0 0 6 (63092127146713) false).map Grid.toRows)
private def box27034_11_gram99_left : Option (Grid 12) := box27034_11_gram99_leftRows.map Grid.ofRows
private theorem box27034_11_gram99_left_eq : splitChild? row27034Orientation.signs box27034_11_gram99_run0 0 0 0 6 (63092127146713) false = box27034_11_gram99_left := by decide +kernel

private def box27034_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram99_run0 0 0 0 6 (63092127146713) true).map Grid.toRows)
private def box27034_11_gram99_right : Option (Grid 12) := box27034_11_gram99_rightRows.map Grid.ofRows
private theorem box27034_11_gram99_right_eq : splitChild? row27034Orientation.signs box27034_11_gram99_run0 0 0 0 6 (63092127146713) true = box27034_11_gram99_right := by decide +kernel

private def box27034_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram99_left.bind (run row27034Orientation.signs 6 0xb064b054504154b0b460b450))).map Grid.toRows)
private def box27034_11_gram100_run0 : Option (Grid 12) := box27034_11_gram100_run0Rows.map Grid.ofRows
private theorem box27034_11_gram100_run0_eq : (box27034_11_gram99_left.bind (run row27034Orientation.signs 6 0xb064b054504154b0b460b450)) = box27034_11_gram100_run0 := by decide +kernel

private theorem box27034_11_gram100_run : box27034_11_gram99_left.bind (run row27034Orientation.signs 6 0xb064b054504154b0b460b450) = box27034_11_gram100_run0 :=
  box27034_11_gram100_run0_eq

def box27034_11_gram100 : Tree 12 := .close 6 0xb064b054504154b0b460b450
private theorem box27034_11_gram100_checked : box27034_11_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram99_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram100_run (by decide +kernel)

private def box27034_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram99_right.bind (run row27034Orientation.signs 19 0x6420429692b364b0b450b3503210b9649364504164b054b042b0b2602160b450b34063406140))).map Grid.toRows)
private def box27034_11_gram101_run0 : Option (Grid 12) := box27034_11_gram101_run0Rows.map Grid.ofRows
private theorem box27034_11_gram101_run0_eq : (box27034_11_gram99_right.bind (run row27034Orientation.signs 19 0x6420429692b364b0b450b3503210b9649364504164b054b042b0b2602160b450b34063406140)) = box27034_11_gram101_run0 := by decide +kernel

private theorem box27034_11_gram101_run : box27034_11_gram99_right.bind (run row27034Orientation.signs 19 0x6420429692b364b0b450b3503210b9649364504164b054b042b0b2602160b450b34063406140) = box27034_11_gram101_run0 :=
  box27034_11_gram101_run0_eq

def box27034_11_gram101 : Tree 12 := .close 19 0x6420429692b364b0b450b3503210b9649364504164b054b042b0b2602160b450b34063406140
private theorem box27034_11_gram101_checked : box27034_11_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram99_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram101_run (by decide +kernel)

def box27034_11_gram99 : Tree 12 := .split 26 0x60b4504154b0b450504154b0b450504154b0504154b0504154b0504154b05460614365b06340631050b161b0b140b496b4606140 0 6 (63092127146713) box27034_11_gram100 box27034_11_gram101
private theorem box27034_11_gram99_checked : box27034_11_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram98_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram99_run box27034_11_gram99_left_eq box27034_11_gram99_right_eq box27034_11_gram100_checked box27034_11_gram101_checked

private def box27034_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram98_right.bind (run row27034Orientation.signs 9 0x40b5504154b0546050b1b4515460b140b460))).map Grid.toRows)
private def box27034_11_gram102_run0 : Option (Grid 12) := box27034_11_gram102_run0Rows.map Grid.ofRows
private theorem box27034_11_gram102_run0_eq : (box27034_11_gram98_right.bind (run row27034Orientation.signs 9 0x40b5504154b0546050b1b4515460b140b460)) = box27034_11_gram102_run0 := by decide +kernel

private theorem box27034_11_gram102_run : box27034_11_gram98_right.bind (run row27034Orientation.signs 9 0x40b5504154b0546050b1b4515460b140b460) = box27034_11_gram102_run0 :=
  box27034_11_gram102_run0_eq

def box27034_11_gram102 : Tree 12 := .close 9 0x40b5504154b0546050b1b4515460b140b460
private theorem box27034_11_gram102_checked : box27034_11_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram102_run (by decide +kernel)

def box27034_11_gram98 : Tree 12 := .split 5 0x65b050b1b430b130b410 4 6 (-71177256309251) box27034_11_gram99 box27034_11_gram102
private theorem box27034_11_gram98_checked : box27034_11_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram84_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram98_run box27034_11_gram98_left_eq box27034_11_gram98_right_eq box27034_11_gram99_checked box27034_11_gram102_checked

def box27034_11_gram84 : Tree 12 := .split 0 0x0 0 11 (-25701491096078) box27034_11_gram85 box27034_11_gram98
private theorem box27034_11_gram84_checked : box27034_11_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram83_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram84_run box27034_11_gram84_left_eq box27034_11_gram84_right_eq box27034_11_gram85_checked box27034_11_gram98_checked

private theorem box27034_11_gram103_run : box27034_11_gram83_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram83_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram83_right

private def box27034_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram83_right 0 0 0 11 (-25701491096078) false).map Grid.toRows)
private def box27034_11_gram103_left : Option (Grid 12) := box27034_11_gram103_leftRows.map Grid.ofRows
private theorem box27034_11_gram103_left_eq : splitChild? row27034Orientation.signs box27034_11_gram83_right 0 0 0 11 (-25701491096078) false = box27034_11_gram103_left := by decide +kernel

private def box27034_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram83_right 0 0 0 11 (-25701491096078) true).map Grid.toRows)
private def box27034_11_gram103_right : Option (Grid 12) := box27034_11_gram103_rightRows.map Grid.ofRows
private theorem box27034_11_gram103_right_eq : splitChild? row27034Orientation.signs box27034_11_gram83_right 0 0 0 11 (-25701491096078) true = box27034_11_gram103_right := by decide +kernel

private def box27034_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram103_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0))).map Grid.toRows)
private def box27034_11_gram104_run0 : Option (Grid 12) := box27034_11_gram104_run0Rows.map Grid.ofRows
private theorem box27034_11_gram104_run0_eq : (box27034_11_gram103_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0)) = box27034_11_gram104_run0 := by decide +kernel

private theorem box27034_11_gram104_run : box27034_11_gram103_left.bind (run row27034Orientation.signs 8 0x4231423021306310321060b261b021b0) = box27034_11_gram104_run0 :=
  box27034_11_gram104_run0_eq

private def box27034_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram104_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram104_left : Option (Grid 12) := box27034_11_gram104_leftRows.map Grid.ofRows
private theorem box27034_11_gram104_left_eq : splitChild? row27034Orientation.signs box27034_11_gram104_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram104_left := by decide +kernel

private def box27034_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram104_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram104_right : Option (Grid 12) := box27034_11_gram104_rightRows.map Grid.ofRows
private theorem box27034_11_gram104_right_eq : splitChild? row27034Orientation.signs box27034_11_gram104_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram104_right := by decide +kernel

private theorem box27034_11_gram105_run : box27034_11_gram104_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram104_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram104_left

private def box27034_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram104_left 0 0 0 11 (-49093751607857) false).map Grid.toRows)
private def box27034_11_gram105_left : Option (Grid 12) := box27034_11_gram105_leftRows.map Grid.ofRows
private theorem box27034_11_gram105_left_eq : splitChild? row27034Orientation.signs box27034_11_gram104_left 0 0 0 11 (-49093751607857) false = box27034_11_gram105_left := by decide +kernel

private def box27034_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram104_left 0 0 0 11 (-49093751607857) true).map Grid.toRows)
private def box27034_11_gram105_right : Option (Grid 12) := box27034_11_gram105_rightRows.map Grid.ofRows
private theorem box27034_11_gram105_right_eq : splitChild? row27034Orientation.signs box27034_11_gram104_left 0 0 0 11 (-49093751607857) true = box27034_11_gram105_right := by decide +kernel

private def box27034_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram105_left.bind (run row27034Orientation.signs 15 0x429660b292b6b260b96460b2b460b26060b2b26060b2b26060b2b410b210))).map Grid.toRows)
private def box27034_11_gram106_run0 : Option (Grid 12) := box27034_11_gram106_run0Rows.map Grid.ofRows
private theorem box27034_11_gram106_run0_eq : (box27034_11_gram105_left.bind (run row27034Orientation.signs 15 0x429660b292b6b260b96460b2b460b26060b2b26060b2b26060b2b410b210)) = box27034_11_gram106_run0 := by decide +kernel

private theorem box27034_11_gram106_run : box27034_11_gram105_left.bind (run row27034Orientation.signs 15 0x429660b292b6b260b96460b2b460b26060b2b26060b2b26060b2b410b210) = box27034_11_gram106_run0 :=
  box27034_11_gram106_run0_eq

private def box27034_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram106_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram106_left : Option (Grid 12) := box27034_11_gram106_leftRows.map Grid.ofRows
private theorem box27034_11_gram106_left_eq : splitChild? row27034Orientation.signs box27034_11_gram106_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram106_left := by decide +kernel

private def box27034_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram106_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram106_right : Option (Grid 12) := box27034_11_gram106_rightRows.map Grid.ofRows
private theorem box27034_11_gram106_right_eq : splitChild? row27034Orientation.signs box27034_11_gram106_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram106_right := by decide +kernel

private def box27034_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram106_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_11_gram107_run0 : Option (Grid 12) := box27034_11_gram107_run0Rows.map Grid.ofRows
private theorem box27034_11_gram107_run0_eq : (box27034_11_gram106_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_11_gram107_run0 := by decide +kernel

private theorem box27034_11_gram107_run : box27034_11_gram106_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_11_gram107_run0 :=
  box27034_11_gram107_run0_eq

def box27034_11_gram107 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_11_gram107_checked : box27034_11_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram106_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram107_run (by decide +kernel)

private def box27034_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram106_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_11_gram108_run0 : Option (Grid 12) := box27034_11_gram108_run0Rows.map Grid.ofRows
private theorem box27034_11_gram108_run0_eq : (box27034_11_gram106_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_11_gram108_run0 := by decide +kernel

private theorem box27034_11_gram108_run : box27034_11_gram106_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_11_gram108_run0 :=
  box27034_11_gram108_run0_eq

def box27034_11_gram108 : Tree 12 := .close 3 0x429692644260
private theorem box27034_11_gram108_checked : box27034_11_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram106_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram108_run (by decide +kernel)

def box27034_11_gram106 : Tree 12 := .split 15 0x429660b292b6b260b96460b2b460b26060b2b26060b2b26060b2b410b210 4 6 (-94017899261327) box27034_11_gram107 box27034_11_gram108
private theorem box27034_11_gram106_checked : box27034_11_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram105_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram106_run box27034_11_gram106_left_eq box27034_11_gram106_right_eq box27034_11_gram107_checked box27034_11_gram108_checked

private def box27034_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram105_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410))).map Grid.toRows)
private def box27034_11_gram109_run0 : Option (Grid 12) := box27034_11_gram109_run0Rows.map Grid.ofRows
private theorem box27034_11_gram109_run0_eq : (box27034_11_gram105_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410)) = box27034_11_gram109_run0 := by decide +kernel

private theorem box27034_11_gram109_run : box27034_11_gram105_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410) = box27034_11_gram109_run0 :=
  box27034_11_gram109_run0_eq

private def box27034_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram109_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram109_left : Option (Grid 12) := box27034_11_gram109_leftRows.map Grid.ofRows
private theorem box27034_11_gram109_left_eq : splitChild? row27034Orientation.signs box27034_11_gram109_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram109_left := by decide +kernel

private def box27034_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram109_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram109_right : Option (Grid 12) := box27034_11_gram109_rightRows.map Grid.ofRows
private theorem box27034_11_gram109_right_eq : splitChild? row27034Orientation.signs box27034_11_gram109_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram109_right := by decide +kernel

private def box27034_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram109_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_11_gram110_run0 : Option (Grid 12) := box27034_11_gram110_run0Rows.map Grid.ofRows
private theorem box27034_11_gram110_run0_eq : (box27034_11_gram109_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_11_gram110_run0 := by decide +kernel

private theorem box27034_11_gram110_run : box27034_11_gram109_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_11_gram110_run0 :=
  box27034_11_gram110_run0_eq

def box27034_11_gram110 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_11_gram110_checked : box27034_11_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram110_run (by decide +kernel)

private def box27034_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram109_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_11_gram111_run0 : Option (Grid 12) := box27034_11_gram111_run0Rows.map Grid.ofRows
private theorem box27034_11_gram111_run0_eq : (box27034_11_gram109_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_11_gram111_run0 := by decide +kernel

private theorem box27034_11_gram111_run : box27034_11_gram109_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_11_gram111_run0 :=
  box27034_11_gram111_run0_eq

def box27034_11_gram111 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_11_gram111_checked : box27034_11_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram109_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram111_run (by decide +kernel)

def box27034_11_gram109 : Tree 12 := .split 6 0xb26060b2b26060b2b260b410 4 6 (-94017899261327) box27034_11_gram110 box27034_11_gram111
private theorem box27034_11_gram109_checked : box27034_11_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram105_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram109_run box27034_11_gram109_left_eq box27034_11_gram109_right_eq box27034_11_gram110_checked box27034_11_gram111_checked

def box27034_11_gram105 : Tree 12 := .split 0 0x0 0 11 (-49093751607857) box27034_11_gram106 box27034_11_gram109
private theorem box27034_11_gram105_checked : box27034_11_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram105_run box27034_11_gram105_left_eq box27034_11_gram105_right_eq box27034_11_gram106_checked box27034_11_gram109_checked

private theorem box27034_11_gram112_run : box27034_11_gram104_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram104_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram104_right

private def box27034_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram104_right 0 0 0 11 (-49093751607857) false).map Grid.toRows)
private def box27034_11_gram112_left : Option (Grid 12) := box27034_11_gram112_leftRows.map Grid.ofRows
private theorem box27034_11_gram112_left_eq : splitChild? row27034Orientation.signs box27034_11_gram104_right 0 0 0 11 (-49093751607857) false = box27034_11_gram112_left := by decide +kernel

private def box27034_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram104_right 0 0 0 11 (-49093751607857) true).map Grid.toRows)
private def box27034_11_gram112_right : Option (Grid 12) := box27034_11_gram112_rightRows.map Grid.ofRows
private theorem box27034_11_gram112_right_eq : splitChild? row27034Orientation.signs box27034_11_gram104_right 0 0 0 11 (-49093751607857) true = box27034_11_gram112_right := by decide +kernel

private def box27034_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram112_left.bind (run row27034Orientation.signs 12 0x60b2b260216061402130321060b2b2602160614060b2b260))).map Grid.toRows)
private def box27034_11_gram113_run0 : Option (Grid 12) := box27034_11_gram113_run0Rows.map Grid.ofRows
private theorem box27034_11_gram113_run0_eq : (box27034_11_gram112_left.bind (run row27034Orientation.signs 12 0x60b2b260216061402130321060b2b2602160614060b2b260)) = box27034_11_gram113_run0 := by decide +kernel

private theorem box27034_11_gram113_run : box27034_11_gram112_left.bind (run row27034Orientation.signs 12 0x60b2b260216061402130321060b2b2602160614060b2b260) = box27034_11_gram113_run0 :=
  box27034_11_gram113_run0_eq

private def box27034_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram113_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box27034_11_gram113_left : Option (Grid 12) := box27034_11_gram113_leftRows.map Grid.ofRows
private theorem box27034_11_gram113_left_eq : splitChild? row27034Orientation.signs box27034_11_gram113_run0 0 0 4 6 (-48336613357175) false = box27034_11_gram113_left := by decide +kernel

private def box27034_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram113_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box27034_11_gram113_right : Option (Grid 12) := box27034_11_gram113_rightRows.map Grid.ofRows
private theorem box27034_11_gram113_right_eq : splitChild? row27034Orientation.signs box27034_11_gram113_run0 0 0 4 6 (-48336613357175) true = box27034_11_gram113_right := by decide +kernel

private def box27034_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram113_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_11_gram114_run0 : Option (Grid 12) := box27034_11_gram114_run0Rows.map Grid.ofRows
private theorem box27034_11_gram114_run0_eq : (box27034_11_gram113_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_11_gram114_run0 := by decide +kernel

private theorem box27034_11_gram114_run : box27034_11_gram113_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_11_gram114_run0 :=
  box27034_11_gram114_run0_eq

def box27034_11_gram114 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_11_gram114_checked : box27034_11_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram113_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram114_run (by decide +kernel)

private def box27034_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram113_right.bind (run row27034Orientation.signs 19 0x93419340914090439362906293416340321092649164906460b2b26042602160614021303210))).map Grid.toRows)
private def box27034_11_gram115_run0 : Option (Grid 12) := box27034_11_gram115_run0Rows.map Grid.ofRows
private theorem box27034_11_gram115_run0_eq : (box27034_11_gram113_right.bind (run row27034Orientation.signs 19 0x93419340914090439362906293416340321092649164906460b2b26042602160614021303210)) = box27034_11_gram115_run0 := by decide +kernel

private theorem box27034_11_gram115_run : box27034_11_gram113_right.bind (run row27034Orientation.signs 19 0x93419340914090439362906293416340321092649164906460b2b26042602160614021303210) = box27034_11_gram115_run0 :=
  box27034_11_gram115_run0_eq

def box27034_11_gram115 : Tree 12 := .close 19 0x93419340914090439362906293416340321092649164906460b2b26042602160614021303210
private theorem box27034_11_gram115_checked : box27034_11_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram113_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram115_run (by decide +kernel)

def box27034_11_gram113 : Tree 12 := .split 12 0x60b2b260216061402130321060b2b2602160614060b2b260 4 6 (-48336613357175) box27034_11_gram114 box27034_11_gram115
private theorem box27034_11_gram113_checked : box27034_11_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram112_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram113_run box27034_11_gram113_left_eq box27034_11_gram113_right_eq box27034_11_gram114_checked box27034_11_gram115_checked

private def box27034_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram112_right.bind (run row27034Orientation.signs 8 0x60b2b26060b2b26060b2b26060b2b260))).map Grid.toRows)
private def box27034_11_gram116_run0 : Option (Grid 12) := box27034_11_gram116_run0Rows.map Grid.ofRows
private theorem box27034_11_gram116_run0_eq : (box27034_11_gram112_right.bind (run row27034Orientation.signs 8 0x60b2b26060b2b26060b2b26060b2b260)) = box27034_11_gram116_run0 := by decide +kernel

private theorem box27034_11_gram116_run : box27034_11_gram112_right.bind (run row27034Orientation.signs 8 0x60b2b26060b2b26060b2b26060b2b260) = box27034_11_gram116_run0 :=
  box27034_11_gram116_run0_eq

private def box27034_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram116_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box27034_11_gram116_left : Option (Grid 12) := box27034_11_gram116_leftRows.map Grid.ofRows
private theorem box27034_11_gram116_left_eq : splitChild? row27034Orientation.signs box27034_11_gram116_run0 0 0 4 6 (-48336613357175) false = box27034_11_gram116_left := by decide +kernel

private def box27034_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram116_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box27034_11_gram116_right : Option (Grid 12) := box27034_11_gram116_rightRows.map Grid.ofRows
private theorem box27034_11_gram116_right_eq : splitChild? row27034Orientation.signs box27034_11_gram116_run0 0 0 4 6 (-48336613357175) true = box27034_11_gram116_right := by decide +kernel

private def box27034_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram116_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_11_gram117_run0 : Option (Grid 12) := box27034_11_gram117_run0Rows.map Grid.ofRows
private theorem box27034_11_gram117_run0_eq : (box27034_11_gram116_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_11_gram117_run0 := by decide +kernel

private theorem box27034_11_gram117_run : box27034_11_gram116_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_11_gram117_run0 :=
  box27034_11_gram117_run0_eq

def box27034_11_gram117 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_11_gram117_checked : box27034_11_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram116_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram117_run (by decide +kernel)

private def box27034_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram116_right.bind (run row27034Orientation.signs 18 0x914091309310904390629341903192649143906293414296936492649164426063406140))).map Grid.toRows)
private def box27034_11_gram118_run0 : Option (Grid 12) := box27034_11_gram118_run0Rows.map Grid.ofRows
private theorem box27034_11_gram118_run0_eq : (box27034_11_gram116_right.bind (run row27034Orientation.signs 18 0x914091309310904390629341903192649143906293414296936492649164426063406140)) = box27034_11_gram118_run0 := by decide +kernel

private theorem box27034_11_gram118_run : box27034_11_gram116_right.bind (run row27034Orientation.signs 18 0x914091309310904390629341903192649143906293414296936492649164426063406140) = box27034_11_gram118_run0 :=
  box27034_11_gram118_run0_eq

def box27034_11_gram118 : Tree 12 := .close 18 0x914091309310904390629341903192649143906293414296936492649164426063406140
private theorem box27034_11_gram118_checked : box27034_11_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram118_run (by decide +kernel)

def box27034_11_gram116 : Tree 12 := .split 8 0x60b2b26060b2b26060b2b26060b2b260 4 6 (-48336613357175) box27034_11_gram117 box27034_11_gram118
private theorem box27034_11_gram116_checked : box27034_11_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram112_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram116_run box27034_11_gram116_left_eq box27034_11_gram116_right_eq box27034_11_gram117_checked box27034_11_gram118_checked

def box27034_11_gram112 : Tree 12 := .split 0 0x0 0 11 (-49093751607857) box27034_11_gram113 box27034_11_gram116
private theorem box27034_11_gram112_checked : box27034_11_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram104_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram112_run box27034_11_gram112_left_eq box27034_11_gram112_right_eq box27034_11_gram113_checked box27034_11_gram116_checked

def box27034_11_gram104 : Tree 12 := .split 8 0x4231423021306310321060b261b021b0 4 6 (-71177256309251) box27034_11_gram105 box27034_11_gram112
private theorem box27034_11_gram104_checked : box27034_11_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram103_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram104_run box27034_11_gram104_left_eq box27034_11_gram104_right_eq box27034_11_gram105_checked box27034_11_gram112_checked

private def box27034_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram103_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410))).map Grid.toRows)
private def box27034_11_gram119_run0 : Option (Grid 12) := box27034_11_gram119_run0Rows.map Grid.ofRows
private theorem box27034_11_gram119_run0_eq : (box27034_11_gram103_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410)) = box27034_11_gram119_run0 := by decide +kernel

private theorem box27034_11_gram119_run : box27034_11_gram103_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410) = box27034_11_gram119_run0 :=
  box27034_11_gram119_run0_eq

private def box27034_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram119_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram119_left : Option (Grid 12) := box27034_11_gram119_leftRows.map Grid.ofRows
private theorem box27034_11_gram119_left_eq : splitChild? row27034Orientation.signs box27034_11_gram119_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram119_left := by decide +kernel

private def box27034_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram119_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram119_right : Option (Grid 12) := box27034_11_gram119_rightRows.map Grid.ofRows
private theorem box27034_11_gram119_right_eq : splitChild? row27034Orientation.signs box27034_11_gram119_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram119_right := by decide +kernel

private def box27034_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram119_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_11_gram120_run0 : Option (Grid 12) := box27034_11_gram120_run0Rows.map Grid.ofRows
private theorem box27034_11_gram120_run0_eq : (box27034_11_gram119_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_11_gram120_run0 := by decide +kernel

private theorem box27034_11_gram120_run : box27034_11_gram119_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_11_gram120_run0 :=
  box27034_11_gram120_run0_eq

private def box27034_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram120_run0 0 0 0 6 (123791839777661) false).map Grid.toRows)
private def box27034_11_gram120_left : Option (Grid 12) := box27034_11_gram120_leftRows.map Grid.ofRows
private theorem box27034_11_gram120_left_eq : splitChild? row27034Orientation.signs box27034_11_gram120_run0 0 0 0 6 (123791839777661) false = box27034_11_gram120_left := by decide +kernel

private def box27034_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram120_run0 0 0 0 6 (123791839777661) true).map Grid.toRows)
private def box27034_11_gram120_right : Option (Grid 12) := box27034_11_gram120_rightRows.map Grid.ofRows
private theorem box27034_11_gram120_right_eq : splitChild? row27034Orientation.signs box27034_11_gram120_run0 0 0 0 6 (123791839777661) true = box27034_11_gram120_right := by decide +kernel

private def box27034_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram120_left.bind (run row27034Orientation.signs 3 0x936463406310))).map Grid.toRows)
private def box27034_11_gram121_run0 : Option (Grid 12) := box27034_11_gram121_run0Rows.map Grid.ofRows
private theorem box27034_11_gram121_run0_eq : (box27034_11_gram120_left.bind (run row27034Orientation.signs 3 0x936463406310)) = box27034_11_gram121_run0 := by decide +kernel

private theorem box27034_11_gram121_run : box27034_11_gram120_left.bind (run row27034Orientation.signs 3 0x936463406310) = box27034_11_gram121_run0 :=
  box27034_11_gram121_run0_eq

private def box27034_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram121_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram121_left : Option (Grid 12) := box27034_11_gram121_leftRows.map Grid.ofRows
private theorem box27034_11_gram121_left_eq : splitChild? row27034Orientation.signs box27034_11_gram121_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram121_left := by decide +kernel

private def box27034_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram121_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram121_right : Option (Grid 12) := box27034_11_gram121_rightRows.map Grid.ofRows
private theorem box27034_11_gram121_right_eq : splitChild? row27034Orientation.signs box27034_11_gram121_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram121_right := by decide +kernel

private def box27034_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram121_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram122_run0 : Option (Grid 12) := box27034_11_gram122_run0Rows.map Grid.ofRows
private theorem box27034_11_gram122_run0_eq : (box27034_11_gram121_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram122_run0 := by decide +kernel

private theorem box27034_11_gram122_run : box27034_11_gram121_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram122_run0 :=
  box27034_11_gram122_run0_eq

private def box27034_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram122_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram122_left : Option (Grid 12) := box27034_11_gram122_leftRows.map Grid.ofRows
private theorem box27034_11_gram122_left_eq : splitChild? row27034Orientation.signs box27034_11_gram122_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram122_left := by decide +kernel

private def box27034_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram122_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram122_right : Option (Grid 12) := box27034_11_gram122_rightRows.map Grid.ofRows
private theorem box27034_11_gram122_right_eq : splitChild? row27034Orientation.signs box27034_11_gram122_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram122_right := by decide +kernel

private def box27034_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram122_left.bind (run row27034Orientation.signs 13 0x906490b390629031b34092b690b6b96493649164b46063406140))).map Grid.toRows)
private def box27034_11_gram123_run0 : Option (Grid 12) := box27034_11_gram123_run0Rows.map Grid.ofRows
private theorem box27034_11_gram123_run0_eq : (box27034_11_gram122_left.bind (run row27034Orientation.signs 13 0x906490b390629031b34092b690b6b96493649164b46063406140)) = box27034_11_gram123_run0 := by decide +kernel

private theorem box27034_11_gram123_run : box27034_11_gram122_left.bind (run row27034Orientation.signs 13 0x906490b390629031b34092b690b6b96493649164b46063406140) = box27034_11_gram123_run0 :=
  box27034_11_gram123_run0_eq

def box27034_11_gram123 : Tree 12 := .close 13 0x906490b390629031b34092b690b6b96493649164b46063406140
private theorem box27034_11_gram123_checked : box27034_11_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram122_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram123_run (by decide +kernel)

private def box27034_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram122_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_11_gram124_run0 : Option (Grid 12) := box27034_11_gram124_run0Rows.map Grid.ofRows
private theorem box27034_11_gram124_run0_eq : (box27034_11_gram122_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_11_gram124_run0 := by decide +kernel

private theorem box27034_11_gram124_run : box27034_11_gram122_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_11_gram124_run0 :=
  box27034_11_gram124_run0_eq

def box27034_11_gram124 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_11_gram124_checked : box27034_11_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram122_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram124_run (by decide +kernel)

def box27034_11_gram122 : Tree 12 := .split 1 0xb260 4 6 (-94017899261327) box27034_11_gram123 box27034_11_gram124
private theorem box27034_11_gram122_checked : box27034_11_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram121_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram122_run box27034_11_gram122_left_eq box27034_11_gram122_right_eq box27034_11_gram123_checked box27034_11_gram124_checked

private def box27034_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram121_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260))).map Grid.toRows)
private def box27034_11_gram125_run0 : Option (Grid 12) := box27034_11_gram125_run0Rows.map Grid.ofRows
private theorem box27034_11_gram125_run0_eq : (box27034_11_gram121_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260)) = box27034_11_gram125_run0 := by decide +kernel

private theorem box27034_11_gram125_run : box27034_11_gram121_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96342b032b0b340b460b260) = box27034_11_gram125_run0 :=
  box27034_11_gram125_run0_eq

def box27034_11_gram125 : Tree 12 := .close 9 0x6420429692b3b96342b032b0b340b460b260
private theorem box27034_11_gram125_checked : box27034_11_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram121_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram125_run (by decide +kernel)

def box27034_11_gram121 : Tree 12 := .split 3 0x936463406310 0 11 (-2309230584300) box27034_11_gram122 box27034_11_gram125
private theorem box27034_11_gram121_checked : box27034_11_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram121_run box27034_11_gram121_left_eq box27034_11_gram121_right_eq box27034_11_gram122_checked box27034_11_gram125_checked

private def box27034_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram120_right.bind (run row27034Orientation.signs 1 0x61b0))).map Grid.toRows)
private def box27034_11_gram126_run0 : Option (Grid 12) := box27034_11_gram126_run0Rows.map Grid.ofRows
private theorem box27034_11_gram126_run0_eq : (box27034_11_gram120_right.bind (run row27034Orientation.signs 1 0x61b0)) = box27034_11_gram126_run0 := by decide +kernel

private theorem box27034_11_gram126_run : box27034_11_gram120_right.bind (run row27034Orientation.signs 1 0x61b0) = box27034_11_gram126_run0 :=
  box27034_11_gram126_run0_eq

private def box27034_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram126_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram126_left : Option (Grid 12) := box27034_11_gram126_leftRows.map Grid.ofRows
private theorem box27034_11_gram126_left_eq : splitChild? row27034Orientation.signs box27034_11_gram126_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram126_left := by decide +kernel

private def box27034_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram126_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram126_right : Option (Grid 12) := box27034_11_gram126_rightRows.map Grid.ofRows
private theorem box27034_11_gram126_right_eq : splitChild? row27034Orientation.signs box27034_11_gram126_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram126_right := by decide +kernel

private def box27034_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram126_left.bind (run row27034Orientation.signs 32 0xb094b964906490626042923132b02160b3406140b420642042969264916342b0b460b26042969364926460b242b04296631092b6b964b460b260614060b2b26060b2b260))).map Grid.toRows)
private def box27034_11_gram127_run0 : Option (Grid 12) := box27034_11_gram127_run0Rows.map Grid.ofRows
private theorem box27034_11_gram127_run0_eq : (box27034_11_gram126_left.bind (run row27034Orientation.signs 32 0xb094b964906490626042923132b02160b3406140b420642042969264916342b0b460b26042969364926460b242b04296631092b6b964b460b260614060b2b26060b2b260)) = box27034_11_gram127_run0 := by decide +kernel

private def box27034_11_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram127_run0.bind (run row27034Orientation.signs 2 0xb094b964))).map Grid.toRows)
private def box27034_11_gram127_run32 : Option (Grid 12) := box27034_11_gram127_run32Rows.map Grid.ofRows
private theorem box27034_11_gram127_run32_eq : (box27034_11_gram127_run0.bind (run row27034Orientation.signs 2 0xb094b964)) = box27034_11_gram127_run32 := by decide +kernel

private theorem box27034_11_gram127_run : box27034_11_gram126_left.bind (run row27034Orientation.signs 34 0xb094b964906490626042923132b02160b3406140b420642042969264916342b0b460b26042969364926460b242b04296631092b6b964b460b260614060b2b26060b2b260) = box27034_11_gram127_run32 :=
  run_from_eq row27034Orientation.signs 32 2 0xb094b964906490626042923132b02160b3406140b420642042969264916342b0b460b26042969364926460b242b04296631092b6b964b460b260614060b2b26060b2b260 box27034_11_gram127_run0_eq (box27034_11_gram127_run32_eq)

def box27034_11_gram127 : Tree 12 := .close 34 0xb094b964906490626042923132b02160b3406140b420642042969264916342b0b460b26042969364926460b242b04296631092b6b964b460b260614060b2b26060b2b260
private theorem box27034_11_gram127_checked : box27034_11_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram126_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram127_run (by decide +kernel)

private def box27034_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram126_right.bind (run row27034Orientation.signs 3 0xb26060b2b260))).map Grid.toRows)
private def box27034_11_gram128_run0 : Option (Grid 12) := box27034_11_gram128_run0Rows.map Grid.ofRows
private theorem box27034_11_gram128_run0_eq : (box27034_11_gram126_right.bind (run row27034Orientation.signs 3 0xb26060b2b260)) = box27034_11_gram128_run0 := by decide +kernel

private theorem box27034_11_gram128_run : box27034_11_gram126_right.bind (run row27034Orientation.signs 3 0xb26060b2b260) = box27034_11_gram128_run0 :=
  box27034_11_gram128_run0_eq

private def box27034_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram128_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram128_left : Option (Grid 12) := box27034_11_gram128_leftRows.map Grid.ofRows
private theorem box27034_11_gram128_left_eq : splitChild? row27034Orientation.signs box27034_11_gram128_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram128_left := by decide +kernel

private def box27034_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram128_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram128_right : Option (Grid 12) := box27034_11_gram128_rightRows.map Grid.ofRows
private theorem box27034_11_gram128_right_eq : splitChild? row27034Orientation.signs box27034_11_gram128_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram128_right := by decide +kernel

private def box27034_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram128_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_11_gram129_run0 : Option (Grid 12) := box27034_11_gram129_run0Rows.map Grid.ofRows
private theorem box27034_11_gram129_run0_eq : (box27034_11_gram128_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_11_gram129_run0 := by decide +kernel

private theorem box27034_11_gram129_run : box27034_11_gram128_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_11_gram129_run0 :=
  box27034_11_gram129_run0_eq

def box27034_11_gram129 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_11_gram129_checked : box27034_11_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram128_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram129_run (by decide +kernel)

private def box27034_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram128_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_11_gram130_run0 : Option (Grid 12) := box27034_11_gram130_run0Rows.map Grid.ofRows
private theorem box27034_11_gram130_run0_eq : (box27034_11_gram128_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_11_gram130_run0 := by decide +kernel

private theorem box27034_11_gram130_run : box27034_11_gram128_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_11_gram130_run0 :=
  box27034_11_gram130_run0_eq

def box27034_11_gram130 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_11_gram130_checked : box27034_11_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram128_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram130_run (by decide +kernel)

def box27034_11_gram128 : Tree 12 := .split 3 0xb26060b2b260 4 6 (-94017899261327) box27034_11_gram129 box27034_11_gram130
private theorem box27034_11_gram128_checked : box27034_11_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram126_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram128_run box27034_11_gram128_left_eq box27034_11_gram128_right_eq box27034_11_gram129_checked box27034_11_gram130_checked

def box27034_11_gram126 : Tree 12 := .split 1 0x61b0 0 11 (-2309230584300) box27034_11_gram127 box27034_11_gram128
private theorem box27034_11_gram126_checked : box27034_11_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram126_run box27034_11_gram126_left_eq box27034_11_gram126_right_eq box27034_11_gram127_checked box27034_11_gram128_checked

def box27034_11_gram120 : Tree 12 := .split 1 0x6140 0 6 (123791839777661) box27034_11_gram121 box27034_11_gram126
private theorem box27034_11_gram120_checked : box27034_11_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram119_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram120_run box27034_11_gram120_left_eq box27034_11_gram120_right_eq box27034_11_gram121_checked box27034_11_gram126_checked

private def box27034_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram119_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_11_gram131_run0 : Option (Grid 12) := box27034_11_gram131_run0Rows.map Grid.ofRows
private theorem box27034_11_gram131_run0_eq : (box27034_11_gram119_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_11_gram131_run0 := by decide +kernel

private theorem box27034_11_gram131_run : box27034_11_gram119_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_11_gram131_run0 :=
  box27034_11_gram131_run0_eq

private def box27034_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram131_run0 0 0 0 6 (123791839777661) false).map Grid.toRows)
private def box27034_11_gram131_left : Option (Grid 12) := box27034_11_gram131_leftRows.map Grid.ofRows
private theorem box27034_11_gram131_left_eq : splitChild? row27034Orientation.signs box27034_11_gram131_run0 0 0 0 6 (123791839777661) false = box27034_11_gram131_left := by decide +kernel

private def box27034_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram131_run0 0 0 0 6 (123791839777661) true).map Grid.toRows)
private def box27034_11_gram131_right : Option (Grid 12) := box27034_11_gram131_rightRows.map Grid.ofRows
private theorem box27034_11_gram131_right_eq : splitChild? row27034Orientation.signs box27034_11_gram131_run0 0 0 0 6 (123791839777661) true = box27034_11_gram131_right := by decide +kernel

private def box27034_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram131_left.bind (run row27034Orientation.signs 32 0x3194935095409564906495415341504164b054b0b450504154b0b4506540b451504154b05460506165b065409062506165b0b1409264506165b0b46042604230b410321050b1b16021606140614363406310))).map Grid.toRows)
private def box27034_11_gram132_run0 : Option (Grid 12) := box27034_11_gram132_run0Rows.map Grid.ofRows
private theorem box27034_11_gram132_run0_eq : (box27034_11_gram131_left.bind (run row27034Orientation.signs 32 0x3194935095409564906495415341504164b054b0b450504154b0b4506540b451504154b05460506165b065409062506165b0b1409264506165b0b46042604230b410321050b1b16021606140614363406310)) = box27034_11_gram132_run0 := by decide +kernel

private def box27034_11_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram132_run0.bind (run row27034Orientation.signs 9 0x3194935095409564906495415341504164b0))).map Grid.toRows)
private def box27034_11_gram132_run32 : Option (Grid 12) := box27034_11_gram132_run32Rows.map Grid.ofRows
private theorem box27034_11_gram132_run32_eq : (box27034_11_gram132_run0.bind (run row27034Orientation.signs 9 0x3194935095409564906495415341504164b0)) = box27034_11_gram132_run32 := by decide +kernel

private theorem box27034_11_gram132_run : box27034_11_gram131_left.bind (run row27034Orientation.signs 41 0x3194935095409564906495415341504164b054b0b450504154b0b4506540b451504154b05460506165b065409062506165b0b1409264506165b0b46042604230b410321050b1b16021606140614363406310) = box27034_11_gram132_run32 :=
  run_from_eq row27034Orientation.signs 32 9 0x3194935095409564906495415341504164b054b0b450504154b0b4506540b451504154b05460506165b065409062506165b0b1409264506165b0b46042604230b410321050b1b16021606140614363406310 box27034_11_gram132_run0_eq (box27034_11_gram132_run32_eq)

def box27034_11_gram132 : Tree 12 := .close 41 0x3194935095409564906495415341504164b054b0b450504154b0b4506540b451504154b05460506165b065409062506165b0b1409264506165b0b46042604230b410321050b1b16021606140614363406310
private theorem box27034_11_gram132_checked : box27034_11_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram131_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram132_run (by decide +kernel)

private def box27034_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram131_right.bind (run row27034Orientation.signs 7 0x42102160614061436340631061b0))).map Grid.toRows)
private def box27034_11_gram133_run0 : Option (Grid 12) := box27034_11_gram133_run0Rows.map Grid.ofRows
private theorem box27034_11_gram133_run0_eq : (box27034_11_gram131_right.bind (run row27034Orientation.signs 7 0x42102160614061436340631061b0)) = box27034_11_gram133_run0 := by decide +kernel

private theorem box27034_11_gram133_run : box27034_11_gram131_right.bind (run row27034Orientation.signs 7 0x42102160614061436340631061b0) = box27034_11_gram133_run0 :=
  box27034_11_gram133_run0_eq

private def box27034_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram133_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram133_left : Option (Grid 12) := box27034_11_gram133_leftRows.map Grid.ofRows
private theorem box27034_11_gram133_left_eq : splitChild? row27034Orientation.signs box27034_11_gram133_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram133_left := by decide +kernel

private def box27034_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram133_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram133_right : Option (Grid 12) := box27034_11_gram133_rightRows.map Grid.ofRows
private theorem box27034_11_gram133_right_eq : splitChild? row27034Orientation.signs box27034_11_gram133_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram133_right := by decide +kernel

private def box27034_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram133_left.bind (run row27034Orientation.signs 32 0x93419340914090439362903192b032b0b960b350b34093415041903154b09143936290629341504154b0926491439362504154b032b0b460b2604260b3406340b96493649264546360b25061b460b26042606340614060b242b0b460b260b410))).map Grid.toRows)
private def box27034_11_gram134_run0 : Option (Grid 12) := box27034_11_gram134_run0Rows.map Grid.ofRows
private theorem box27034_11_gram134_run0_eq : (box27034_11_gram133_left.bind (run row27034Orientation.signs 32 0x93419340914090439362903192b032b0b960b350b34093415041903154b09143936290629341504154b0926491439362504154b032b0b460b2604260b3406340b96493649264546360b25061b460b26042606340614060b242b0b460b260b410)) = box27034_11_gram134_run0 := by decide +kernel

private def box27034_11_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram134_run0.bind (run row27034Orientation.signs 16 0x93419340914090439362903192b032b0b960b350b34093415041903154b09143))).map Grid.toRows)
private def box27034_11_gram134_run32 : Option (Grid 12) := box27034_11_gram134_run32Rows.map Grid.ofRows
private theorem box27034_11_gram134_run32_eq : (box27034_11_gram134_run0.bind (run row27034Orientation.signs 16 0x93419340914090439362903192b032b0b960b350b34093415041903154b09143)) = box27034_11_gram134_run32 := by decide +kernel

private theorem box27034_11_gram134_run : box27034_11_gram133_left.bind (run row27034Orientation.signs 48 0x93419340914090439362903192b032b0b960b350b34093415041903154b09143936290629341504154b0926491439362504154b032b0b460b2604260b3406340b96493649264546360b25061b460b26042606340614060b242b0b460b260b410) = box27034_11_gram134_run32 :=
  run_from_eq row27034Orientation.signs 32 16 0x93419340914090439362903192b032b0b960b350b34093415041903154b09143936290629341504154b0926491439362504154b032b0b460b2604260b3406340b96493649264546360b25061b460b26042606340614060b242b0b460b260b410 box27034_11_gram134_run0_eq (box27034_11_gram134_run32_eq)

def box27034_11_gram134 : Tree 12 := .close 48 0x93419340914090439362903192b032b0b960b350b34093415041903154b09143936290629341504154b0926491439362504154b032b0b460b2604260b3406340b96493649264546360b25061b460b26042606340614060b242b0b460b260b410
private theorem box27034_11_gram134_checked : box27034_11_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram133_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram134_run (by decide +kernel)

private def box27034_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram133_right.bind (run row27034Orientation.signs 32 0x319493509540906295415341504195b054b0b450b94092649062504154b042b0b4509264504154b0b460b2604260b410546360b250b142b0b260b160b430b130))).map Grid.toRows)
private def box27034_11_gram135_run0 : Option (Grid 12) := box27034_11_gram135_run0Rows.map Grid.ofRows
private theorem box27034_11_gram135_run0_eq : (box27034_11_gram133_right.bind (run row27034Orientation.signs 32 0x319493509540906295415341504195b054b0b450b94092649062504154b042b0b4509264504154b0b460b2604260b410546360b250b142b0b260b160b430b130)) = box27034_11_gram135_run0 := by decide +kernel

private theorem box27034_11_gram135_run : box27034_11_gram133_right.bind (run row27034Orientation.signs 32 0x319493509540906295415341504195b054b0b450b94092649062504154b042b0b4509264504154b0b460b2604260b410546360b250b142b0b260b160b430b130) = box27034_11_gram135_run0 :=
  box27034_11_gram135_run0_eq

def box27034_11_gram135 : Tree 12 := .close 32 0x319493509540906295415341504195b054b0b450b94092649062504154b042b0b4509264504154b0b460b2604260b410546360b250b142b0b260b160b430b130
private theorem box27034_11_gram135_checked : box27034_11_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram133_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram135_run (by decide +kernel)

def box27034_11_gram133 : Tree 12 := .split 7 0x42102160614061436340631061b0 0 11 (-2309230584300) box27034_11_gram134 box27034_11_gram135
private theorem box27034_11_gram133_checked : box27034_11_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram131_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram133_run box27034_11_gram133_left_eq box27034_11_gram133_right_eq box27034_11_gram134_checked box27034_11_gram135_checked

def box27034_11_gram131 : Tree 12 := .split 1 0x4296 0 6 (123791839777661) box27034_11_gram132 box27034_11_gram133
private theorem box27034_11_gram131_checked : box27034_11_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram119_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram131_run box27034_11_gram131_left_eq box27034_11_gram131_right_eq box27034_11_gram132_checked box27034_11_gram133_checked

def box27034_11_gram119 : Tree 12 := .split 4 0x60b261b0b430b410 4 6 (-71177256309251) box27034_11_gram120 box27034_11_gram131
private theorem box27034_11_gram119_checked : box27034_11_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram103_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram119_run box27034_11_gram119_left_eq box27034_11_gram119_right_eq box27034_11_gram120_checked box27034_11_gram131_checked

def box27034_11_gram103 : Tree 12 := .split 0 0x0 0 11 (-25701491096078) box27034_11_gram104 box27034_11_gram119
private theorem box27034_11_gram103_checked : box27034_11_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram103_run box27034_11_gram103_left_eq box27034_11_gram103_right_eq box27034_11_gram104_checked box27034_11_gram119_checked

def box27034_11_gram83 : Tree 12 := .split 0 0x0 0 6 (91422947176586) box27034_11_gram84 box27034_11_gram103
theorem box27034_11_gram83_checked : box27034_11_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram83_run box27034_11_gram83_left_eq box27034_11_gram83_right_eq box27034_11_gram84_checked box27034_11_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
