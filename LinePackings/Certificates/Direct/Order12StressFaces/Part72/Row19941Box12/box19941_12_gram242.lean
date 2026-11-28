module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram0_right.bind (run row19941Orientation.signs 25 0x3210725361532153603265718230213063206120321061532153605275326032502121303210215332102153b35121303210))).map Grid.toRows)
private def box19941_12_gram242_run0 : Option (Grid 12) := box19941_12_gram242_run0Rows.map Grid.ofRows
private theorem box19941_12_gram242_run0_eq : (box19941_12_gram0_right.bind (run row19941Orientation.signs 25 0x3210725361532153603265718230213063206120321061532153605275326032502121303210215332102153b35121303210)) = box19941_12_gram242_run0 := by decide +kernel

private theorem box19941_12_gram242_run : box19941_12_gram0_right.bind (run row19941Orientation.signs 25 0x3210725361532153603265718230213063206120321061532153605275326032502121303210215332102153b35121303210) = box19941_12_gram242_run0 :=
  box19941_12_gram242_run0_eq

private def box19941_12_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram242_run0 0 0 4 11 (113126662309777) false).map Grid.toRows)
private def box19941_12_gram242_left : Option (Grid 12) := box19941_12_gram242_leftRows.map Grid.ofRows
private theorem box19941_12_gram242_left_eq : splitChild? row19941Orientation.signs box19941_12_gram242_run0 0 0 4 11 (113126662309777) false = box19941_12_gram242_left := by decide +kernel

private def box19941_12_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram242_run0 0 0 4 11 (113126662309777) true).map Grid.toRows)
private def box19941_12_gram242_right : Option (Grid 12) := box19941_12_gram242_rightRows.map Grid.ofRows
private theorem box19941_12_gram242_right_eq : splitChild? row19941Orientation.signs box19941_12_gram242_run0 0 0 4 11 (113126662309777) true = box19941_12_gram242_right := by decide +kernel

private theorem box19941_12_gram243_run : box19941_12_gram242_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram242_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram242_left

private def box19941_12_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram242_left 0 0 3 11 (-80958479558823) false).map Grid.toRows)
private def box19941_12_gram243_left : Option (Grid 12) := box19941_12_gram243_leftRows.map Grid.ofRows
private theorem box19941_12_gram243_left_eq : splitChild? row19941Orientation.signs box19941_12_gram242_left 0 0 3 11 (-80958479558823) false = box19941_12_gram243_left := by decide +kernel

private def box19941_12_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram242_left 0 0 3 11 (-80958479558823) true).map Grid.toRows)
private def box19941_12_gram243_right : Option (Grid 12) := box19941_12_gram243_rightRows.map Grid.ofRows
private theorem box19941_12_gram243_right_eq : splitChild? row19941Orientation.signs box19941_12_gram242_left 0 0 3 11 (-80958479558823) true = box19941_12_gram243_right := by decide +kernel

private theorem box19941_12_gram244_run : box19941_12_gram243_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram243_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram243_left

private def box19941_12_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram243_left 0 0 4 11 (66595385197877) false).map Grid.toRows)
private def box19941_12_gram244_left : Option (Grid 12) := box19941_12_gram244_leftRows.map Grid.ofRows
private theorem box19941_12_gram244_left_eq : splitChild? row19941Orientation.signs box19941_12_gram243_left 0 0 4 11 (66595385197877) false = box19941_12_gram244_left := by decide +kernel

private def box19941_12_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram243_left 0 0 4 11 (66595385197877) true).map Grid.toRows)
private def box19941_12_gram244_right : Option (Grid 12) := box19941_12_gram244_rightRows.map Grid.ofRows
private theorem box19941_12_gram244_right_eq : splitChild? row19941Orientation.signs box19941_12_gram243_left 0 0 4 11 (66595385197877) true = box19941_12_gram244_right := by decide +kernel

private def box19941_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram244_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_12_gram245_run0 : Option (Grid 12) := box19941_12_gram245_run0Rows.map Grid.ofRows
private theorem box19941_12_gram245_run0_eq : (box19941_12_gram244_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_12_gram245_run0 := by decide +kernel

private theorem box19941_12_gram245_run : box19941_12_gram244_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_12_gram245_run0 :=
  box19941_12_gram245_run0_eq

private def box19941_12_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram245_run0 0 0 1 11 (147687748805373) false).map Grid.toRows)
private def box19941_12_gram245_left : Option (Grid 12) := box19941_12_gram245_leftRows.map Grid.ofRows
private theorem box19941_12_gram245_left_eq : splitChild? row19941Orientation.signs box19941_12_gram245_run0 0 0 1 11 (147687748805373) false = box19941_12_gram245_left := by decide +kernel

private def box19941_12_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram245_run0 0 0 1 11 (147687748805373) true).map Grid.toRows)
private def box19941_12_gram245_right : Option (Grid 12) := box19941_12_gram245_rightRows.map Grid.ofRows
private theorem box19941_12_gram245_right_eq : splitChild? row19941Orientation.signs box19941_12_gram245_run0 0 0 1 11 (147687748805373) true = box19941_12_gram245_right := by decide +kernel

private def box19941_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram245_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b143b1b251b051b731))).map Grid.toRows)
private def box19941_12_gram246_run0 : Option (Grid 12) := box19941_12_gram246_run0Rows.map Grid.ofRows
private theorem box19941_12_gram246_run0_eq : (box19941_12_gram245_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b143b1b251b051b731)) = box19941_12_gram246_run0 := by decide +kernel

private theorem box19941_12_gram246_run : box19941_12_gram245_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b143b1b251b051b731) = box19941_12_gram246_run0 :=
  box19941_12_gram246_run0_eq

private def box19941_12_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram246_run0 0 0 3 11 (-105427167039837) false).map Grid.toRows)
private def box19941_12_gram246_left : Option (Grid 12) := box19941_12_gram246_leftRows.map Grid.ofRows
private theorem box19941_12_gram246_left_eq : splitChild? row19941Orientation.signs box19941_12_gram246_run0 0 0 3 11 (-105427167039837) false = box19941_12_gram246_left := by decide +kernel

private def box19941_12_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram246_run0 0 0 3 11 (-105427167039837) true).map Grid.toRows)
private def box19941_12_gram246_right : Option (Grid 12) := box19941_12_gram246_rightRows.map Grid.ofRows
private theorem box19941_12_gram246_right_eq : splitChild? row19941Orientation.signs box19941_12_gram246_run0 0 0 3 11 (-105427167039837) true = box19941_12_gram246_right := by decide +kernel

private def box19941_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram246_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram247_run0 : Option (Grid 12) := box19941_12_gram247_run0Rows.map Grid.ofRows
private theorem box19941_12_gram247_run0_eq : (box19941_12_gram246_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram247_run0 := by decide +kernel

private theorem box19941_12_gram247_run : box19941_12_gram246_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram247_run0 :=
  box19941_12_gram247_run0_eq

def box19941_12_gram247 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram247_checked : box19941_12_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram246_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram247_run (by decide +kernel)

private def box19941_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram246_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253))).map Grid.toRows)
private def box19941_12_gram248_run0 : Option (Grid 12) := box19941_12_gram248_run0Rows.map Grid.ofRows
private theorem box19941_12_gram248_run0_eq : (box19941_12_gram246_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253)) = box19941_12_gram248_run0 := by decide +kernel

private theorem box19941_12_gram248_run : box19941_12_gram246_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253) = box19941_12_gram248_run0 :=
  box19941_12_gram248_run0_eq

private def box19941_12_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram248_run0 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram248_left : Option (Grid 12) := box19941_12_gram248_leftRows.map Grid.ofRows
private theorem box19941_12_gram248_left_eq : splitChild? row19941Orientation.signs box19941_12_gram248_run0 0 0 4 11 (43329746641927) false = box19941_12_gram248_left := by decide +kernel

private def box19941_12_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram248_run0 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram248_right : Option (Grid 12) := box19941_12_gram248_rightRows.map Grid.ofRows
private theorem box19941_12_gram248_right_eq : splitChild? row19941Orientation.signs box19941_12_gram248_run0 0 0 4 11 (43329746641927) true = box19941_12_gram248_right := by decide +kernel

private def box19941_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram248_left.bind (run row19941Orientation.signs 2 0xa531a1b4))).map Grid.toRows)
private def box19941_12_gram249_run0 : Option (Grid 12) := box19941_12_gram249_run0Rows.map Grid.ofRows
private theorem box19941_12_gram249_run0_eq : (box19941_12_gram248_left.bind (run row19941Orientation.signs 2 0xa531a1b4)) = box19941_12_gram249_run0 := by decide +kernel

private theorem box19941_12_gram249_run : box19941_12_gram248_left.bind (run row19941Orientation.signs 2 0xa531a1b4) = box19941_12_gram249_run0 :=
  box19941_12_gram249_run0_eq

def box19941_12_gram249 : Tree 12 := .close 2 0xa531a1b4
private theorem box19941_12_gram249_checked : box19941_12_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram248_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram249_run (by decide +kernel)

private def box19941_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram248_right.bind (run row19941Orientation.signs 9 0x65326320605250b4b041403174ba43ba54b1))).map Grid.toRows)
private def box19941_12_gram250_run0 : Option (Grid 12) := box19941_12_gram250_run0Rows.map Grid.ofRows
private theorem box19941_12_gram250_run0_eq : (box19941_12_gram248_right.bind (run row19941Orientation.signs 9 0x65326320605250b4b041403174ba43ba54b1)) = box19941_12_gram250_run0 := by decide +kernel

private theorem box19941_12_gram250_run : box19941_12_gram248_right.bind (run row19941Orientation.signs 9 0x65326320605250b4b041403174ba43ba54b1) = box19941_12_gram250_run0 :=
  box19941_12_gram250_run0_eq

private def box19941_12_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram250_run0 0 0 1 11 (130407205557575) false).map Grid.toRows)
private def box19941_12_gram250_left : Option (Grid 12) := box19941_12_gram250_leftRows.map Grid.ofRows
private theorem box19941_12_gram250_left_eq : splitChild? row19941Orientation.signs box19941_12_gram250_run0 0 0 1 11 (130407205557575) false = box19941_12_gram250_left := by decide +kernel

private def box19941_12_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram250_run0 0 0 1 11 (130407205557575) true).map Grid.toRows)
private def box19941_12_gram250_right : Option (Grid 12) := box19941_12_gram250_rightRows.map Grid.ofRows
private theorem box19941_12_gram250_right_eq : splitChild? row19941Orientation.signs box19941_12_gram250_run0 0 0 1 11 (130407205557575) true = box19941_12_gram250_right := by decide +kernel

private def box19941_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram250_left.bind (run row19941Orientation.signs 32 0xa36263b060b3b632b6a7a6756375a6536532637565326375653263756532637575b4b7547453a2536532a341632075b4b754745360524351a5b475b450b454b1b051))).map Grid.toRows)
private def box19941_12_gram251_run0 : Option (Grid 12) := box19941_12_gram251_run0Rows.map Grid.ofRows
private theorem box19941_12_gram251_run0_eq : (box19941_12_gram250_left.bind (run row19941Orientation.signs 32 0xa36263b060b3b632b6a7a6756375a6536532637565326375653263756532637575b4b7547453a2536532a341632075b4b754745360524351a5b475b450b454b1b051)) = box19941_12_gram251_run0 := by decide +kernel

private def box19941_12_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram251_run0.bind (run row19941Orientation.signs 1 0xa362))).map Grid.toRows)
private def box19941_12_gram251_run32 : Option (Grid 12) := box19941_12_gram251_run32Rows.map Grid.ofRows
private theorem box19941_12_gram251_run32_eq : (box19941_12_gram251_run0.bind (run row19941Orientation.signs 1 0xa362)) = box19941_12_gram251_run32 := by decide +kernel

private theorem box19941_12_gram251_run : box19941_12_gram250_left.bind (run row19941Orientation.signs 33 0xa36263b060b3b632b6a7a6756375a6536532637565326375653263756532637575b4b7547453a2536532a341632075b4b754745360524351a5b475b450b454b1b051) = box19941_12_gram251_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa36263b060b3b632b6a7a6756375a6536532637565326375653263756532637575b4b7547453a2536532a341632075b4b754745360524351a5b475b450b454b1b051 box19941_12_gram251_run0_eq (box19941_12_gram251_run32_eq)

def box19941_12_gram251 : Tree 12 := .close 33 0xa36263b060b3b632b6a7a6756375a6536532637565326375653263756532637575b4b7547453a2536532a341632075b4b754745360524351a5b475b450b454b1b051
private theorem box19941_12_gram251_checked : box19941_12_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram250_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram251_run (by decide +kernel)

private def box19941_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram250_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram252_run0 : Option (Grid 12) := box19941_12_gram252_run0Rows.map Grid.ofRows
private theorem box19941_12_gram252_run0_eq : (box19941_12_gram250_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram252_run0 := by decide +kernel

private theorem box19941_12_gram252_run : box19941_12_gram250_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram252_run0 :=
  box19941_12_gram252_run0_eq

def box19941_12_gram252 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram252_checked : box19941_12_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram250_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram252_run (by decide +kernel)

def box19941_12_gram250 : Tree 12 := .split 9 0x65326320605250b4b041403174ba43ba54b1 1 11 (130407205557575) box19941_12_gram251 box19941_12_gram252
private theorem box19941_12_gram250_checked : box19941_12_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram248_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram250_run box19941_12_gram250_left_eq box19941_12_gram250_right_eq box19941_12_gram251_checked box19941_12_gram252_checked

def box19941_12_gram248 : Tree 12 := .split 4 0xa5b3a532a2b3b253 4 11 (43329746641927) box19941_12_gram249 box19941_12_gram250
private theorem box19941_12_gram248_checked : box19941_12_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram246_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram248_run box19941_12_gram248_left_eq box19941_12_gram248_right_eq box19941_12_gram249_checked box19941_12_gram250_checked

def box19941_12_gram246 : Tree 12 := .split 7 0xa341a2b5a5b143b1b251b051b731 3 11 (-105427167039837) box19941_12_gram247 box19941_12_gram248
private theorem box19941_12_gram246_checked : box19941_12_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram245_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram246_run box19941_12_gram246_left_eq box19941_12_gram246_right_eq box19941_12_gram247_checked box19941_12_gram248_checked

private def box19941_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram245_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram253_run0 : Option (Grid 12) := box19941_12_gram253_run0Rows.map Grid.ofRows
private theorem box19941_12_gram253_run0_eq : (box19941_12_gram245_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram253_run0 := by decide +kernel

private theorem box19941_12_gram253_run : box19941_12_gram245_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram253_run0 :=
  box19941_12_gram253_run0_eq

def box19941_12_gram253 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram253_checked : box19941_12_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram245_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram253_run (by decide +kernel)

def box19941_12_gram245 : Tree 12 := .split 1 0xa1b4 1 11 (147687748805373) box19941_12_gram246 box19941_12_gram253
private theorem box19941_12_gram245_checked : box19941_12_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram245_run box19941_12_gram245_left_eq box19941_12_gram245_right_eq box19941_12_gram246_checked box19941_12_gram253_checked

private def box19941_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram244_right.bind (run row19941Orientation.signs 2 0xb251b153))).map Grid.toRows)
private def box19941_12_gram254_run0 : Option (Grid 12) := box19941_12_gram254_run0Rows.map Grid.ofRows
private theorem box19941_12_gram254_run0_eq : (box19941_12_gram244_right.bind (run row19941Orientation.signs 2 0xb251b153)) = box19941_12_gram254_run0 := by decide +kernel

private theorem box19941_12_gram254_run : box19941_12_gram244_right.bind (run row19941Orientation.signs 2 0xb251b153) = box19941_12_gram254_run0 :=
  box19941_12_gram254_run0_eq

private def box19941_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram254_run0 0 0 1 11 (145955619114108) false).map Grid.toRows)
private def box19941_12_gram254_left : Option (Grid 12) := box19941_12_gram254_leftRows.map Grid.ofRows
private theorem box19941_12_gram254_left_eq : splitChild? row19941Orientation.signs box19941_12_gram254_run0 0 0 1 11 (145955619114108) false = box19941_12_gram254_left := by decide +kernel

private def box19941_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram254_run0 0 0 1 11 (145955619114108) true).map Grid.toRows)
private def box19941_12_gram254_right : Option (Grid 12) := box19941_12_gram254_rightRows.map Grid.ofRows
private theorem box19941_12_gram254_right_eq : splitChild? row19941Orientation.signs box19941_12_gram254_run0 0 0 1 11 (145955619114108) true = box19941_12_gram254_right := by decide +kernel

private def box19941_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram254_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_12_gram255_run0 : Option (Grid 12) := box19941_12_gram255_run0Rows.map Grid.ofRows
private theorem box19941_12_gram255_run0_eq : (box19941_12_gram254_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731)) = box19941_12_gram255_run0 := by decide +kernel

private theorem box19941_12_gram255_run : box19941_12_gram254_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731) = box19941_12_gram255_run0 :=
  box19941_12_gram255_run0_eq

private def box19941_12_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram255_run0 0 0 4 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram255_left : Option (Grid 12) := box19941_12_gram255_leftRows.map Grid.ofRows
private theorem box19941_12_gram255_left_eq : splitChild? row19941Orientation.signs box19941_12_gram255_run0 0 0 4 11 (89861023753827) false = box19941_12_gram255_left := by decide +kernel

private def box19941_12_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram255_run0 0 0 4 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram255_right : Option (Grid 12) := box19941_12_gram255_rightRows.map Grid.ofRows
private theorem box19941_12_gram255_right_eq : splitChild? row19941Orientation.signs box19941_12_gram255_run0 0 0 4 11 (89861023753827) true = box19941_12_gram255_right := by decide +kernel

private def box19941_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram255_left.bind (run row19941Orientation.signs 20 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474ba75b4b75475b470b454b1))).map Grid.toRows)
private def box19941_12_gram256_run0 : Option (Grid 12) := box19941_12_gram256_run0Rows.map Grid.ofRows
private theorem box19941_12_gram256_run0_eq : (box19941_12_gram255_left.bind (run row19941Orientation.signs 20 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474ba75b4b75475b470b454b1)) = box19941_12_gram256_run0 := by decide +kernel

private theorem box19941_12_gram256_run : box19941_12_gram255_left.bind (run row19941Orientation.signs 20 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474ba75b4b75475b470b454b1) = box19941_12_gram256_run0 :=
  box19941_12_gram256_run0_eq

private def box19941_12_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram256_run0 0 0 1 11 (129541140711942) false).map Grid.toRows)
private def box19941_12_gram256_left : Option (Grid 12) := box19941_12_gram256_leftRows.map Grid.ofRows
private theorem box19941_12_gram256_left_eq : splitChild? row19941Orientation.signs box19941_12_gram256_run0 0 0 1 11 (129541140711942) false = box19941_12_gram256_left := by decide +kernel

private def box19941_12_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram256_run0 0 0 1 11 (129541140711942) true).map Grid.toRows)
private def box19941_12_gram256_right : Option (Grid 12) := box19941_12_gram256_rightRows.map Grid.ofRows
private theorem box19941_12_gram256_right_eq : splitChild? row19941Orientation.signs box19941_12_gram256_run0 0 0 1 11 (129541140711942) true = box19941_12_gram256_right := by decide +kernel

private def box19941_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram256_left.bind (run row19941Orientation.signs 32 0x53626352321065a7637575b421535362a632653274ba65a7a276637575b4b754a653a25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341))).map Grid.toRows)
private def box19941_12_gram257_run0 : Option (Grid 12) := box19941_12_gram257_run0Rows.map Grid.ofRows
private theorem box19941_12_gram257_run0_eq : (box19941_12_gram256_left.bind (run row19941Orientation.signs 32 0x53626352321065a7637575b421535362a632653274ba65a7a276637575b4b754a653a25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341)) = box19941_12_gram257_run0 := by decide +kernel

private def box19941_12_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram257_run0.bind (run row19941Orientation.signs 4 0x53626352321065a7))).map Grid.toRows)
private def box19941_12_gram257_run32 : Option (Grid 12) := box19941_12_gram257_run32Rows.map Grid.ofRows
private theorem box19941_12_gram257_run32_eq : (box19941_12_gram257_run0.bind (run row19941Orientation.signs 4 0x53626352321065a7)) = box19941_12_gram257_run32 := by decide +kernel

private theorem box19941_12_gram257_run : box19941_12_gram256_left.bind (run row19941Orientation.signs 36 0x53626352321065a7637575b421535362a632653274ba65a7a276637575b4b754a653a25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341) = box19941_12_gram257_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x53626352321065a7637575b421535362a632653274ba65a7a276637575b4b754a653a25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341 box19941_12_gram257_run0_eq (box19941_12_gram257_run32_eq)

def box19941_12_gram257 : Tree 12 := .close 36 0x53626352321065a7637575b421535362a632653274ba65a7a276637575b4b754a653a25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341
private theorem box19941_12_gram257_checked : box19941_12_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram256_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram257_run (by decide +kernel)

private def box19941_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram256_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram258_run0 : Option (Grid 12) := box19941_12_gram258_run0Rows.map Grid.ofRows
private theorem box19941_12_gram258_run0_eq : (box19941_12_gram256_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram258_run0 := by decide +kernel

private theorem box19941_12_gram258_run : box19941_12_gram256_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram258_run0 :=
  box19941_12_gram258_run0_eq

def box19941_12_gram258 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram258_checked : box19941_12_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram256_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram258_run (by decide +kernel)

def box19941_12_gram256 : Tree 12 := .split 20 0x74ba75b4b75474ba75b4b75474ba75b4b75474ba75b4b75474bab75474ba75b4b75475b470b454b1 1 11 (129541140711942) box19941_12_gram257 box19941_12_gram258
private theorem box19941_12_gram256_checked : box19941_12_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram255_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram256_run box19941_12_gram256_left_eq box19941_12_gram256_right_eq box19941_12_gram257_checked box19941_12_gram258_checked

private def box19941_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram255_right.bind (run row19941Orientation.signs 11 0x74bab6a7a674b74174bab741b34174ba4351b74174ba))).map Grid.toRows)
private def box19941_12_gram259_run0 : Option (Grid 12) := box19941_12_gram259_run0Rows.map Grid.ofRows
private theorem box19941_12_gram259_run0_eq : (box19941_12_gram255_right.bind (run row19941Orientation.signs 11 0x74bab6a7a674b74174bab741b34174ba4351b74174ba)) = box19941_12_gram259_run0 := by decide +kernel

private theorem box19941_12_gram259_run : box19941_12_gram255_right.bind (run row19941Orientation.signs 11 0x74bab6a7a674b74174bab741b34174ba4351b74174ba) = box19941_12_gram259_run0 :=
  box19941_12_gram259_run0_eq

private def box19941_12_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram259_run0 0 0 1 11 (129541140711942) false).map Grid.toRows)
private def box19941_12_gram259_left : Option (Grid 12) := box19941_12_gram259_leftRows.map Grid.ofRows
private theorem box19941_12_gram259_left_eq : splitChild? row19941Orientation.signs box19941_12_gram259_run0 0 0 1 11 (129541140711942) false = box19941_12_gram259_left := by decide +kernel

private def box19941_12_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram259_run0 0 0 1 11 (129541140711942) true).map Grid.toRows)
private def box19941_12_gram259_right : Option (Grid 12) := box19941_12_gram259_rightRows.map Grid.ofRows
private theorem box19941_12_gram259_right_eq : splitChild? row19941Orientation.signs box19941_12_gram259_run0 0 0 1 11 (129541140711942) true = box19941_12_gram259_right := by decide +kernel

private def box19941_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram259_left.bind (run row19941Orientation.signs 13 0x53626352653263b865a7a5b475b4b674a67464b154b1b671b741))).map Grid.toRows)
private def box19941_12_gram260_run0 : Option (Grid 12) := box19941_12_gram260_run0Rows.map Grid.ofRows
private theorem box19941_12_gram260_run0_eq : (box19941_12_gram259_left.bind (run row19941Orientation.signs 13 0x53626352653263b865a7a5b475b4b674a67464b154b1b671b741)) = box19941_12_gram260_run0 := by decide +kernel

private theorem box19941_12_gram260_run : box19941_12_gram259_left.bind (run row19941Orientation.signs 13 0x53626352653263b865a7a5b475b4b674a67464b154b1b671b741) = box19941_12_gram260_run0 :=
  box19941_12_gram260_run0_eq

def box19941_12_gram260 : Tree 12 := .close 13 0x53626352653263b865a7a5b475b4b674a67464b154b1b671b741
private theorem box19941_12_gram260_checked : box19941_12_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram259_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram260_run (by decide +kernel)

private def box19941_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram259_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram261_run0 : Option (Grid 12) := box19941_12_gram261_run0Rows.map Grid.ofRows
private theorem box19941_12_gram261_run0_eq : (box19941_12_gram259_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram261_run0 := by decide +kernel

private theorem box19941_12_gram261_run : box19941_12_gram259_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram261_run0 :=
  box19941_12_gram261_run0_eq

def box19941_12_gram261 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram261_checked : box19941_12_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram259_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram261_run (by decide +kernel)

def box19941_12_gram259 : Tree 12 := .split 11 0x74bab6a7a674b74174bab741b34174ba4351b74174ba 1 11 (129541140711942) box19941_12_gram260 box19941_12_gram261
private theorem box19941_12_gram259_checked : box19941_12_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram255_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram259_run box19941_12_gram259_left_eq box19941_12_gram259_right_eq box19941_12_gram260_checked box19941_12_gram261_checked

def box19941_12_gram255 : Tree 12 := .split 6 0x74baa2b5a5b454b1b051b731 4 11 (89861023753827) box19941_12_gram256 box19941_12_gram259
private theorem box19941_12_gram255_checked : box19941_12_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram254_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram255_run box19941_12_gram255_left_eq box19941_12_gram255_right_eq box19941_12_gram256_checked box19941_12_gram259_checked

private def box19941_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram254_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram262_run0 : Option (Grid 12) := box19941_12_gram262_run0Rows.map Grid.ofRows
private theorem box19941_12_gram262_run0_eq : (box19941_12_gram254_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram262_run0 := by decide +kernel

private theorem box19941_12_gram262_run : box19941_12_gram254_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram262_run0 :=
  box19941_12_gram262_run0_eq

def box19941_12_gram262 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram262_checked : box19941_12_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram254_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram262_run (by decide +kernel)

def box19941_12_gram254 : Tree 12 := .split 2 0xb251b153 1 11 (145955619114108) box19941_12_gram255 box19941_12_gram262
private theorem box19941_12_gram254_checked : box19941_12_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram244_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram254_run box19941_12_gram254_left_eq box19941_12_gram254_right_eq box19941_12_gram255_checked box19941_12_gram262_checked

def box19941_12_gram244 : Tree 12 := .split 0 0x0 4 11 (66595385197877) box19941_12_gram245 box19941_12_gram254
private theorem box19941_12_gram244_checked : box19941_12_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram243_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram244_run box19941_12_gram244_left_eq box19941_12_gram244_right_eq box19941_12_gram245_checked box19941_12_gram254_checked

private def box19941_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram243_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_12_gram263_run0 : Option (Grid 12) := box19941_12_gram263_run0Rows.map Grid.ofRows
private theorem box19941_12_gram263_run0_eq : (box19941_12_gram243_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_12_gram263_run0 := by decide +kernel

private theorem box19941_12_gram263_run : box19941_12_gram243_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_12_gram263_run0 :=
  box19941_12_gram263_run0_eq

private def box19941_12_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram263_run0 0 0 1 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram263_left : Option (Grid 12) := box19941_12_gram263_leftRows.map Grid.ofRows
private theorem box19941_12_gram263_left_eq : splitChild? row19941Orientation.signs box19941_12_gram263_run0 0 0 1 11 (159657939421676) false = box19941_12_gram263_left := by decide +kernel

private def box19941_12_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram263_run0 0 0 1 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram263_right : Option (Grid 12) := box19941_12_gram263_rightRows.map Grid.ofRows
private theorem box19941_12_gram263_right_eq : splitChild? row19941Orientation.signs box19941_12_gram263_run0 0 0 1 11 (159657939421676) true = box19941_12_gram263_right := by decide +kernel

private def box19941_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram263_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_12_gram264_run0 : Option (Grid 12) := box19941_12_gram264_run0Rows.map Grid.ofRows
private theorem box19941_12_gram264_run0_eq : (box19941_12_gram263_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_12_gram264_run0 := by decide +kernel

private theorem box19941_12_gram264_run : box19941_12_gram263_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_12_gram264_run0 :=
  box19941_12_gram264_run0_eq

private def box19941_12_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram264_run0 0 0 4 11 (66595385197877) false).map Grid.toRows)
private def box19941_12_gram264_left : Option (Grid 12) := box19941_12_gram264_leftRows.map Grid.ofRows
private theorem box19941_12_gram264_left_eq : splitChild? row19941Orientation.signs box19941_12_gram264_run0 0 0 4 11 (66595385197877) false = box19941_12_gram264_left := by decide +kernel

private def box19941_12_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram264_run0 0 0 4 11 (66595385197877) true).map Grid.toRows)
private def box19941_12_gram264_right : Option (Grid 12) := box19941_12_gram264_rightRows.map Grid.ofRows
private theorem box19941_12_gram264_right_eq : splitChild? row19941Orientation.signs box19941_12_gram264_run0 0 0 4 11 (66595385197877) true = box19941_12_gram264_right := by decide +kernel

private def box19941_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram264_left.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3515341632054ba43bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43ba43b5b4a574a5a5b475a4b354a5b354b3a341743143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_12_gram265_run0 : Option (Grid 12) := box19941_12_gram265_run0Rows.map Grid.ofRows
private theorem box19941_12_gram265_run0_eq : (box19941_12_gram264_left.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3515341632054ba43bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43ba43b5b4a574a5a5b475a4b354a5b354b3a341743143ba43b5a1b454b1)) = box19941_12_gram265_run0 := by decide +kernel

private def box19941_12_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram265_run0.bind (run row19941Orientation.signs 11 0x32a6a675637575b4b754a5b3b7a3a653a2536532a351))).map Grid.toRows)
private def box19941_12_gram265_run32 : Option (Grid 12) := box19941_12_gram265_run32Rows.map Grid.ofRows
private theorem box19941_12_gram265_run32_eq : (box19941_12_gram265_run0.bind (run row19941Orientation.signs 11 0x32a6a675637575b4b754a5b3b7a3a653a2536532a351)) = box19941_12_gram265_run32 := by decide +kernel

private theorem box19941_12_gram265_run : box19941_12_gram264_left.bind (run row19941Orientation.signs 43 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3515341632054ba43bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43ba43b5b4a574a5a5b475a4b354a5b354b3a341743143ba43b5a1b454b1) = box19941_12_gram265_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3515341632054ba43bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43ba43b5b4a574a5a5b475a4b354a5b354b3a341743143ba43b5a1b454b1 box19941_12_gram265_run0_eq (box19941_12_gram265_run32_eq)

def box19941_12_gram265 : Tree 12 := .close 43 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3515341632054ba43bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43ba43b5b4a574a5a5b475a4b354a5b354b3a341743143ba43b5a1b454b1
private theorem box19941_12_gram265_checked : box19941_12_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram264_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram265_run (by decide +kernel)

private def box19941_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram264_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_12_gram266_run0 : Option (Grid 12) := box19941_12_gram266_run0Rows.map Grid.ofRows
private theorem box19941_12_gram266_run0_eq : (box19941_12_gram264_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_12_gram266_run0 := by decide +kernel

private theorem box19941_12_gram266_run : box19941_12_gram264_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_12_gram266_run0 :=
  box19941_12_gram266_run0_eq

private def box19941_12_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram266_run0 0 0 3 11 (-50511293822401) false).map Grid.toRows)
private def box19941_12_gram266_left : Option (Grid 12) := box19941_12_gram266_leftRows.map Grid.ofRows
private theorem box19941_12_gram266_left_eq : splitChild? row19941Orientation.signs box19941_12_gram266_run0 0 0 3 11 (-50511293822401) false = box19941_12_gram266_left := by decide +kernel

private def box19941_12_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram266_run0 0 0 3 11 (-50511293822401) true).map Grid.toRows)
private def box19941_12_gram266_right : Option (Grid 12) := box19941_12_gram266_rightRows.map Grid.ofRows
private theorem box19941_12_gram266_right_eq : splitChild? row19941Orientation.signs box19941_12_gram266_run0 0 0 3 11 (-50511293822401) true = box19941_12_gram266_right := by decide +kernel

private def box19941_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram266_left.bind (run row19941Orientation.signs 2 0xb721b253))).map Grid.toRows)
private def box19941_12_gram267_run0 : Option (Grid 12) := box19941_12_gram267_run0Rows.map Grid.ofRows
private theorem box19941_12_gram267_run0_eq : (box19941_12_gram266_left.bind (run row19941Orientation.signs 2 0xb721b253)) = box19941_12_gram267_run0 := by decide +kernel

private theorem box19941_12_gram267_run : box19941_12_gram266_left.bind (run row19941Orientation.signs 2 0xb721b253) = box19941_12_gram267_run0 :=
  box19941_12_gram267_run0_eq

private def box19941_12_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram267_run0 0 0 4 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram267_left : Option (Grid 12) := box19941_12_gram267_leftRows.map Grid.ofRows
private theorem box19941_12_gram267_left_eq : splitChild? row19941Orientation.signs box19941_12_gram267_run0 0 0 4 11 (89861023753827) false = box19941_12_gram267_left := by decide +kernel

private def box19941_12_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram267_run0 0 0 4 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram267_right : Option (Grid 12) := box19941_12_gram267_rightRows.map Grid.ofRows
private theorem box19941_12_gram267_right_eq : splitChild? row19941Orientation.signs box19941_12_gram267_run0 0 0 4 11 (89861023753827) true = box19941_12_gram267_right := by decide +kernel

private def box19941_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram267_left.bind (run row19941Orientation.signs 14 0xa5b3a35175ba74a5b754a5b3a3417431403143ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_12_gram268_run0 : Option (Grid 12) := box19941_12_gram268_run0Rows.map Grid.ofRows
private theorem box19941_12_gram268_run0_eq : (box19941_12_gram267_left.bind (run row19941Orientation.signs 14 0xa5b3a35175ba74a5b754a5b3a3417431403143ba43b5a5b4a1b454b1)) = box19941_12_gram268_run0 := by decide +kernel

private theorem box19941_12_gram268_run : box19941_12_gram267_left.bind (run row19941Orientation.signs 14 0xa5b3a35175ba74a5b754a5b3a3417431403143ba43b5a5b4a1b454b1) = box19941_12_gram268_run0 :=
  box19941_12_gram268_run0_eq

private def box19941_12_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram268_run0 0 0 1 11 (136392300865726) false).map Grid.toRows)
private def box19941_12_gram268_left : Option (Grid 12) := box19941_12_gram268_leftRows.map Grid.ofRows
private theorem box19941_12_gram268_left_eq : splitChild? row19941Orientation.signs box19941_12_gram268_run0 0 0 1 11 (136392300865726) false = box19941_12_gram268_left := by decide +kernel

private def box19941_12_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram268_run0 0 0 1 11 (136392300865726) true).map Grid.toRows)
private def box19941_12_gram268_right : Option (Grid 12) := box19941_12_gram268_rightRows.map Grid.ofRows
private theorem box19941_12_gram268_right_eq : splitChild? row19941Orientation.signs box19941_12_gram268_run0 0 0 1 11 (136392300865726) true = box19941_12_gram268_right := by decide +kernel

private def box19941_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram268_left.bind (run row19941Orientation.signs 14 0x30626352605265a775b4a65365326320321021b574a575b4b75454b1))).map Grid.toRows)
private def box19941_12_gram269_run0 : Option (Grid 12) := box19941_12_gram269_run0Rows.map Grid.ofRows
private theorem box19941_12_gram269_run0_eq : (box19941_12_gram268_left.bind (run row19941Orientation.signs 14 0x30626352605265a775b4a65365326320321021b574a575b4b75454b1)) = box19941_12_gram269_run0 := by decide +kernel

private theorem box19941_12_gram269_run : box19941_12_gram268_left.bind (run row19941Orientation.signs 14 0x30626352605265a775b4a65365326320321021b574a575b4b75454b1) = box19941_12_gram269_run0 :=
  box19941_12_gram269_run0_eq

def box19941_12_gram269 : Tree 12 := .close 14 0x30626352605265a775b4a65365326320321021b574a575b4b75454b1
private theorem box19941_12_gram269_checked : box19941_12_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram268_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram269_run (by decide +kernel)

private def box19941_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram268_right.bind (run row19941Orientation.signs 27 0x653263b0b630b620b6a765a763a7a67575b4b754a5b3b7a3a65360526532a351632074a575b4a1b450b4b754605254b150b1b051b041))).map Grid.toRows)
private def box19941_12_gram270_run0 : Option (Grid 12) := box19941_12_gram270_run0Rows.map Grid.ofRows
private theorem box19941_12_gram270_run0_eq : (box19941_12_gram268_right.bind (run row19941Orientation.signs 27 0x653263b0b630b620b6a765a763a7a67575b4b754a5b3b7a3a65360526532a351632074a575b4a1b450b4b754605254b150b1b051b041)) = box19941_12_gram270_run0 := by decide +kernel

private theorem box19941_12_gram270_run : box19941_12_gram268_right.bind (run row19941Orientation.signs 27 0x653263b0b630b620b6a765a763a7a67575b4b754a5b3b7a3a65360526532a351632074a575b4a1b450b4b754605254b150b1b051b041) = box19941_12_gram270_run0 :=
  box19941_12_gram270_run0_eq

def box19941_12_gram270 : Tree 12 := .close 27 0x653263b0b630b620b6a765a763a7a67575b4b754a5b3b7a3a65360526532a351632074a575b4a1b450b4b754605254b150b1b051b041
private theorem box19941_12_gram270_checked : box19941_12_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram268_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram270_run (by decide +kernel)

def box19941_12_gram268 : Tree 12 := .split 14 0xa5b3a35175ba74a5b754a5b3a3417431403143ba43b5a5b4a1b454b1 1 11 (136392300865726) box19941_12_gram269 box19941_12_gram270
private theorem box19941_12_gram268_checked : box19941_12_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram267_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram268_run box19941_12_gram268_left_eq box19941_12_gram268_right_eq box19941_12_gram269_checked box19941_12_gram270_checked

private def box19941_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram267_right.bind (run row19941Orientation.signs 3 0x435174baa5b4))).map Grid.toRows)
private def box19941_12_gram271_run0 : Option (Grid 12) := box19941_12_gram271_run0Rows.map Grid.ofRows
private theorem box19941_12_gram271_run0_eq : (box19941_12_gram267_right.bind (run row19941Orientation.signs 3 0x435174baa5b4)) = box19941_12_gram271_run0 := by decide +kernel

private theorem box19941_12_gram271_run : box19941_12_gram267_right.bind (run row19941Orientation.signs 3 0x435174baa5b4) = box19941_12_gram271_run0 :=
  box19941_12_gram271_run0_eq

private def box19941_12_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram271_run0 0 0 1 11 (136392300865726) false).map Grid.toRows)
private def box19941_12_gram271_left : Option (Grid 12) := box19941_12_gram271_leftRows.map Grid.ofRows
private theorem box19941_12_gram271_left_eq : splitChild? row19941Orientation.signs box19941_12_gram271_run0 0 0 1 11 (136392300865726) false = box19941_12_gram271_left := by decide +kernel

private def box19941_12_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram271_run0 0 0 1 11 (136392300865726) true).map Grid.toRows)
private def box19941_12_gram271_right : Option (Grid 12) := box19941_12_gram271_rightRows.map Grid.ofRows
private theorem box19941_12_gram271_right_eq : splitChild? row19941Orientation.signs box19941_12_gram271_run0 0 0 1 11 (136392300865726) true = box19941_12_gram271_right := by decide +kernel

private def box19941_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram271_left.bind (run row19941Orientation.signs 26 0x5362635265a775b4a5b3a65365326320321074baa37575b4a5b360525021b7302130321074ba21b570b4b754a35454b1b051b721))).map Grid.toRows)
private def box19941_12_gram272_run0 : Option (Grid 12) := box19941_12_gram272_run0Rows.map Grid.ofRows
private theorem box19941_12_gram272_run0_eq : (box19941_12_gram271_left.bind (run row19941Orientation.signs 26 0x5362635265a775b4a5b3a65365326320321074baa37575b4a5b360525021b7302130321074ba21b570b4b754a35454b1b051b721)) = box19941_12_gram272_run0 := by decide +kernel

private theorem box19941_12_gram272_run : box19941_12_gram271_left.bind (run row19941Orientation.signs 26 0x5362635265a775b4a5b3a65365326320321074baa37575b4a5b360525021b7302130321074ba21b570b4b754a35454b1b051b721) = box19941_12_gram272_run0 :=
  box19941_12_gram272_run0_eq

def box19941_12_gram272 : Tree 12 := .close 26 0x5362635265a775b4a5b3a65365326320321074baa37575b4a5b360525021b7302130321074ba21b570b4b754a35454b1b051b721
private theorem box19941_12_gram272_checked : box19941_12_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram271_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram272_run (by decide +kernel)

private def box19941_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram271_right.bind (run row19941Orientation.signs 30 0x3062635260525041403165a775b4a5b3a6536532632074ba43baa37575b4a5b36052b34150414031b73074ba43bab754a354b0817081435181b354b1))).map Grid.toRows)
private def box19941_12_gram273_run0 : Option (Grid 12) := box19941_12_gram273_run0Rows.map Grid.ofRows
private theorem box19941_12_gram273_run0_eq : (box19941_12_gram271_right.bind (run row19941Orientation.signs 30 0x3062635260525041403165a775b4a5b3a6536532632074ba43baa37575b4a5b36052b34150414031b73074ba43bab754a354b0817081435181b354b1)) = box19941_12_gram273_run0 := by decide +kernel

private theorem box19941_12_gram273_run : box19941_12_gram271_right.bind (run row19941Orientation.signs 30 0x3062635260525041403165a775b4a5b3a6536532632074ba43baa37575b4a5b36052b34150414031b73074ba43bab754a354b0817081435181b354b1) = box19941_12_gram273_run0 :=
  box19941_12_gram273_run0_eq

def box19941_12_gram273 : Tree 12 := .close 30 0x3062635260525041403165a775b4a5b3a6536532632074ba43baa37575b4a5b36052b34150414031b73074ba43bab754a354b0817081435181b354b1
private theorem box19941_12_gram273_checked : box19941_12_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram271_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram273_run (by decide +kernel)

def box19941_12_gram271 : Tree 12 := .split 3 0x435174baa5b4 1 11 (136392300865726) box19941_12_gram272 box19941_12_gram273
private theorem box19941_12_gram271_checked : box19941_12_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram267_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram271_run box19941_12_gram271_left_eq box19941_12_gram271_right_eq box19941_12_gram272_checked box19941_12_gram273_checked

def box19941_12_gram267 : Tree 12 := .split 2 0xb721b253 4 11 (89861023753827) box19941_12_gram268 box19941_12_gram271
private theorem box19941_12_gram267_checked : box19941_12_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram266_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram267_run box19941_12_gram267_left_eq box19941_12_gram267_right_eq box19941_12_gram268_checked box19941_12_gram271_checked

private def box19941_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram266_right.bind (run row19941Orientation.signs 22 0xa076a054a5b360b37063a65363b260b25362b65265326032a051a34132b043b5a5b3b683b083b253a34143b0))).map Grid.toRows)
private def box19941_12_gram274_run0 : Option (Grid 12) := box19941_12_gram274_run0Rows.map Grid.ofRows
private theorem box19941_12_gram274_run0_eq : (box19941_12_gram266_right.bind (run row19941Orientation.signs 22 0xa076a054a5b360b37063a65363b260b25362b65265326032a051a34132b043b5a5b3b683b083b253a34143b0)) = box19941_12_gram274_run0 := by decide +kernel

private theorem box19941_12_gram274_run : box19941_12_gram266_right.bind (run row19941Orientation.signs 22 0xa076a054a5b360b37063a65363b260b25362b65265326032a051a34132b043b5a5b3b683b083b253a34143b0) = box19941_12_gram274_run0 :=
  box19941_12_gram274_run0_eq

def box19941_12_gram274 : Tree 12 := .close 22 0xa076a054a5b360b37063a65363b260b25362b65265326032a051a34132b043b5a5b3b683b083b253a34143b0
private theorem box19941_12_gram274_checked : box19941_12_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram266_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram274_run (by decide +kernel)

def box19941_12_gram266 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-50511293822401) box19941_12_gram267 box19941_12_gram274
private theorem box19941_12_gram266_checked : box19941_12_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram264_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram266_run box19941_12_gram266_left_eq box19941_12_gram266_right_eq box19941_12_gram267_checked box19941_12_gram274_checked

def box19941_12_gram264 : Tree 12 := .split 1 0xb051 4 11 (66595385197877) box19941_12_gram265 box19941_12_gram266
private theorem box19941_12_gram264_checked : box19941_12_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram263_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram264_run box19941_12_gram264_left_eq box19941_12_gram264_right_eq box19941_12_gram265_checked box19941_12_gram266_checked

private def box19941_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram263_right.bind (run row19941Orientation.signs 13 0x65326320605250b4b08181b2821081b254b1b451b351b051b731))).map Grid.toRows)
private def box19941_12_gram275_run0 : Option (Grid 12) := box19941_12_gram275_run0Rows.map Grid.ofRows
private theorem box19941_12_gram275_run0_eq : (box19941_12_gram263_right.bind (run row19941Orientation.signs 13 0x65326320605250b4b08181b2821081b254b1b451b351b051b731)) = box19941_12_gram275_run0 := by decide +kernel

private theorem box19941_12_gram275_run : box19941_12_gram263_right.bind (run row19941Orientation.signs 13 0x65326320605250b4b08181b2821081b254b1b451b351b051b731) = box19941_12_gram275_run0 :=
  box19941_12_gram275_run0_eq

private def box19941_12_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram275_run0 0 0 4 11 (86016622364828) false).map Grid.toRows)
private def box19941_12_gram275_left : Option (Grid 12) := box19941_12_gram275_leftRows.map Grid.ofRows
private theorem box19941_12_gram275_left_eq : splitChild? row19941Orientation.signs box19941_12_gram275_run0 0 0 4 11 (86016622364828) false = box19941_12_gram275_left := by decide +kernel

private def box19941_12_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram275_run0 0 0 4 11 (86016622364828) true).map Grid.toRows)
private def box19941_12_gram275_right : Option (Grid 12) := box19941_12_gram275_rightRows.map Grid.ofRows
private theorem box19941_12_gram275_right_eq : splitChild? row19941Orientation.signs box19941_12_gram275_run0 0 0 4 11 (86016622364828) true = box19941_12_gram275_right := by decide +kernel

private def box19941_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram275_left.bind (run row19941Orientation.signs 14 0x31baa3b5a1b5b3a5b1a5a154a5b354b3b341a341a53143ba43b5a1b4))).map Grid.toRows)
private def box19941_12_gram276_run0 : Option (Grid 12) := box19941_12_gram276_run0Rows.map Grid.ofRows
private theorem box19941_12_gram276_run0_eq : (box19941_12_gram275_left.bind (run row19941Orientation.signs 14 0x31baa3b5a1b5b3a5b1a5a154a5b354b3b341a341a53143ba43b5a1b4)) = box19941_12_gram276_run0 := by decide +kernel

private theorem box19941_12_gram276_run : box19941_12_gram275_left.bind (run row19941Orientation.signs 14 0x31baa3b5a1b5b3a5b1a5a154a5b354b3b341a341a53143ba43b5a1b4) = box19941_12_gram276_run0 :=
  box19941_12_gram276_run0_eq

def box19941_12_gram276 : Tree 12 := .close 14 0x31baa3b5a1b5b3a5b1a5a154a5b354b3b341a341a53143ba43b5a1b4
private theorem box19941_12_gram276_checked : box19941_12_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram275_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram276_run (by decide +kernel)

private def box19941_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram275_right.bind (run row19941Orientation.signs 31 0x6052603265a763a575b450b475a4a5b3b7a36532b081a351b341632074ba43bab754a5b381b3a6536052b341a34174ba43ba43b5a5b4a1b450b454b1b341))).map Grid.toRows)
private def box19941_12_gram277_run0 : Option (Grid 12) := box19941_12_gram277_run0Rows.map Grid.ofRows
private theorem box19941_12_gram277_run0_eq : (box19941_12_gram275_right.bind (run row19941Orientation.signs 31 0x6052603265a763a575b450b475a4a5b3b7a36532b081a351b341632074ba43bab754a5b381b3a6536052b341a34174ba43ba43b5a5b4a1b450b454b1b341)) = box19941_12_gram277_run0 := by decide +kernel

private theorem box19941_12_gram277_run : box19941_12_gram275_right.bind (run row19941Orientation.signs 31 0x6052603265a763a575b450b475a4a5b3b7a36532b081a351b341632074ba43bab754a5b381b3a6536052b341a34174ba43ba43b5a5b4a1b450b454b1b341) = box19941_12_gram277_run0 :=
  box19941_12_gram277_run0_eq

def box19941_12_gram277 : Tree 12 := .close 31 0x6052603265a763a575b450b475a4a5b3b7a36532b081a351b341632074ba43bab754a5b381b3a6536052b341a34174ba43ba43b5a5b4a1b450b454b1b341
private theorem box19941_12_gram277_checked : box19941_12_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram275_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram277_run (by decide +kernel)

def box19941_12_gram275 : Tree 12 := .split 13 0x65326320605250b4b08181b2821081b254b1b451b351b051b731 4 11 (86016622364828) box19941_12_gram276 box19941_12_gram277
private theorem box19941_12_gram275_checked : box19941_12_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram263_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram275_run box19941_12_gram275_left_eq box19941_12_gram275_right_eq box19941_12_gram276_checked box19941_12_gram277_checked

def box19941_12_gram263 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (159657939421676) box19941_12_gram264 box19941_12_gram275
private theorem box19941_12_gram263_checked : box19941_12_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram243_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram263_run box19941_12_gram263_left_eq box19941_12_gram263_right_eq box19941_12_gram264_checked box19941_12_gram275_checked

def box19941_12_gram243 : Tree 12 := .split 0 0x0 3 11 (-80958479558823) box19941_12_gram244 box19941_12_gram263
private theorem box19941_12_gram243_checked : box19941_12_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram243_run box19941_12_gram243_left_eq box19941_12_gram243_right_eq box19941_12_gram244_checked box19941_12_gram263_checked

private theorem box19941_12_gram278_run : box19941_12_gram242_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram242_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram242_right

private def box19941_12_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram242_right 0 0 3 11 (-80958479558823) false).map Grid.toRows)
private def box19941_12_gram278_left : Option (Grid 12) := box19941_12_gram278_leftRows.map Grid.ofRows
private theorem box19941_12_gram278_left_eq : splitChild? row19941Orientation.signs box19941_12_gram242_right 0 0 3 11 (-80958479558823) false = box19941_12_gram278_left := by decide +kernel

private def box19941_12_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram242_right 0 0 3 11 (-80958479558823) true).map Grid.toRows)
private def box19941_12_gram278_right : Option (Grid 12) := box19941_12_gram278_rightRows.map Grid.ofRows
private theorem box19941_12_gram278_right_eq : splitChild? row19941Orientation.signs box19941_12_gram242_right 0 0 3 11 (-80958479558823) true = box19941_12_gram278_right := by decide +kernel

private def box19941_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram278_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731))).map Grid.toRows)
private def box19941_12_gram279_run0 : Option (Grid 12) := box19941_12_gram279_run0Rows.map Grid.ofRows
private theorem box19941_12_gram279_run0_eq : (box19941_12_gram278_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731)) = box19941_12_gram279_run0 := by decide +kernel

private theorem box19941_12_gram279_run : box19941_12_gram278_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731) = box19941_12_gram279_run0 :=
  box19941_12_gram279_run0_eq

private def box19941_12_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram279_run0 0 0 4 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram279_left : Option (Grid 12) := box19941_12_gram279_leftRows.map Grid.ofRows
private theorem box19941_12_gram279_left_eq : splitChild? row19941Orientation.signs box19941_12_gram279_run0 0 0 4 11 (159657939421676) false = box19941_12_gram279_left := by decide +kernel

private def box19941_12_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram279_run0 0 0 4 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram279_right : Option (Grid 12) := box19941_12_gram279_rightRows.map Grid.ofRows
private theorem box19941_12_gram279_right_eq : splitChild? row19941Orientation.signs box19941_12_gram279_run0 0 0 4 11 (159657939421676) true = box19941_12_gram279_right := by decide +kernel

private def box19941_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram279_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_12_gram280_run0 : Option (Grid 12) := box19941_12_gram280_run0Rows.map Grid.ofRows
private theorem box19941_12_gram280_run0_eq : (box19941_12_gram279_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_12_gram280_run0 := by decide +kernel

private theorem box19941_12_gram280_run : box19941_12_gram279_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_12_gram280_run0 :=
  box19941_12_gram280_run0_eq

private def box19941_12_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram280_run0 0 0 1 11 (147791183075384) false).map Grid.toRows)
private def box19941_12_gram280_left : Option (Grid 12) := box19941_12_gram280_leftRows.map Grid.ofRows
private theorem box19941_12_gram280_left_eq : splitChild? row19941Orientation.signs box19941_12_gram280_run0 0 0 1 11 (147791183075384) false = box19941_12_gram280_left := by decide +kernel

private def box19941_12_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram280_run0 0 0 1 11 (147791183075384) true).map Grid.toRows)
private def box19941_12_gram280_right : Option (Grid 12) := box19941_12_gram280_rightRows.map Grid.ofRows
private theorem box19941_12_gram280_right_eq : splitChild? row19941Orientation.signs box19941_12_gram280_run0 0 0 1 11 (147791183075384) true = box19941_12_gram280_right := by decide +kernel

private def box19941_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram280_left.bind (run row19941Orientation.signs 32 0x219091209210219691749074906292719761612061b960b9b6a7b974a67491749074906264b192b1b69190819761b741904174bab6a7b7a461949174b67174ba64a797b4b7a491a4b974a974a674a174b74174bab251b051b741))).map Grid.toRows)
private def box19941_12_gram281_run0 : Option (Grid 12) := box19941_12_gram281_run0Rows.map Grid.ofRows
private theorem box19941_12_gram281_run0_eq : (box19941_12_gram280_left.bind (run row19941Orientation.signs 32 0x219091209210219691749074906292719761612061b960b9b6a7b974a67491749074906264b192b1b69190819761b741904174bab6a7b7a461949174b67174ba64a797b4b7a491a4b974a974a674a174b74174bab251b051b741)) = box19941_12_gram281_run0 := by decide +kernel

private def box19941_12_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram281_run0.bind (run row19941Orientation.signs 13 0x219091209210219691749074906292719761612061b960b9b6a7))).map Grid.toRows)
private def box19941_12_gram281_run32 : Option (Grid 12) := box19941_12_gram281_run32Rows.map Grid.ofRows
private theorem box19941_12_gram281_run32_eq : (box19941_12_gram281_run0.bind (run row19941Orientation.signs 13 0x219091209210219691749074906292719761612061b960b9b6a7)) = box19941_12_gram281_run32 := by decide +kernel

private theorem box19941_12_gram281_run : box19941_12_gram280_left.bind (run row19941Orientation.signs 45 0x219091209210219691749074906292719761612061b960b9b6a7b974a67491749074906264b192b1b69190819761b741904174bab6a7b7a461949174b67174ba64a797b4b7a491a4b974a974a674a174b74174bab251b051b741) = box19941_12_gram281_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x219091209210219691749074906292719761612061b960b9b6a7b974a67491749074906264b192b1b69190819761b741904174bab6a7b7a461949174b67174ba64a797b4b7a491a4b974a974a674a174b74174bab251b051b741 box19941_12_gram281_run0_eq (box19941_12_gram281_run32_eq)

def box19941_12_gram281 : Tree 12 := .close 45 0x219091209210219691749074906292719761612061b960b9b6a7b974a67491749074906264b192b1b69190819761b741904174bab6a7b7a461949174b67174ba64a797b4b7a491a4b974a974a674a174b74174bab251b051b741
private theorem box19941_12_gram281_checked : box19941_12_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram280_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram281_run (by decide +kernel)

private def box19941_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram280_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram282_run0 : Option (Grid 12) := box19941_12_gram282_run0Rows.map Grid.ofRows
private theorem box19941_12_gram282_run0_eq : (box19941_12_gram280_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram282_run0 := by decide +kernel

private theorem box19941_12_gram282_run : box19941_12_gram280_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram282_run0 :=
  box19941_12_gram282_run0_eq

def box19941_12_gram282 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram282_checked : box19941_12_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram280_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram282_run (by decide +kernel)

def box19941_12_gram280 : Tree 12 := .split 1 0x74ba 1 11 (147791183075384) box19941_12_gram281 box19941_12_gram282
private theorem box19941_12_gram280_checked : box19941_12_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram279_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram280_run box19941_12_gram280_left_eq box19941_12_gram280_right_eq box19941_12_gram281_checked box19941_12_gram282_checked

private def box19941_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram279_right.bind (run row19941Orientation.signs 9 0xb4a7b783874174ba74b9b7a4b783874184b0))).map Grid.toRows)
private def box19941_12_gram283_run0 : Option (Grid 12) := box19941_12_gram283_run0Rows.map Grid.ofRows
private theorem box19941_12_gram283_run0_eq : (box19941_12_gram279_right.bind (run row19941Orientation.signs 9 0xb4a7b783874174ba74b9b7a4b783874184b0)) = box19941_12_gram283_run0 := by decide +kernel

private theorem box19941_12_gram283_run : box19941_12_gram279_right.bind (run row19941Orientation.signs 9 0xb4a7b783874174ba74b9b7a4b783874184b0) = box19941_12_gram283_run0 :=
  box19941_12_gram283_run0_eq

def box19941_12_gram283 : Tree 12 := .close 9 0xb4a7b783874174ba74b9b7a4b783874184b0
private theorem box19941_12_gram283_checked : box19941_12_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram279_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram283_run (by decide +kernel)

def box19941_12_gram279 : Tree 12 := .split 6 0xb051b73174ba81b3b153b731 4 11 (159657939421676) box19941_12_gram280 box19941_12_gram283
private theorem box19941_12_gram279_checked : box19941_12_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram278_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram279_run box19941_12_gram279_left_eq box19941_12_gram279_right_eq box19941_12_gram280_checked box19941_12_gram283_checked

private def box19941_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram278_right.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_12_gram284_run0 : Option (Grid 12) := box19941_12_gram284_run0Rows.map Grid.ofRows
private theorem box19941_12_gram284_run0_eq : (box19941_12_gram278_right.bind (run row19941Orientation.signs 1 0xb253)) = box19941_12_gram284_run0 := by decide +kernel

private theorem box19941_12_gram284_run : box19941_12_gram278_right.bind (run row19941Orientation.signs 1 0xb253) = box19941_12_gram284_run0 :=
  box19941_12_gram284_run0_eq

private def box19941_12_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram284_run0 0 0 1 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram284_left : Option (Grid 12) := box19941_12_gram284_leftRows.map Grid.ofRows
private theorem box19941_12_gram284_left_eq : splitChild? row19941Orientation.signs box19941_12_gram284_run0 0 0 1 11 (159657939421676) false = box19941_12_gram284_left := by decide +kernel

private def box19941_12_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram284_run0 0 0 1 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram284_right : Option (Grid 12) := box19941_12_gram284_rightRows.map Grid.ofRows
private theorem box19941_12_gram284_right_eq : splitChild? row19941Orientation.signs box19941_12_gram284_run0 0 0 1 11 (159657939421676) true = box19941_12_gram284_right := by decide +kernel

private def box19941_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram284_left.bind (run row19941Orientation.signs 3 0x74bab051b721))).map Grid.toRows)
private def box19941_12_gram285_run0 : Option (Grid 12) := box19941_12_gram285_run0Rows.map Grid.ofRows
private theorem box19941_12_gram285_run0_eq : (box19941_12_gram284_left.bind (run row19941Orientation.signs 3 0x74bab051b721)) = box19941_12_gram285_run0 := by decide +kernel

private theorem box19941_12_gram285_run : box19941_12_gram284_left.bind (run row19941Orientation.signs 3 0x74bab051b721) = box19941_12_gram285_run0 :=
  box19941_12_gram285_run0_eq

private def box19941_12_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram285_run0 0 0 4 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram285_left : Option (Grid 12) := box19941_12_gram285_leftRows.map Grid.ofRows
private theorem box19941_12_gram285_left_eq : splitChild? row19941Orientation.signs box19941_12_gram285_run0 0 0 4 11 (159657939421676) false = box19941_12_gram285_left := by decide +kernel

private def box19941_12_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram285_run0 0 0 4 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram285_right : Option (Grid 12) := box19941_12_gram285_rightRows.map Grid.ofRows
private theorem box19941_12_gram285_right_eq : splitChild? row19941Orientation.signs box19941_12_gram285_run0 0 0 4 11 (159657939421676) true = box19941_12_gram285_right := by decide +kernel

private def box19941_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram285_left.bind (run row19941Orientation.signs 32 0x21baa276a6b3b6326391729197402130321074bab6a7729621966194709491749074a2b392b390b2906261526532639193719271b7419041973164a79174978374ba93b8a3b791a4b974a974b674a674a17487b3b74174bab74174bab74174bab74174baa2b5a5b4a1b454b1b741))).map Grid.toRows)
private def box19941_12_gram286_run0 : Option (Grid 12) := box19941_12_gram286_run0Rows.map Grid.ofRows
private theorem box19941_12_gram286_run0_eq : (box19941_12_gram285_left.bind (run row19941Orientation.signs 32 0x21baa276a6b3b6326391729197402130321074bab6a7729621966194709491749074a2b392b390b2906261526532639193719271b7419041973164a79174978374ba93b8a3b791a4b974a974b674a674a17487b3b74174bab74174bab74174bab74174baa2b5a5b4a1b454b1b741)) = box19941_12_gram286_run0 := by decide +kernel

private def box19941_12_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram286_run0.bind (run row19941Orientation.signs 23 0x21baa276a6b3b6326391729197402130321074bab6a7729621966194709491749074a2b392b390b2906261526532))).map Grid.toRows)
private def box19941_12_gram286_run32 : Option (Grid 12) := box19941_12_gram286_run32Rows.map Grid.ofRows
private theorem box19941_12_gram286_run32_eq : (box19941_12_gram286_run0.bind (run row19941Orientation.signs 23 0x21baa276a6b3b6326391729197402130321074bab6a7729621966194709491749074a2b392b390b2906261526532)) = box19941_12_gram286_run32 := by decide +kernel

private theorem box19941_12_gram286_run : box19941_12_gram285_left.bind (run row19941Orientation.signs 55 0x21baa276a6b3b6326391729197402130321074bab6a7729621966194709491749074a2b392b390b2906261526532639193719271b7419041973164a79174978374ba93b8a3b791a4b974a974b674a674a17487b3b74174bab74174bab74174bab74174baa2b5a5b4a1b454b1b741) = box19941_12_gram286_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x21baa276a6b3b6326391729197402130321074bab6a7729621966194709491749074a2b392b390b2906261526532639193719271b7419041973164a79174978374ba93b8a3b791a4b974a974b674a674a17487b3b74174bab74174bab74174bab74174baa2b5a5b4a1b454b1b741 box19941_12_gram286_run0_eq (box19941_12_gram286_run32_eq)

def box19941_12_gram286 : Tree 12 := .close 55 0x21baa276a6b3b6326391729197402130321074bab6a7729621966194709491749074a2b392b390b2906261526532639193719271b7419041973164a79174978374ba93b8a3b791a4b974a974b674a674a17487b3b74174bab74174bab74174bab74174baa2b5a5b4a1b454b1b741
private theorem box19941_12_gram286_checked : box19941_12_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram285_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram286_run (by decide +kernel)

private def box19941_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram285_right.bind (run row19941Orientation.signs 3 0x74bab9a484b0))).map Grid.toRows)
private def box19941_12_gram287_run0 : Option (Grid 12) := box19941_12_gram287_run0Rows.map Grid.ofRows
private theorem box19941_12_gram287_run0_eq : (box19941_12_gram285_right.bind (run row19941Orientation.signs 3 0x74bab9a484b0)) = box19941_12_gram287_run0 := by decide +kernel

private theorem box19941_12_gram287_run : box19941_12_gram285_right.bind (run row19941Orientation.signs 3 0x74bab9a484b0) = box19941_12_gram287_run0 :=
  box19941_12_gram287_run0_eq

private def box19941_12_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram287_run0 0 0 3 11 (-50511293822401) false).map Grid.toRows)
private def box19941_12_gram287_left : Option (Grid 12) := box19941_12_gram287_leftRows.map Grid.ofRows
private theorem box19941_12_gram287_left_eq : splitChild? row19941Orientation.signs box19941_12_gram287_run0 0 0 3 11 (-50511293822401) false = box19941_12_gram287_left := by decide +kernel

private def box19941_12_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram287_run0 0 0 3 11 (-50511293822401) true).map Grid.toRows)
private def box19941_12_gram287_right : Option (Grid 12) := box19941_12_gram287_rightRows.map Grid.ofRows
private theorem box19941_12_gram287_right_eq : splitChild? row19941Orientation.signs box19941_12_gram287_run0 0 0 3 11 (-50511293822401) true = box19941_12_gram287_right := by decide +kernel

private def box19941_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram287_left.bind (run row19941Orientation.signs 20 0x974174ba91b8b7a4b194b97491749783b741874174ba93b8b7a4b974b74174bab741b72181b3b253))).map Grid.toRows)
private def box19941_12_gram288_run0 : Option (Grid 12) := box19941_12_gram288_run0Rows.map Grid.ofRows
private theorem box19941_12_gram288_run0_eq : (box19941_12_gram287_left.bind (run row19941Orientation.signs 20 0x974174ba91b8b7a4b194b97491749783b741874174ba93b8b7a4b974b74174bab741b72181b3b253)) = box19941_12_gram288_run0 := by decide +kernel

private theorem box19941_12_gram288_run : box19941_12_gram287_left.bind (run row19941Orientation.signs 20 0x974174ba91b8b7a4b194b97491749783b741874174ba93b8b7a4b974b74174bab741b72181b3b253) = box19941_12_gram288_run0 :=
  box19941_12_gram288_run0_eq

def box19941_12_gram288 : Tree 12 := .close 20 0x974174ba91b8b7a4b194b97491749783b741874174ba93b8b7a4b974b74174bab741b72181b3b253
private theorem box19941_12_gram288_checked : box19941_12_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram287_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram288_run (by decide +kernel)

private def box19941_12_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram287_right.bind (run row19941Orientation.signs 9 0x906363b2b652653263b993b8b683b253b671))).map Grid.toRows)
private def box19941_12_gram289_run0 : Option (Grid 12) := box19941_12_gram289_run0Rows.map Grid.ofRows
private theorem box19941_12_gram289_run0_eq : (box19941_12_gram287_right.bind (run row19941Orientation.signs 9 0x906363b2b652653263b993b8b683b253b671)) = box19941_12_gram289_run0 := by decide +kernel

private theorem box19941_12_gram289_run : box19941_12_gram287_right.bind (run row19941Orientation.signs 9 0x906363b2b652653263b993b8b683b253b671) = box19941_12_gram289_run0 :=
  box19941_12_gram289_run0_eq

def box19941_12_gram289 : Tree 12 := .close 9 0x906363b2b652653263b993b8b683b253b671
private theorem box19941_12_gram289_checked : box19941_12_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram287_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram289_run (by decide +kernel)

def box19941_12_gram287 : Tree 12 := .split 3 0x74bab9a484b0 3 11 (-50511293822401) box19941_12_gram288 box19941_12_gram289
private theorem box19941_12_gram287_checked : box19941_12_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram285_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram287_run box19941_12_gram287_left_eq box19941_12_gram287_right_eq box19941_12_gram288_checked box19941_12_gram289_checked

def box19941_12_gram285 : Tree 12 := .split 3 0x74bab051b721 4 11 (159657939421676) box19941_12_gram286 box19941_12_gram287
private theorem box19941_12_gram285_checked : box19941_12_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram285_run box19941_12_gram285_left_eq box19941_12_gram285_right_eq box19941_12_gram286_checked box19941_12_gram287_checked

private def box19941_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram284_right.bind (run row19941Orientation.signs 11 0xb73081b2b0817081821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_12_gram290_run0 : Option (Grid 12) := box19941_12_gram290_run0Rows.map Grid.ofRows
private theorem box19941_12_gram290_run0_eq : (box19941_12_gram284_right.bind (run row19941Orientation.signs 11 0xb73081b2b0817081821082b381b3b253b351b051b731)) = box19941_12_gram290_run0 := by decide +kernel

private theorem box19941_12_gram290_run : box19941_12_gram284_right.bind (run row19941Orientation.signs 11 0xb73081b2b0817081821082b381b3b253b351b051b731) = box19941_12_gram290_run0 :=
  box19941_12_gram290_run0_eq

private def box19941_12_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram290_run0 0 0 4 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram290_left : Option (Grid 12) := box19941_12_gram290_leftRows.map Grid.ofRows
private theorem box19941_12_gram290_left_eq : splitChild? row19941Orientation.signs box19941_12_gram290_run0 0 0 4 11 (159657939421676) false = box19941_12_gram290_left := by decide +kernel

private def box19941_12_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram290_run0 0 0 4 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram290_right : Option (Grid 12) := box19941_12_gram290_rightRows.map Grid.ofRows
private theorem box19941_12_gram290_right_eq : splitChild? row19941Orientation.signs box19941_12_gram290_run0 0 0 4 11 (159657939421676) true = box19941_12_gram290_right := by decide +kernel

private def box19941_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram290_left.bind (run row19941Orientation.signs 8 0x81b2821082b381b3b253b341435154b1))).map Grid.toRows)
private def box19941_12_gram291_run0 : Option (Grid 12) := box19941_12_gram291_run0Rows.map Grid.ofRows
private theorem box19941_12_gram291_run0_eq : (box19941_12_gram290_left.bind (run row19941Orientation.signs 8 0x81b2821082b381b3b253b341435154b1)) = box19941_12_gram291_run0 := by decide +kernel

private theorem box19941_12_gram291_run : box19941_12_gram290_left.bind (run row19941Orientation.signs 8 0x81b2821082b381b3b253b341435154b1) = box19941_12_gram291_run0 :=
  box19941_12_gram291_run0_eq

private def box19941_12_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram291_run0 0 0 1 11 (182923577977626) false).map Grid.toRows)
private def box19941_12_gram291_left : Option (Grid 12) := box19941_12_gram291_leftRows.map Grid.ofRows
private theorem box19941_12_gram291_left_eq : splitChild? row19941Orientation.signs box19941_12_gram291_run0 0 0 1 11 (182923577977626) false = box19941_12_gram291_left := by decide +kernel

private def box19941_12_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram291_run0 0 0 1 11 (182923577977626) true).map Grid.toRows)
private def box19941_12_gram291_right : Option (Grid 12) := box19941_12_gram291_rightRows.map Grid.ofRows
private theorem box19941_12_gram291_right_eq : splitChild? row19941Orientation.signs box19941_12_gram291_run0 0 0 1 11 (182923577977626) true = box19941_12_gram291_right := by decide +kernel

private def box19941_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram291_left.bind (run row19941Orientation.signs 14 0xb531b386b6326381b67132b081b0b7306120605280b150b1b081b051))).map Grid.toRows)
private def box19941_12_gram292_run0 : Option (Grid 12) := box19941_12_gram292_run0Rows.map Grid.ofRows
private theorem box19941_12_gram292_run0_eq : (box19941_12_gram291_left.bind (run row19941Orientation.signs 14 0xb531b386b6326381b67132b081b0b7306120605280b150b1b081b051)) = box19941_12_gram292_run0 := by decide +kernel

private theorem box19941_12_gram292_run : box19941_12_gram291_left.bind (run row19941Orientation.signs 14 0xb531b386b6326381b67132b081b0b7306120605280b150b1b081b051) = box19941_12_gram292_run0 :=
  box19941_12_gram292_run0_eq

def box19941_12_gram292 : Tree 12 := .close 14 0xb531b386b6326381b67132b081b0b7306120605280b150b1b081b051
private theorem box19941_12_gram292_checked : box19941_12_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram291_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram292_run (by decide +kernel)

private def box19941_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram291_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram293_run0 : Option (Grid 12) := box19941_12_gram293_run0Rows.map Grid.ofRows
private theorem box19941_12_gram293_run0_eq : (box19941_12_gram291_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram293_run0 := by decide +kernel

private theorem box19941_12_gram293_run : box19941_12_gram291_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram293_run0 :=
  box19941_12_gram293_run0_eq

def box19941_12_gram293 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram293_checked : box19941_12_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram291_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram293_run (by decide +kernel)

def box19941_12_gram291 : Tree 12 := .split 8 0x81b2821082b381b3b253b341435154b1 1 11 (182923577977626) box19941_12_gram292 box19941_12_gram293
private theorem box19941_12_gram291_checked : box19941_12_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram290_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram291_run box19941_12_gram291_left_eq box19941_12_gram291_right_eq box19941_12_gram292_checked box19941_12_gram293_checked

private def box19941_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram290_right.bind (run row19941Orientation.signs 17 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba7081408184b0))).map Grid.toRows)
private def box19941_12_gram294_run0 : Option (Grid 12) := box19941_12_gram294_run0Rows.map Grid.ofRows
private theorem box19941_12_gram294_run0_eq : (box19941_12_gram290_right.bind (run row19941Orientation.signs 17 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba7081408184b0)) = box19941_12_gram294_run0 := by decide +kernel

private theorem box19941_12_gram294_run : box19941_12_gram290_right.bind (run row19941Orientation.signs 17 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba7081408184b0) = box19941_12_gram294_run0 :=
  box19941_12_gram294_run0_eq

def box19941_12_gram294 : Tree 12 := .close 17 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba7081408184b0
private theorem box19941_12_gram294_checked : box19941_12_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram290_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram294_run (by decide +kernel)

def box19941_12_gram290 : Tree 12 := .split 11 0xb73081b2b0817081821082b381b3b253b351b051b731 4 11 (159657939421676) box19941_12_gram291 box19941_12_gram294
private theorem box19941_12_gram290_checked : box19941_12_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram284_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram290_run box19941_12_gram290_left_eq box19941_12_gram290_right_eq box19941_12_gram291_checked box19941_12_gram294_checked

def box19941_12_gram284 : Tree 12 := .split 1 0xb253 1 11 (159657939421676) box19941_12_gram285 box19941_12_gram290
private theorem box19941_12_gram284_checked : box19941_12_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram278_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram284_run box19941_12_gram284_left_eq box19941_12_gram284_right_eq box19941_12_gram285_checked box19941_12_gram290_checked

def box19941_12_gram278 : Tree 12 := .split 0 0x0 3 11 (-80958479558823) box19941_12_gram279 box19941_12_gram284
private theorem box19941_12_gram278_checked : box19941_12_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram242_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram278_run box19941_12_gram278_left_eq box19941_12_gram278_right_eq box19941_12_gram279_checked box19941_12_gram284_checked

def box19941_12_gram242 : Tree 12 := .split 25 0x3210725361532153603265718230213063206120321061532153605275326032502121303210215332102153b35121303210 4 11 (113126662309777) box19941_12_gram243 box19941_12_gram278
theorem box19941_12_gram242_checked : box19941_12_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram242_run box19941_12_gram242_left_eq box19941_12_gram242_right_eq box19941_12_gram243_checked box19941_12_gram278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
