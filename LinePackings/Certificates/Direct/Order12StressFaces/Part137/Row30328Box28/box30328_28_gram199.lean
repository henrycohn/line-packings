module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram141_right.bind (run row30328Orientation.signs 5 0x75a6a8b7876565a7ba75))).map Grid.toRows)
private def box30328_28_gram199_run0 : Option (Grid 12) := box30328_28_gram199_run0Rows.map Grid.ofRows
private theorem box30328_28_gram199_run0_eq : (box30328_28_gram141_right.bind (run row30328Orientation.signs 5 0x75a6a8b7876565a7ba75)) = box30328_28_gram199_run0 := by decide +kernel

private theorem box30328_28_gram199_run : box30328_28_gram141_right.bind (run row30328Orientation.signs 5 0x75a6a8b7876565a7ba75) = box30328_28_gram199_run0 :=
  box30328_28_gram199_run0_eq

private def box30328_28_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram199_run0 0 0 0 7 (164053118406456) false).map Grid.toRows)
private def box30328_28_gram199_left : Option (Grid 12) := box30328_28_gram199_leftRows.map Grid.ofRows
private theorem box30328_28_gram199_left_eq : splitChild? row30328Orientation.signs box30328_28_gram199_run0 0 0 0 7 (164053118406456) false = box30328_28_gram199_left := by decide +kernel

private def box30328_28_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram199_run0 0 0 0 7 (164053118406456) true).map Grid.toRows)
private def box30328_28_gram199_right : Option (Grid 12) := box30328_28_gram199_rightRows.map Grid.ofRows
private theorem box30328_28_gram199_right_eq : splitChild? row30328Orientation.signs box30328_28_gram199_run0 0 0 0 7 (164053118406456) true = box30328_28_gram199_right := by decide +kernel

private def box30328_28_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram199_left.bind (run row30328Orientation.signs 5 0x53a78073a372a0723270))).map Grid.toRows)
private def box30328_28_gram200_run0 : Option (Grid 12) := box30328_28_gram200_run0Rows.map Grid.ofRows
private theorem box30328_28_gram200_run0_eq : (box30328_28_gram199_left.bind (run row30328Orientation.signs 5 0x53a78073a372a0723270)) = box30328_28_gram200_run0 := by decide +kernel

private theorem box30328_28_gram200_run : box30328_28_gram199_left.bind (run row30328Orientation.signs 5 0x53a78073a372a0723270) = box30328_28_gram200_run0 :=
  box30328_28_gram200_run0_eq

private def box30328_28_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram200_run0 0 0 0 5 (73869947641292) false).map Grid.toRows)
private def box30328_28_gram200_left : Option (Grid 12) := box30328_28_gram200_leftRows.map Grid.ofRows
private theorem box30328_28_gram200_left_eq : splitChild? row30328Orientation.signs box30328_28_gram200_run0 0 0 0 5 (73869947641292) false = box30328_28_gram200_left := by decide +kernel

private def box30328_28_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram200_run0 0 0 0 5 (73869947641292) true).map Grid.toRows)
private def box30328_28_gram200_right : Option (Grid 12) := box30328_28_gram200_rightRows.map Grid.ofRows
private theorem box30328_28_gram200_right_eq : splitChild? row30328Orientation.signs box30328_28_gram200_run0 0 0 0 5 (73869947641292) true = box30328_28_gram200_right := by decide +kernel

private def box30328_28_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram200_left.bind (run row30328Orientation.signs 27 0x50b7b0a7a0b570b5ba75b0757583708353215021538031808750815021503120b0a7a085ba75a87575838073b0515021875021505320))).map Grid.toRows)
private def box30328_28_gram201_run0 : Option (Grid 12) := box30328_28_gram201_run0Rows.map Grid.ofRows
private theorem box30328_28_gram201_run0_eq : (box30328_28_gram200_left.bind (run row30328Orientation.signs 27 0x50b7b0a7a0b570b5ba75b0757583708353215021538031808750815021503120b0a7a085ba75a87575838073b0515021875021505320)) = box30328_28_gram201_run0 := by decide +kernel

private theorem box30328_28_gram201_run : box30328_28_gram200_left.bind (run row30328Orientation.signs 27 0x50b7b0a7a0b570b5ba75b0757583708353215021538031808750815021503120b0a7a085ba75a87575838073b0515021875021505320) = box30328_28_gram201_run0 :=
  box30328_28_gram201_run0_eq

def box30328_28_gram201 : Tree 12 := .close 27 0x50b7b0a7a0b570b5ba75b0757583708353215021538031808750815021503120b0a7a085ba75a87575838073b0515021875021505320
private theorem box30328_28_gram201_checked : box30328_28_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram201_run (by decide +kernel)

private theorem box30328_28_gram202_run : box30328_28_gram200_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram200_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram200_right

private def box30328_28_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram200_right 0 0 5 7 (-91432236094843) false).map Grid.toRows)
private def box30328_28_gram202_left : Option (Grid 12) := box30328_28_gram202_leftRows.map Grid.ofRows
private theorem box30328_28_gram202_left_eq : splitChild? row30328Orientation.signs box30328_28_gram200_right 0 0 5 7 (-91432236094843) false = box30328_28_gram202_left := by decide +kernel

private def box30328_28_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram200_right 0 0 5 7 (-91432236094843) true).map Grid.toRows)
private def box30328_28_gram202_right : Option (Grid 12) := box30328_28_gram202_rightRows.map Grid.ofRows
private theorem box30328_28_gram202_right_eq : splitChild? row30328Orientation.signs box30328_28_gram200_right 0 0 5 7 (-91432236094843) true = box30328_28_gram202_right := by decide +kernel

private def box30328_28_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram202_left.bind (run row30328Orientation.signs 6 0x8073876565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_28_gram203_run0 : Option (Grid 12) := box30328_28_gram203_run0Rows.map Grid.ofRows
private theorem box30328_28_gram203_run0_eq : (box30328_28_gram202_left.bind (run row30328Orientation.signs 6 0x8073876565b7b3a7b2a6ba75)) = box30328_28_gram203_run0 := by decide +kernel

private theorem box30328_28_gram203_run : box30328_28_gram202_left.bind (run row30328Orientation.signs 6 0x8073876565b7b3a7b2a6ba75) = box30328_28_gram203_run0 :=
  box30328_28_gram203_run0_eq

private def box30328_28_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram203_run0 0 0 0 5 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram203_left : Option (Grid 12) := box30328_28_gram203_leftRows.map Grid.ofRows
private theorem box30328_28_gram203_left_eq : splitChild? row30328Orientation.signs box30328_28_gram203_run0 0 0 0 5 (96415740332583) false = box30328_28_gram203_left := by decide +kernel

private def box30328_28_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram203_run0 0 0 0 5 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram203_right : Option (Grid 12) := box30328_28_gram203_rightRows.map Grid.ofRows
private theorem box30328_28_gram203_right_eq : splitChild? row30328Orientation.signs box30328_28_gram203_run0 0 0 0 5 (96415740332583) true = box30328_28_gram203_right := by decide +kernel

private def box30328_28_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram203_left.bind (run row30328Orientation.signs 23 0x7632725171807130632081203120321060b8b0a782b6a085807331808750865081503120a8b78073b05287502150))).map Grid.toRows)
private def box30328_28_gram204_run0 : Option (Grid 12) := box30328_28_gram204_run0Rows.map Grid.ofRows
private theorem box30328_28_gram204_run0_eq : (box30328_28_gram203_left.bind (run row30328Orientation.signs 23 0x7632725171807130632081203120321060b8b0a782b6a085807331808750865081503120a8b78073b05287502150)) = box30328_28_gram204_run0 := by decide +kernel

private theorem box30328_28_gram204_run : box30328_28_gram203_left.bind (run row30328Orientation.signs 23 0x7632725171807130632081203120321060b8b0a782b6a085807331808750865081503120a8b78073b05287502150) = box30328_28_gram204_run0 :=
  box30328_28_gram204_run0_eq

def box30328_28_gram204 : Tree 12 := .close 23 0x7632725171807130632081203120321060b8b0a782b6a085807331808750865081503120a8b78073b05287502150
private theorem box30328_28_gram204_checked : box30328_28_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram203_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram204_run (by decide +kernel)

private def box30328_28_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram203_right.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_28_gram205_run0 : Option (Grid 12) := box30328_28_gram205_run0Rows.map Grid.ofRows
private theorem box30328_28_gram205_run0_eq : (box30328_28_gram203_right.bind (run row30328Orientation.signs 1 0xb052)) = box30328_28_gram205_run0 := by decide +kernel

private theorem box30328_28_gram205_run : box30328_28_gram203_right.bind (run row30328Orientation.signs 1 0xb052) = box30328_28_gram205_run0 :=
  box30328_28_gram205_run0_eq

private def box30328_28_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram205_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram205_left : Option (Grid 12) := box30328_28_gram205_leftRows.map Grid.ofRows
private theorem box30328_28_gram205_left_eq : splitChild? row30328Orientation.signs box30328_28_gram205_run0 0 0 0 7 (141507325715165) false = box30328_28_gram205_left := by decide +kernel

private def box30328_28_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram205_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram205_right : Option (Grid 12) := box30328_28_gram205_rightRows.map Grid.ofRows
private theorem box30328_28_gram205_right_eq : splitChild? row30328Orientation.signs box30328_28_gram205_run0 0 0 0 7 (141507325715165) true = box30328_28_gram205_right := by decide +kernel

private def box30328_28_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram205_left.bind (run row30328Orientation.signs 17 0x60b8b0a7a0858073607272a0a860875086508730a8b7a0b760758073a07260728750))).map Grid.toRows)
private def box30328_28_gram206_run0 : Option (Grid 12) := box30328_28_gram206_run0Rows.map Grid.ofRows
private theorem box30328_28_gram206_run0_eq : (box30328_28_gram205_left.bind (run row30328Orientation.signs 17 0x60b8b0a7a0858073607272a0a860875086508730a8b7a0b760758073a07260728750)) = box30328_28_gram206_run0 := by decide +kernel

private theorem box30328_28_gram206_run : box30328_28_gram205_left.bind (run row30328Orientation.signs 17 0x60b8b0a7a0858073607272a0a860875086508730a8b7a0b760758073a07260728750) = box30328_28_gram206_run0 :=
  box30328_28_gram206_run0_eq

def box30328_28_gram206 : Tree 12 := .close 17 0x60b8b0a7a0858073607272a0a860875086508730a8b7a0b760758073a07260728750
private theorem box30328_28_gram206_checked : box30328_28_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram206_run (by decide +kernel)

private def box30328_28_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram205_right.bind (run row30328Orientation.signs 12 0x706363b8b38786758753532053a7a3726372607232707230))).map Grid.toRows)
private def box30328_28_gram207_run0 : Option (Grid 12) := box30328_28_gram207_run0Rows.map Grid.ofRows
private theorem box30328_28_gram207_run0_eq : (box30328_28_gram205_right.bind (run row30328Orientation.signs 12 0x706363b8b38786758753532053a7a3726372607232707230)) = box30328_28_gram207_run0 := by decide +kernel

private theorem box30328_28_gram207_run : box30328_28_gram205_right.bind (run row30328Orientation.signs 12 0x706363b8b38786758753532053a7a3726372607232707230) = box30328_28_gram207_run0 :=
  box30328_28_gram207_run0_eq

def box30328_28_gram207 : Tree 12 := .close 12 0x706363b8b38786758753532053a7a3726372607232707230
private theorem box30328_28_gram207_checked : box30328_28_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram207_run (by decide +kernel)

def box30328_28_gram205 : Tree 12 := .split 1 0xb052 0 7 (141507325715165) box30328_28_gram206 box30328_28_gram207
private theorem box30328_28_gram205_checked : box30328_28_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram203_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram205_run box30328_28_gram205_left_eq box30328_28_gram205_right_eq box30328_28_gram206_checked box30328_28_gram207_checked

def box30328_28_gram203 : Tree 12 := .split 6 0x8073876565b7b3a7b2a6ba75 0 5 (96415740332583) box30328_28_gram204 box30328_28_gram205
private theorem box30328_28_gram203_checked : box30328_28_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram202_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram203_run box30328_28_gram203_left_eq box30328_28_gram203_right_eq box30328_28_gram204_checked box30328_28_gram205_checked

private def box30328_28_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram202_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_28_gram208_run0 : Option (Grid 12) := box30328_28_gram208_run0Rows.map Grid.ofRows
private theorem box30328_28_gram208_run0_eq : (box30328_28_gram202_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_28_gram208_run0 := by decide +kernel

private theorem box30328_28_gram208_run : box30328_28_gram202_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_28_gram208_run0 :=
  box30328_28_gram208_run0_eq

def box30328_28_gram208 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_28_gram208_checked : box30328_28_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram208_run (by decide +kernel)

def box30328_28_gram202 : Tree 12 := .split 0 0x0 5 7 (-91432236094843) box30328_28_gram203 box30328_28_gram208
private theorem box30328_28_gram202_checked : box30328_28_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram200_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram202_run box30328_28_gram202_left_eq box30328_28_gram202_right_eq box30328_28_gram203_checked box30328_28_gram208_checked

def box30328_28_gram200 : Tree 12 := .split 5 0x53a78073a372a0723270 0 5 (73869947641292) box30328_28_gram201 box30328_28_gram202
private theorem box30328_28_gram200_checked : box30328_28_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram200_run box30328_28_gram200_left_eq box30328_28_gram200_right_eq box30328_28_gram201_checked box30328_28_gram202_checked

private def box30328_28_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram199_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_28_gram209_run0 : Option (Grid 12) := box30328_28_gram209_run0Rows.map Grid.ofRows
private theorem box30328_28_gram209_run0_eq : (box30328_28_gram199_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_28_gram209_run0 := by decide +kernel

private theorem box30328_28_gram209_run : box30328_28_gram199_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_28_gram209_run0 :=
  box30328_28_gram209_run0_eq

def box30328_28_gram209 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_28_gram209_checked : box30328_28_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram199_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram209_run (by decide +kernel)

def box30328_28_gram199 : Tree 12 := .split 5 0x75a6a8b7876565a7ba75 0 7 (164053118406456) box30328_28_gram200 box30328_28_gram209
theorem box30328_28_gram199_checked : box30328_28_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram141_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram199_run box30328_28_gram199_left_eq box30328_28_gram199_right_eq box30328_28_gram200_checked box30328_28_gram209_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
