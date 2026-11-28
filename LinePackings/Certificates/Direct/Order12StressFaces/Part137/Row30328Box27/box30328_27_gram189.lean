module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram131_right.bind (run row30328Orientation.signs 4 0xa8b7876565a7ba75))).map Grid.toRows)
private def box30328_27_gram189_run0 : Option (Grid 12) := box30328_27_gram189_run0Rows.map Grid.ofRows
private theorem box30328_27_gram189_run0_eq : (box30328_27_gram131_right.bind (run row30328Orientation.signs 4 0xa8b7876565a7ba75)) = box30328_27_gram189_run0 := by decide +kernel

private theorem box30328_27_gram189_run : box30328_27_gram131_right.bind (run row30328Orientation.signs 4 0xa8b7876565a7ba75) = box30328_27_gram189_run0 :=
  box30328_27_gram189_run0_eq

private def box30328_27_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram189_run0 0 0 0 7 (163777510561230) false).map Grid.toRows)
private def box30328_27_gram189_left : Option (Grid 12) := box30328_27_gram189_leftRows.map Grid.ofRows
private theorem box30328_27_gram189_left_eq : splitChild? row30328Orientation.signs box30328_27_gram189_run0 0 0 0 7 (163777510561230) false = box30328_27_gram189_left := by decide +kernel

private def box30328_27_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram189_run0 0 0 0 7 (163777510561230) true).map Grid.toRows)
private def box30328_27_gram189_right : Option (Grid 12) := box30328_27_gram189_rightRows.map Grid.ofRows
private theorem box30328_27_gram189_right_eq : splitChild? row30328Orientation.signs box30328_27_gram189_run0 0 0 0 7 (163777510561230) true = box30328_27_gram189_right := by decide +kernel

private def box30328_27_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram189_left.bind (run row30328Orientation.signs 5 0x53a78073a372a0723270))).map Grid.toRows)
private def box30328_27_gram190_run0 : Option (Grid 12) := box30328_27_gram190_run0Rows.map Grid.ofRows
private theorem box30328_27_gram190_run0_eq : (box30328_27_gram189_left.bind (run row30328Orientation.signs 5 0x53a78073a372a0723270)) = box30328_27_gram190_run0 := by decide +kernel

private theorem box30328_27_gram190_run : box30328_27_gram189_left.bind (run row30328Orientation.signs 5 0x53a78073a372a0723270) = box30328_27_gram190_run0 :=
  box30328_27_gram190_run0_eq

private def box30328_27_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram190_run0 0 0 0 5 (73412560012546) false).map Grid.toRows)
private def box30328_27_gram190_left : Option (Grid 12) := box30328_27_gram190_leftRows.map Grid.ofRows
private theorem box30328_27_gram190_left_eq : splitChild? row30328Orientation.signs box30328_27_gram190_run0 0 0 0 5 (73412560012546) false = box30328_27_gram190_left := by decide +kernel

private def box30328_27_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram190_run0 0 0 0 5 (73412560012546) true).map Grid.toRows)
private def box30328_27_gram190_right : Option (Grid 12) := box30328_27_gram190_rightRows.map Grid.ofRows
private theorem box30328_27_gram190_right_eq : splitChild? row30328Orientation.signs box30328_27_gram190_run0 0 0 0 5 (73412560012546) true = box30328_27_gram190_right := by decide +kernel

private def box30328_27_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram190_left.bind (run row30328Orientation.signs 24 0x50b770b5b0757583708353215021538031808750815021503120b0a7a085ba75a87575838073b0515021875021505320))).map Grid.toRows)
private def box30328_27_gram191_run0 : Option (Grid 12) := box30328_27_gram191_run0Rows.map Grid.ofRows
private theorem box30328_27_gram191_run0_eq : (box30328_27_gram190_left.bind (run row30328Orientation.signs 24 0x50b770b5b0757583708353215021538031808750815021503120b0a7a085ba75a87575838073b0515021875021505320)) = box30328_27_gram191_run0 := by decide +kernel

private theorem box30328_27_gram191_run : box30328_27_gram190_left.bind (run row30328Orientation.signs 24 0x50b770b5b0757583708353215021538031808750815021503120b0a7a085ba75a87575838073b0515021875021505320) = box30328_27_gram191_run0 :=
  box30328_27_gram191_run0_eq

def box30328_27_gram191 : Tree 12 := .close 24 0x50b770b5b0757583708353215021538031808750815021503120b0a7a085ba75a87575838073b0515021875021505320
private theorem box30328_27_gram191_checked : box30328_27_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram190_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram191_run (by decide +kernel)

private theorem box30328_27_gram192_run : box30328_27_gram190_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram190_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram190_right

private def box30328_27_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram190_right 0 0 5 7 (-90521301504966) false).map Grid.toRows)
private def box30328_27_gram192_left : Option (Grid 12) := box30328_27_gram192_leftRows.map Grid.ofRows
private theorem box30328_27_gram192_left_eq : splitChild? row30328Orientation.signs box30328_27_gram190_right 0 0 5 7 (-90521301504966) false = box30328_27_gram192_left := by decide +kernel

private def box30328_27_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram190_right 0 0 5 7 (-90521301504966) true).map Grid.toRows)
private def box30328_27_gram192_right : Option (Grid 12) := box30328_27_gram192_rightRows.map Grid.ofRows
private theorem box30328_27_gram192_right_eq : splitChild? row30328Orientation.signs box30328_27_gram190_right 0 0 5 7 (-90521301504966) true = box30328_27_gram192_right := by decide +kernel

private def box30328_27_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram192_left.bind (run row30328Orientation.signs 8 0x8073a8b78675876565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_27_gram193_run0 : Option (Grid 12) := box30328_27_gram193_run0Rows.map Grid.ofRows
private theorem box30328_27_gram193_run0_eq : (box30328_27_gram192_left.bind (run row30328Orientation.signs 8 0x8073a8b78675876565b7b3a7b2a6ba75)) = box30328_27_gram193_run0 := by decide +kernel

private theorem box30328_27_gram193_run : box30328_27_gram192_left.bind (run row30328Orientation.signs 8 0x8073a8b78675876565b7b3a7b2a6ba75) = box30328_27_gram193_run0 :=
  box30328_27_gram193_run0_eq

private def box30328_27_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram193_run0 0 0 0 5 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram193_left : Option (Grid 12) := box30328_27_gram193_leftRows.map Grid.ofRows
private theorem box30328_27_gram193_left_eq : splitChild? row30328Orientation.signs box30328_27_gram193_run0 0 0 0 5 (96003797649717) false = box30328_27_gram193_left := by decide +kernel

private def box30328_27_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram193_run0 0 0 0 5 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram193_right : Option (Grid 12) := box30328_27_gram193_rightRows.map Grid.ofRows
private theorem box30328_27_gram193_right_eq : splitChild? row30328Orientation.signs box30328_27_gram193_run0 0 0 0 5 (96003797649717) true = box30328_27_gram193_right := by decide +kernel

private def box30328_27_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram193_left.bind (run row30328Orientation.signs 22 0x76327251713063203120321060b8b0a7a0858073718031808750865081503120a8b78073b052605287502150))).map Grid.toRows)
private def box30328_27_gram194_run0 : Option (Grid 12) := box30328_27_gram194_run0Rows.map Grid.ofRows
private theorem box30328_27_gram194_run0_eq : (box30328_27_gram193_left.bind (run row30328Orientation.signs 22 0x76327251713063203120321060b8b0a7a0858073718031808750865081503120a8b78073b052605287502150)) = box30328_27_gram194_run0 := by decide +kernel

private theorem box30328_27_gram194_run : box30328_27_gram193_left.bind (run row30328Orientation.signs 22 0x76327251713063203120321060b8b0a7a0858073718031808750865081503120a8b78073b052605287502150) = box30328_27_gram194_run0 :=
  box30328_27_gram194_run0_eq

def box30328_27_gram194 : Tree 12 := .close 22 0x76327251713063203120321060b8b0a7a0858073718031808750865081503120a8b78073b052605287502150
private theorem box30328_27_gram194_checked : box30328_27_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram193_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram194_run (by decide +kernel)

private def box30328_27_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram193_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_27_gram195_run0 : Option (Grid 12) := box30328_27_gram195_run0Rows.map Grid.ofRows
private theorem box30328_27_gram195_run0_eq : (box30328_27_gram193_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_27_gram195_run0 := by decide +kernel

private theorem box30328_27_gram195_run : box30328_27_gram193_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_27_gram195_run0 :=
  box30328_27_gram195_run0_eq

private def box30328_27_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram195_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram195_left : Option (Grid 12) := box30328_27_gram195_leftRows.map Grid.ofRows
private theorem box30328_27_gram195_left_eq : splitChild? row30328Orientation.signs box30328_27_gram195_run0 0 0 0 7 (141186272924059) false = box30328_27_gram195_left := by decide +kernel

private def box30328_27_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram195_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram195_right : Option (Grid 12) := box30328_27_gram195_rightRows.map Grid.ofRows
private theorem box30328_27_gram195_right_eq : splitChild? row30328Orientation.signs box30328_27_gram195_run0 0 0 0 7 (141186272924059) true = box30328_27_gram195_right := by decide +kernel

private def box30328_27_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram195_left.bind (run row30328Orientation.signs 18 0x765161b06580718065708750765081506520612060b8b0a7a085a8758073607287507120))).map Grid.toRows)
private def box30328_27_gram196_run0 : Option (Grid 12) := box30328_27_gram196_run0Rows.map Grid.ofRows
private theorem box30328_27_gram196_run0_eq : (box30328_27_gram195_left.bind (run row30328Orientation.signs 18 0x765161b06580718065708750765081506520612060b8b0a7a085a8758073607287507120)) = box30328_27_gram196_run0 := by decide +kernel

private theorem box30328_27_gram196_run : box30328_27_gram195_left.bind (run row30328Orientation.signs 18 0x765161b06580718065708750765081506520612060b8b0a7a085a8758073607287507120) = box30328_27_gram196_run0 :=
  box30328_27_gram196_run0_eq

def box30328_27_gram196 : Tree 12 := .close 18 0x765161b06580718065708750765081506520612060b8b0a7a085a8758073607287507120
private theorem box30328_27_gram196_checked : box30328_27_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram196_run (by decide +kernel)

private def box30328_27_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram195_right.bind (run row30328Orientation.signs 12 0x70636372605263b86587b3878753532053a7a37232707230))).map Grid.toRows)
private def box30328_27_gram197_run0 : Option (Grid 12) := box30328_27_gram197_run0Rows.map Grid.ofRows
private theorem box30328_27_gram197_run0_eq : (box30328_27_gram195_right.bind (run row30328Orientation.signs 12 0x70636372605263b86587b3878753532053a7a37232707230)) = box30328_27_gram197_run0 := by decide +kernel

private theorem box30328_27_gram197_run : box30328_27_gram195_right.bind (run row30328Orientation.signs 12 0x70636372605263b86587b3878753532053a7a37232707230) = box30328_27_gram197_run0 :=
  box30328_27_gram197_run0_eq

def box30328_27_gram197 : Tree 12 := .close 12 0x70636372605263b86587b3878753532053a7a37232707230
private theorem box30328_27_gram197_checked : box30328_27_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram195_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram197_run (by decide +kernel)

def box30328_27_gram195 : Tree 12 := .split 2 0xb0522150 0 7 (141186272924059) box30328_27_gram196 box30328_27_gram197
private theorem box30328_27_gram195_checked : box30328_27_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram195_run box30328_27_gram195_left_eq box30328_27_gram195_right_eq box30328_27_gram196_checked box30328_27_gram197_checked

def box30328_27_gram193 : Tree 12 := .split 8 0x8073a8b78675876565b7b3a7b2a6ba75 0 5 (96003797649717) box30328_27_gram194 box30328_27_gram195
private theorem box30328_27_gram193_checked : box30328_27_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram192_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram193_run box30328_27_gram193_left_eq box30328_27_gram193_right_eq box30328_27_gram194_checked box30328_27_gram195_checked

private def box30328_27_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram192_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_27_gram198_run0 : Option (Grid 12) := box30328_27_gram198_run0Rows.map Grid.ofRows
private theorem box30328_27_gram198_run0_eq : (box30328_27_gram192_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_27_gram198_run0 := by decide +kernel

private theorem box30328_27_gram198_run : box30328_27_gram192_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_27_gram198_run0 :=
  box30328_27_gram198_run0_eq

def box30328_27_gram198 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_27_gram198_checked : box30328_27_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram198_run (by decide +kernel)

def box30328_27_gram192 : Tree 12 := .split 0 0x0 5 7 (-90521301504966) box30328_27_gram193 box30328_27_gram198
private theorem box30328_27_gram192_checked : box30328_27_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram190_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram192_run box30328_27_gram192_left_eq box30328_27_gram192_right_eq box30328_27_gram193_checked box30328_27_gram198_checked

def box30328_27_gram190 : Tree 12 := .split 5 0x53a78073a372a0723270 0 5 (73412560012546) box30328_27_gram191 box30328_27_gram192
private theorem box30328_27_gram190_checked : box30328_27_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram189_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram190_run box30328_27_gram190_left_eq box30328_27_gram190_right_eq box30328_27_gram191_checked box30328_27_gram192_checked

private def box30328_27_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram189_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_27_gram199_run0 : Option (Grid 12) := box30328_27_gram199_run0Rows.map Grid.ofRows
private theorem box30328_27_gram199_run0_eq : (box30328_27_gram189_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_27_gram199_run0 := by decide +kernel

private theorem box30328_27_gram199_run : box30328_27_gram189_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_27_gram199_run0 :=
  box30328_27_gram199_run0_eq

def box30328_27_gram199 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_27_gram199_checked : box30328_27_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram199_run (by decide +kernel)

def box30328_27_gram189 : Tree 12 := .split 4 0xa8b7876565a7ba75 0 7 (163777510561230) box30328_27_gram190 box30328_27_gram199
theorem box30328_27_gram189_checked : box30328_27_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram131_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram189_run box30328_27_gram189_left_eq box30328_27_gram189_right_eq box30328_27_gram190_checked box30328_27_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
