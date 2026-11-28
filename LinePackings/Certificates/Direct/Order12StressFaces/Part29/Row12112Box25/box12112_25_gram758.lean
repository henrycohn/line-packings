module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram726_right.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_25_gram758_run0 : Option (Grid 12) := box12112_25_gram758_run0Rows.map Grid.ofRows
private theorem box12112_25_gram758_run0_eq : (box12112_25_gram726_right.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_25_gram758_run0 := by decide +kernel

private theorem box12112_25_gram758_run : box12112_25_gram726_right.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_25_gram758_run0 :=
  box12112_25_gram758_run0_eq

private def box12112_25_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram758_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram758_left : Option (Grid 12) := box12112_25_gram758_leftRows.map Grid.ofRows
private theorem box12112_25_gram758_left_eq : splitChild? row12112Orientation.signs box12112_25_gram758_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram758_left := by decide +kernel

private def box12112_25_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram758_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram758_right : Option (Grid 12) := box12112_25_gram758_rightRows.map Grid.ofRows
private theorem box12112_25_gram758_right_eq : splitChild? row12112Orientation.signs box12112_25_gram758_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram758_right := by decide +kernel

private theorem box12112_25_gram759_run : box12112_25_gram758_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram758_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram758_left

private def box12112_25_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram758_left 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram759_left : Option (Grid 12) := box12112_25_gram759_leftRows.map Grid.ofRows
private theorem box12112_25_gram759_left_eq : splitChild? row12112Orientation.signs box12112_25_gram758_left 0 0 2 3 (65117759929233) false = box12112_25_gram759_left := by decide +kernel

private def box12112_25_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram758_left 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram759_right : Option (Grid 12) := box12112_25_gram759_rightRows.map Grid.ofRows
private theorem box12112_25_gram759_right_eq : splitChild? row12112Orientation.signs box12112_25_gram758_left 0 0 2 3 (65117759929233) true = box12112_25_gram759_right := by decide +kernel

private def box12112_25_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram759_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37292717285b263b372752172857521728572837183b263b1628152813251322130))).map Grid.toRows)
private def box12112_25_gram760_run0 : Option (Grid 12) := box12112_25_gram760_run0Rows.map Grid.ofRows
private theorem box12112_25_gram760_run0_eq : (box12112_25_gram759_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37292717285b263b372752172857521728572837183b263b1628152813251322130)) = box12112_25_gram760_run0 := by decide +kernel

private theorem box12112_25_gram760_run : box12112_25_gram759_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37292717285b263b372752172857521728572837183b263b1628152813251322130) = box12112_25_gram760_run0 :=
  box12112_25_gram760_run0_eq

private def box12112_25_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram760_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram760_left : Option (Grid 12) := box12112_25_gram760_leftRows.map Grid.ofRows
private theorem box12112_25_gram760_left_eq : splitChild? row12112Orientation.signs box12112_25_gram760_run0 0 0 3 6 (55104310989342) false = box12112_25_gram760_left := by decide +kernel

private def box12112_25_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram760_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram760_right : Option (Grid 12) := box12112_25_gram760_rightRows.map Grid.ofRows
private theorem box12112_25_gram760_right_eq : splitChild? row12112Orientation.signs box12112_25_gram760_run0 0 0 3 6 (55104310989342) true = box12112_25_gram760_right := by decide +kernel

private def box12112_25_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram760_left.bind (run row12112Orientation.signs 32 0x21ba21b7a1b6b1a57285a194758391837183b563b263a653a1528152a251a941b521a321532151bab1a5b563b372a152b132a2b1a251a341b321b1a5b563b263b372a152b132a2b14391b321b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132a1949183b263b37293626532))).map Grid.toRows)
private def box12112_25_gram761_run0 : Option (Grid 12) := box12112_25_gram761_run0Rows.map Grid.ofRows
private theorem box12112_25_gram761_run0_eq : (box12112_25_gram760_left.bind (run row12112Orientation.signs 32 0x21ba21b7a1b6b1a57285a194758391837183b563b263a653a1528152a251a941b521a321532151bab1a5b563b372a152b132a2b1a251a341b321b1a5b563b263b372a152b132a2b14391b321b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132a1949183b263b37293626532)) = box12112_25_gram761_run0 := by decide +kernel

private def box12112_25_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram761_run0.bind (run row12112Orientation.signs 25 0x21ba21b7a1b6b1a57285a194758391837183b563b263a653a1528152a251a941b521a321532151bab1a5b563b372a152b132))).map Grid.toRows)
private def box12112_25_gram761_run32 : Option (Grid 12) := box12112_25_gram761_run32Rows.map Grid.ofRows
private theorem box12112_25_gram761_run32_eq : (box12112_25_gram761_run0.bind (run row12112Orientation.signs 25 0x21ba21b7a1b6b1a57285a194758391837183b563b263a653a1528152a251a941b521a321532151bab1a5b563b372a152b132)) = box12112_25_gram761_run32 := by decide +kernel

private theorem box12112_25_gram761_run : box12112_25_gram760_left.bind (run row12112Orientation.signs 57 0x21ba21b7a1b6b1a57285a194758391837183b563b263a653a1528152a251a941b521a321532151bab1a5b563b372a152b132a2b1a251a341b321b1a5b563b263b372a152b132a2b14391b321b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132a1949183b263b37293626532) = box12112_25_gram761_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x21ba21b7a1b6b1a57285a194758391837183b563b263a653a1528152a251a941b521a321532151bab1a5b563b372a152b132a2b1a251a341b321b1a5b563b263b372a152b132a2b14391b321b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132a1949183b263b37293626532 box12112_25_gram761_run0_eq (box12112_25_gram761_run32_eq)

def box12112_25_gram761 : Tree 12 := .close 57 0x21ba21b7a1b6b1a57285a194758391837183b563b263a653a1528152a251a941b521a321532151bab1a5b563b372a152b132a2b1a251a341b321b1a5b563b263b372a152b132a2b14391b321b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132a1949183b263b37293626532
private theorem box12112_25_gram761_checked : box12112_25_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram760_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram761_run (by decide +kernel)

private theorem box12112_25_gram762_run : box12112_25_gram760_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram760_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram760_right

private def box12112_25_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram760_right 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram762_left : Option (Grid 12) := box12112_25_gram762_leftRows.map Grid.ofRows
private theorem box12112_25_gram762_left_eq : splitChild? row12112Orientation.signs box12112_25_gram760_right 0 0 2 8 (-151885685685653) false = box12112_25_gram762_left := by decide +kernel

private def box12112_25_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram760_right 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram762_right : Option (Grid 12) := box12112_25_gram762_rightRows.map Grid.ofRows
private theorem box12112_25_gram762_right_eq : splitChild? row12112Orientation.signs box12112_25_gram760_right 0 0 2 8 (-151885685685653) true = box12112_25_gram762_right := by decide +kernel

private def box12112_25_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram762_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram763_run0 : Option (Grid 12) := box12112_25_gram763_run0Rows.map Grid.ofRows
private theorem box12112_25_gram763_run0_eq : (box12112_25_gram762_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram763_run0 := by decide +kernel

private theorem box12112_25_gram763_run : box12112_25_gram762_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram763_run0 :=
  box12112_25_gram763_run0_eq

def box12112_25_gram763 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram763_checked : box12112_25_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram762_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram763_run (by decide +kernel)

private def box12112_25_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram762_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_25_gram764_run0 : Option (Grid 12) := box12112_25_gram764_run0Rows.map Grid.ofRows
private theorem box12112_25_gram764_run0_eq : (box12112_25_gram762_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263b3727285b263)) = box12112_25_gram764_run0 := by decide +kernel

private theorem box12112_25_gram764_run : box12112_25_gram762_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263b3727285b263) = box12112_25_gram764_run0 :=
  box12112_25_gram764_run0_eq

private def box12112_25_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram764_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram764_left : Option (Grid 12) := box12112_25_gram764_leftRows.map Grid.ofRows
private theorem box12112_25_gram764_left_eq : splitChild? row12112Orientation.signs box12112_25_gram764_run0 0 0 2 3 (58787297332874) false = box12112_25_gram764_left := by decide +kernel

private def box12112_25_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram764_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram764_right : Option (Grid 12) := box12112_25_gram764_rightRows.map Grid.ofRows
private theorem box12112_25_gram764_right_eq : splitChild? row12112Orientation.signs box12112_25_gram764_run0 0 0 2 3 (58787297332874) true = box12112_25_gram764_right := by decide +kernel

private def box12112_25_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram764_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_25_gram765_run0 : Option (Grid 12) := box12112_25_gram765_run0Rows.map Grid.ofRows
private theorem box12112_25_gram765_run0_eq : (box12112_25_gram764_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130)) = box12112_25_gram765_run0 := by decide +kernel

private theorem box12112_25_gram765_run : box12112_25_gram764_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130) = box12112_25_gram765_run0 :=
  box12112_25_gram765_run0_eq

def box12112_25_gram765 : Tree 12 := .close 11 0xb1a5a1949183b563b37293626532b132813251322130
private theorem box12112_25_gram765_checked : box12112_25_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram764_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram765_run (by decide +kernel)

private def box12112_25_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram764_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_25_gram766_run0 : Option (Grid 12) := box12112_25_gram766_run0Rows.map Grid.ofRows
private theorem box12112_25_gram766_run0_eq : (box12112_25_gram764_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130)) = box12112_25_gram766_run0 := by decide +kernel

private theorem box12112_25_gram766_run : box12112_25_gram764_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130) = box12112_25_gram766_run0 :=
  box12112_25_gram766_run0_eq

def box12112_25_gram766 : Tree 12 := .close 13 0xb1a5a1949183b56353825182b37293626532b132813251322130
private theorem box12112_25_gram766_checked : box12112_25_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram766_run (by decide +kernel)

def box12112_25_gram764 : Tree 12 := .split 7 0xb372b263b372b263b3727285b263 2 3 (58787297332874) box12112_25_gram765 box12112_25_gram766
private theorem box12112_25_gram764_checked : box12112_25_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram762_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram764_run box12112_25_gram764_left_eq box12112_25_gram764_right_eq box12112_25_gram765_checked box12112_25_gram766_checked

def box12112_25_gram762 : Tree 12 := .split 0 0x0 2 8 (-151885685685653) box12112_25_gram763 box12112_25_gram764
private theorem box12112_25_gram762_checked : box12112_25_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram760_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram762_run box12112_25_gram762_left_eq box12112_25_gram762_right_eq box12112_25_gram763_checked box12112_25_gram764_checked

def box12112_25_gram760 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37292717285b263b372752172857521728572837183b263b1628152813251322130 3 6 (55104310989342) box12112_25_gram761 box12112_25_gram762
private theorem box12112_25_gram760_checked : box12112_25_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram759_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram760_run box12112_25_gram760_left_eq box12112_25_gram760_right_eq box12112_25_gram761_checked box12112_25_gram762_checked

private def box12112_25_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram759_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram767_run0 : Option (Grid 12) := box12112_25_gram767_run0Rows.map Grid.ofRows
private theorem box12112_25_gram767_run0_eq : (box12112_25_gram759_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram767_run0 := by decide +kernel

private theorem box12112_25_gram767_run : box12112_25_gram759_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram767_run0 :=
  box12112_25_gram767_run0_eq

def box12112_25_gram767 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram767_checked : box12112_25_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram767_run (by decide +kernel)

def box12112_25_gram759 : Tree 12 := .split 0 0x0 2 3 (65117759929233) box12112_25_gram760 box12112_25_gram767
private theorem box12112_25_gram759_checked : box12112_25_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram758_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram759_run box12112_25_gram759_left_eq box12112_25_gram759_right_eq box12112_25_gram760_checked box12112_25_gram767_checked

private def box12112_25_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram758_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_25_gram768_run0 : Option (Grid 12) := box12112_25_gram768_run0Rows.map Grid.ofRows
private theorem box12112_25_gram768_run0_eq : (box12112_25_gram758_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_25_gram768_run0 := by decide +kernel

private theorem box12112_25_gram768_run : box12112_25_gram758_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_25_gram768_run0 :=
  box12112_25_gram768_run0_eq

private def box12112_25_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram768_run0 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram768_left : Option (Grid 12) := box12112_25_gram768_leftRows.map Grid.ofRows
private theorem box12112_25_gram768_left_eq : splitChild? row12112Orientation.signs box12112_25_gram768_run0 0 0 2 3 (65117759929233) false = box12112_25_gram768_left := by decide +kernel

private def box12112_25_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram768_run0 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram768_right : Option (Grid 12) := box12112_25_gram768_rightRows.map Grid.ofRows
private theorem box12112_25_gram768_right_eq : splitChild? row12112Orientation.signs box12112_25_gram768_run0 0 0 2 3 (65117759929233) true = box12112_25_gram768_right := by decide +kernel

private def box12112_25_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram768_left.bind (run row12112Orientation.signs 5 0x92717283b16251322130))).map Grid.toRows)
private def box12112_25_gram769_run0 : Option (Grid 12) := box12112_25_gram769_run0Rows.map Grid.ofRows
private theorem box12112_25_gram769_run0_eq : (box12112_25_gram768_left.bind (run row12112Orientation.signs 5 0x92717283b16251322130)) = box12112_25_gram769_run0 := by decide +kernel

private theorem box12112_25_gram769_run : box12112_25_gram768_left.bind (run row12112Orientation.signs 5 0x92717283b16251322130) = box12112_25_gram769_run0 :=
  box12112_25_gram769_run0_eq

private def box12112_25_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram769_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram769_left : Option (Grid 12) := box12112_25_gram769_leftRows.map Grid.ofRows
private theorem box12112_25_gram769_left_eq : splitChild? row12112Orientation.signs box12112_25_gram769_run0 0 0 3 6 (55104310989342) false = box12112_25_gram769_left := by decide +kernel

private def box12112_25_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram769_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram769_right : Option (Grid 12) := box12112_25_gram769_rightRows.map Grid.ofRows
private theorem box12112_25_gram769_right_eq : splitChild? row12112Orientation.signs box12112_25_gram769_run0 0 0 3 6 (55104310989342) true = box12112_25_gram769_right := by decide +kernel

private def box12112_25_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram769_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b37272857563b263b3727285a19476837563b263916265326132))).map Grid.toRows)
private def box12112_25_gram770_run0 : Option (Grid 12) := box12112_25_gram770_run0Rows.map Grid.ofRows
private theorem box12112_25_gram770_run0_eq : (box12112_25_gram769_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b37272857563b263b3727285a19476837563b263916265326132)) = box12112_25_gram770_run0 := by decide +kernel

private theorem box12112_25_gram770_run : box12112_25_gram769_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b37272857563b263b3727285a19476837563b263916265326132) = box12112_25_gram770_run0 :=
  box12112_25_gram770_run0_eq

private def box12112_25_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram770_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram770_left : Option (Grid 12) := box12112_25_gram770_leftRows.map Grid.ofRows
private theorem box12112_25_gram770_left_eq : splitChild? row12112Orientation.signs box12112_25_gram770_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram770_left := by decide +kernel

private def box12112_25_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram770_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram770_right : Option (Grid 12) := box12112_25_gram770_rightRows.map Grid.ofRows
private theorem box12112_25_gram770_right_eq : splitChild? row12112Orientation.signs box12112_25_gram770_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram770_right := by decide +kernel

private def box12112_25_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram770_left.bind (run row12112Orientation.signs 13 0x7285b263b37275217285b263b372713275217285713275217283))).map Grid.toRows)
private def box12112_25_gram771_run0 : Option (Grid 12) := box12112_25_gram771_run0Rows.map Grid.ofRows
private theorem box12112_25_gram771_run0_eq : (box12112_25_gram770_left.bind (run row12112Orientation.signs 13 0x7285b263b37275217285b263b372713275217285713275217283)) = box12112_25_gram771_run0 := by decide +kernel

private theorem box12112_25_gram771_run : box12112_25_gram770_left.bind (run row12112Orientation.signs 13 0x7285b263b37275217285b263b372713275217285713275217283) = box12112_25_gram771_run0 :=
  box12112_25_gram771_run0_eq

private def box12112_25_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram771_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram771_left : Option (Grid 12) := box12112_25_gram771_leftRows.map Grid.ofRows
private theorem box12112_25_gram771_left_eq : splitChild? row12112Orientation.signs box12112_25_gram771_run0 0 0 2 3 (58787297332874) false = box12112_25_gram771_left := by decide +kernel

private def box12112_25_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram771_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram771_right : Option (Grid 12) := box12112_25_gram771_rightRows.map Grid.ofRows
private theorem box12112_25_gram771_right_eq : splitChild? row12112Orientation.signs box12112_25_gram771_run0 0 0 2 3 (58787297332874) true = box12112_25_gram771_right := by decide +kernel

private def box12112_25_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram771_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b37291626532b132613251322130))).map Grid.toRows)
private def box12112_25_gram772_run0 : Option (Grid 12) := box12112_25_gram772_run0Rows.map Grid.ofRows
private theorem box12112_25_gram772_run0_eq : (box12112_25_gram771_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b37291626532b132613251322130)) = box12112_25_gram772_run0 := by decide +kernel

private theorem box12112_25_gram772_run : box12112_25_gram771_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b37291626532b132613251322130) = box12112_25_gram772_run0 :=
  box12112_25_gram772_run0_eq

def box12112_25_gram772 : Tree 12 := .close 15 0xb1a2a152a2b1a25151bab1a5a194b563b37291626532b132613251322130
private theorem box12112_25_gram772_checked : box12112_25_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram771_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram772_run (by decide +kernel)

private def box12112_25_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram771_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b5639362b132813251322130))).map Grid.toRows)
private def box12112_25_gram773_run0 : Option (Grid 12) := box12112_25_gram773_run0Rows.map Grid.ofRows
private theorem box12112_25_gram773_run0_eq : (box12112_25_gram771_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b5639362b132813251322130)) = box12112_25_gram773_run0 := by decide +kernel

private theorem box12112_25_gram773_run : box12112_25_gram771_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b5639362b132813251322130) = box12112_25_gram773_run0 :=
  box12112_25_gram773_run0_eq

def box12112_25_gram773 : Tree 12 := .close 14 0xb1a2a152a2b1a25151bab1a5a1949183b5639362b132813251322130
private theorem box12112_25_gram773_checked : box12112_25_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram771_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram773_run (by decide +kernel)

def box12112_25_gram771 : Tree 12 := .split 13 0x7285b263b37275217285b263b372713275217285713275217283 2 3 (58787297332874) box12112_25_gram772 box12112_25_gram773
private theorem box12112_25_gram771_checked : box12112_25_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram770_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram771_run box12112_25_gram771_left_eq box12112_25_gram771_right_eq box12112_25_gram772_checked box12112_25_gram773_checked

private def box12112_25_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram770_right.bind (run row12112Orientation.signs 29 0xb1a5a19491838152b13251bab563b372a152b132a2b8a8b5b863b563b263b3729362b8329286b263b3728632653251327283b2635382b3728652))).map Grid.toRows)
private def box12112_25_gram774_run0 : Option (Grid 12) := box12112_25_gram774_run0Rows.map Grid.ofRows
private theorem box12112_25_gram774_run0_eq : (box12112_25_gram770_right.bind (run row12112Orientation.signs 29 0xb1a5a19491838152b13251bab563b372a152b132a2b8a8b5b863b563b263b3729362b8329286b263b3728632653251327283b2635382b3728652)) = box12112_25_gram774_run0 := by decide +kernel

private theorem box12112_25_gram774_run : box12112_25_gram770_right.bind (run row12112Orientation.signs 29 0xb1a5a19491838152b13251bab563b372a152b132a2b8a8b5b863b563b263b3729362b8329286b263b3728632653251327283b2635382b3728652) = box12112_25_gram774_run0 :=
  box12112_25_gram774_run0_eq

def box12112_25_gram774 : Tree 12 := .close 29 0xb1a5a19491838152b13251bab563b372a152b132a2b8a8b5b863b563b263b3729362b8329286b263b3728632653251327283b2635382b3728652
private theorem box12112_25_gram774_checked : box12112_25_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram770_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram774_run (by decide +kernel)

def box12112_25_gram770 : Tree 12 := .split 18 0xb263b372b263b372b263b37272857563b263b3727285a19476837563b263916265326132 2 8 (-129203739988457) box12112_25_gram771 box12112_25_gram774
private theorem box12112_25_gram770_checked : box12112_25_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram769_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram770_run box12112_25_gram770_left_eq box12112_25_gram770_right_eq box12112_25_gram771_checked box12112_25_gram774_checked

private def box12112_25_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram769_right.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b2637263b3727285a19476837563b263916265326132))).map Grid.toRows)
private def box12112_25_gram775_run0 : Option (Grid 12) := box12112_25_gram775_run0Rows.map Grid.ofRows
private theorem box12112_25_gram775_run0_eq : (box12112_25_gram769_right.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b2637263b3727285a19476837563b263916265326132)) = box12112_25_gram775_run0 := by decide +kernel

private theorem box12112_25_gram775_run : box12112_25_gram769_right.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b2637263b3727285a19476837563b263916265326132) = box12112_25_gram775_run0 :=
  box12112_25_gram775_run0_eq

private def box12112_25_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram775_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram775_left : Option (Grid 12) := box12112_25_gram775_leftRows.map Grid.ofRows
private theorem box12112_25_gram775_left_eq : splitChild? row12112Orientation.signs box12112_25_gram775_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram775_left := by decide +kernel

private def box12112_25_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram775_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram775_right : Option (Grid 12) := box12112_25_gram775_rightRows.map Grid.ofRows
private theorem box12112_25_gram775_right_eq : splitChild? row12112Orientation.signs box12112_25_gram775_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram775_right := by decide +kernel

private def box12112_25_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram775_left.bind (run row12112Orientation.signs 4 0xb263b37272857283))).map Grid.toRows)
private def box12112_25_gram776_run0 : Option (Grid 12) := box12112_25_gram776_run0Rows.map Grid.ofRows
private theorem box12112_25_gram776_run0_eq : (box12112_25_gram775_left.bind (run row12112Orientation.signs 4 0xb263b37272857283)) = box12112_25_gram776_run0 := by decide +kernel

private theorem box12112_25_gram776_run : box12112_25_gram775_left.bind (run row12112Orientation.signs 4 0xb263b37272857283) = box12112_25_gram776_run0 :=
  box12112_25_gram776_run0_eq

private def box12112_25_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram776_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram776_left : Option (Grid 12) := box12112_25_gram776_leftRows.map Grid.ofRows
private theorem box12112_25_gram776_left_eq : splitChild? row12112Orientation.signs box12112_25_gram776_run0 0 0 2 3 (58787297332874) false = box12112_25_gram776_left := by decide +kernel

private def box12112_25_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram776_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram776_right : Option (Grid 12) := box12112_25_gram776_rightRows.map Grid.ofRows
private theorem box12112_25_gram776_right_eq : splitChild? row12112Orientation.signs box12112_25_gram776_run0 0 0 2 3 (58787297332874) true = box12112_25_gram776_right := by decide +kernel

private def box12112_25_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram776_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130))).map Grid.toRows)
private def box12112_25_gram777_run0 : Option (Grid 12) := box12112_25_gram777_run0Rows.map Grid.ofRows
private theorem box12112_25_gram777_run0_eq : (box12112_25_gram776_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130)) = box12112_25_gram777_run0 := by decide +kernel

private theorem box12112_25_gram777_run : box12112_25_gram776_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130) = box12112_25_gram777_run0 :=
  box12112_25_gram777_run0_eq

def box12112_25_gram777 : Tree 12 := .close 11 0x51bab1a5a194b563b37291626532b132613251322130
private theorem box12112_25_gram777_checked : box12112_25_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram776_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram777_run (by decide +kernel)

private def box12112_25_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram776_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a194b5639162b132613251322130))).map Grid.toRows)
private def box12112_25_gram778_run0 : Option (Grid 12) := box12112_25_gram778_run0Rows.map Grid.ofRows
private theorem box12112_25_gram778_run0_eq : (box12112_25_gram776_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a194b5639162b132613251322130)) = box12112_25_gram778_run0 := by decide +kernel

private theorem box12112_25_gram778_run : box12112_25_gram776_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a194b5639162b132613251322130) = box12112_25_gram778_run0 :=
  box12112_25_gram778_run0_eq

def box12112_25_gram778 : Tree 12 := .close 13 0xb1a2a152a2b1a25151bab1a5a194b5639162b132613251322130
private theorem box12112_25_gram778_checked : box12112_25_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram776_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram778_run (by decide +kernel)

def box12112_25_gram776 : Tree 12 := .split 4 0xb263b37272857283 2 3 (58787297332874) box12112_25_gram777 box12112_25_gram778
private theorem box12112_25_gram776_checked : box12112_25_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram775_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram776_run box12112_25_gram776_left_eq box12112_25_gram776_right_eq box12112_25_gram777_checked box12112_25_gram778_checked

private def box12112_25_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram775_right.bind (run row12112Orientation.signs 27 0x51a4a1b2a1525132a2b15461a25151ba5386a1528632b132a2b8a8b5b1a5b863b563b263b3728652b832653251327283b2635382b372))).map Grid.toRows)
private def box12112_25_gram779_run0 : Option (Grid 12) := box12112_25_gram779_run0Rows.map Grid.ofRows
private theorem box12112_25_gram779_run0_eq : (box12112_25_gram775_right.bind (run row12112Orientation.signs 27 0x51a4a1b2a1525132a2b15461a25151ba5386a1528632b132a2b8a8b5b1a5b863b563b263b3728652b832653251327283b2635382b372)) = box12112_25_gram779_run0 := by decide +kernel

private theorem box12112_25_gram779_run : box12112_25_gram775_right.bind (run row12112Orientation.signs 27 0x51a4a1b2a1525132a2b15461a25151ba5386a1528632b132a2b8a8b5b1a5b863b563b263b3728652b832653251327283b2635382b372) = box12112_25_gram779_run0 :=
  box12112_25_gram779_run0_eq

def box12112_25_gram779 : Tree 12 := .close 27 0x51a4a1b2a1525132a2b15461a25151ba5386a1528632b132a2b8a8b5b1a5b863b563b263b3728652b832653251327283b2635382b372
private theorem box12112_25_gram779_checked : box12112_25_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram775_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram779_run (by decide +kernel)

def box12112_25_gram775 : Tree 12 := .split 17 0xb263b372b263b37272857563b2637263b3727285a19476837563b263916265326132 2 8 (-129203739988457) box12112_25_gram776 box12112_25_gram779
private theorem box12112_25_gram775_checked : box12112_25_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram769_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram775_run box12112_25_gram775_left_eq box12112_25_gram775_right_eq box12112_25_gram776_checked box12112_25_gram779_checked

def box12112_25_gram769 : Tree 12 := .split 5 0x92717283b16251322130 3 6 (55104310989342) box12112_25_gram770 box12112_25_gram775
private theorem box12112_25_gram769_checked : box12112_25_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram768_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram769_run box12112_25_gram769_left_eq box12112_25_gram769_right_eq box12112_25_gram770_checked box12112_25_gram775_checked

private def box12112_25_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram768_right.bind (run row12112Orientation.signs 9 0x927172857521421072834253b16251322130))).map Grid.toRows)
private def box12112_25_gram780_run0 : Option (Grid 12) := box12112_25_gram780_run0Rows.map Grid.ofRows
private theorem box12112_25_gram780_run0_eq : (box12112_25_gram768_right.bind (run row12112Orientation.signs 9 0x927172857521421072834253b16251322130)) = box12112_25_gram780_run0 := by decide +kernel

private theorem box12112_25_gram780_run : box12112_25_gram768_right.bind (run row12112Orientation.signs 9 0x927172857521421072834253b16251322130) = box12112_25_gram780_run0 :=
  box12112_25_gram780_run0_eq

private def box12112_25_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram780_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram780_left : Option (Grid 12) := box12112_25_gram780_leftRows.map Grid.ofRows
private theorem box12112_25_gram780_left_eq : splitChild? row12112Orientation.signs box12112_25_gram780_run0 0 0 3 6 (55104310989342) false = box12112_25_gram780_left := by decide +kernel

private def box12112_25_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram780_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram780_right : Option (Grid 12) := box12112_25_gram780_rightRows.map Grid.ofRows
private theorem box12112_25_gram780_right_eq : splitChild? row12112Orientation.signs box12112_25_gram780_run0 0 0 3 6 (55104310989342) true = box12112_25_gram780_right := by decide +kernel

private def box12112_25_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram780_left.bind (run row12112Orientation.signs 9 0xb263b372b263b3729362b263653261326032))).map Grid.toRows)
private def box12112_25_gram781_run0 : Option (Grid 12) := box12112_25_gram781_run0Rows.map Grid.ofRows
private theorem box12112_25_gram781_run0_eq : (box12112_25_gram780_left.bind (run row12112Orientation.signs 9 0xb263b372b263b3729362b263653261326032)) = box12112_25_gram781_run0 := by decide +kernel

private theorem box12112_25_gram781_run : box12112_25_gram780_left.bind (run row12112Orientation.signs 9 0xb263b372b263b3729362b263653261326032) = box12112_25_gram781_run0 :=
  box12112_25_gram781_run0_eq

private def box12112_25_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram781_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram781_left : Option (Grid 12) := box12112_25_gram781_leftRows.map Grid.ofRows
private theorem box12112_25_gram781_left_eq : splitChild? row12112Orientation.signs box12112_25_gram781_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram781_left := by decide +kernel

private def box12112_25_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram781_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram781_right : Option (Grid 12) := box12112_25_gram781_rightRows.map Grid.ofRows
private theorem box12112_25_gram781_right_eq : splitChild? row12112Orientation.signs box12112_25_gram781_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram781_right := by decide +kernel

private def box12112_25_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram781_left.bind (run row12112Orientation.signs 31 0xb241b4214263645142514321421054ba4296b172b4324031432164304210b563b263b372403143217285b263b37243917521728572839183b263b3728132))).map Grid.toRows)
private def box12112_25_gram782_run0 : Option (Grid 12) := box12112_25_gram782_run0Rows.map Grid.ofRows
private theorem box12112_25_gram782_run0_eq : (box12112_25_gram781_left.bind (run row12112Orientation.signs 31 0xb241b4214263645142514321421054ba4296b172b4324031432164304210b563b263b372403143217285b263b37243917521728572839183b263b3728132)) = box12112_25_gram782_run0 := by decide +kernel

private theorem box12112_25_gram782_run : box12112_25_gram781_left.bind (run row12112Orientation.signs 31 0xb241b4214263645142514321421054ba4296b172b4324031432164304210b563b263b372403143217285b263b37243917521728572839183b263b3728132) = box12112_25_gram782_run0 :=
  box12112_25_gram782_run0_eq

def box12112_25_gram782 : Tree 12 := .close 31 0xb241b4214263645142514321421054ba4296b172b4324031432164304210b563b263b372403143217285b263b37243917521728572839183b263b3728132
private theorem box12112_25_gram782_checked : box12112_25_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram781_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram782_run (by decide +kernel)

private def box12112_25_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram781_right.bind (run row12112Orientation.signs 13 0xb263b37272859183b263b372752172857183b263b37281528132))).map Grid.toRows)
private def box12112_25_gram783_run0 : Option (Grid 12) := box12112_25_gram783_run0Rows.map Grid.ofRows
private theorem box12112_25_gram783_run0_eq : (box12112_25_gram781_right.bind (run row12112Orientation.signs 13 0xb263b37272859183b263b372752172857183b263b37281528132)) = box12112_25_gram783_run0 := by decide +kernel

private theorem box12112_25_gram783_run : box12112_25_gram781_right.bind (run row12112Orientation.signs 13 0xb263b37272859183b263b372752172857183b263b37281528132) = box12112_25_gram783_run0 :=
  box12112_25_gram783_run0_eq

private def box12112_25_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram783_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram783_left : Option (Grid 12) := box12112_25_gram783_leftRows.map Grid.ofRows
private theorem box12112_25_gram783_left_eq : splitChild? row12112Orientation.signs box12112_25_gram783_run0 0 0 2 3 (71448222525592) false = box12112_25_gram783_left := by decide +kernel

private def box12112_25_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram783_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram783_right : Option (Grid 12) := box12112_25_gram783_rightRows.map Grid.ofRows
private theorem box12112_25_gram783_right_eq : splitChild? row12112Orientation.signs box12112_25_gram783_run0 0 0 2 3 (71448222525592) true = box12112_25_gram783_right := by decide +kernel

private def box12112_25_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram783_left.bind (run row12112Orientation.signs 29 0xb1a4a152b432b132a2b14321b1a5b563b2634253b372b172439154617285a194728391837183b263b37293628152653281326132513275212130))).map Grid.toRows)
private def box12112_25_gram784_run0 : Option (Grid 12) := box12112_25_gram784_run0Rows.map Grid.ofRows
private theorem box12112_25_gram784_run0_eq : (box12112_25_gram783_left.bind (run row12112Orientation.signs 29 0xb1a4a152b432b132a2b14321b1a5b563b2634253b372b172439154617285a194728391837183b263b37293628152653281326132513275212130)) = box12112_25_gram784_run0 := by decide +kernel

private theorem box12112_25_gram784_run : box12112_25_gram783_left.bind (run row12112Orientation.signs 29 0xb1a4a152b432b132a2b14321b1a5b563b2634253b372b172439154617285a194728391837183b263b37293628152653281326132513275212130) = box12112_25_gram784_run0 :=
  box12112_25_gram784_run0_eq

def box12112_25_gram784 : Tree 12 := .close 29 0xb1a4a152b432b132a2b14321b1a5b563b2634253b372b172439154617285a194728391837183b263b37293628152653281326132513275212130
private theorem box12112_25_gram784_checked : box12112_25_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram783_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram784_run (by decide +kernel)

private def box12112_25_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram783_right.bind (run row12112Orientation.signs 32 0xb241b4214296b263b372b172b43264514351425154ba7285b563b263b372b4324391752142107285728391837183b2634253b372936281526532813261325132927175212130))).map Grid.toRows)
private def box12112_25_gram785_run0 : Option (Grid 12) := box12112_25_gram785_run0Rows.map Grid.ofRows
private theorem box12112_25_gram785_run0_eq : (box12112_25_gram783_right.bind (run row12112Orientation.signs 32 0xb241b4214296b263b372b172b43264514351425154ba7285b563b263b372b4324391752142107285728391837183b2634253b372936281526532813261325132927175212130)) = box12112_25_gram785_run0 := by decide +kernel

private def box12112_25_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram785_run0.bind (run row12112Orientation.signs 3 0xb241b4214296))).map Grid.toRows)
private def box12112_25_gram785_run32 : Option (Grid 12) := box12112_25_gram785_run32Rows.map Grid.ofRows
private theorem box12112_25_gram785_run32_eq : (box12112_25_gram785_run0.bind (run row12112Orientation.signs 3 0xb241b4214296)) = box12112_25_gram785_run32 := by decide +kernel

private theorem box12112_25_gram785_run : box12112_25_gram783_right.bind (run row12112Orientation.signs 35 0xb241b4214296b263b372b172b43264514351425154ba7285b563b263b372b4324391752142107285728391837183b2634253b372936281526532813261325132927175212130) = box12112_25_gram785_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb241b4214296b263b372b172b43264514351425154ba7285b563b263b372b4324391752142107285728391837183b2634253b372936281526532813261325132927175212130 box12112_25_gram785_run0_eq (box12112_25_gram785_run32_eq)

def box12112_25_gram785 : Tree 12 := .close 35 0xb241b4214296b263b372b172b43264514351425154ba7285b563b263b372b4324391752142107285728391837183b2634253b372936281526532813261325132927175212130
private theorem box12112_25_gram785_checked : box12112_25_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram783_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram785_run (by decide +kernel)

def box12112_25_gram783 : Tree 12 := .split 13 0xb263b37272859183b263b372752172857183b263b37281528132 2 3 (71448222525592) box12112_25_gram784 box12112_25_gram785
private theorem box12112_25_gram783_checked : box12112_25_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram781_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram783_run box12112_25_gram783_left_eq box12112_25_gram783_right_eq box12112_25_gram784_checked box12112_25_gram785_checked

def box12112_25_gram781 : Tree 12 := .split 9 0xb263b372b263b3729362b263653261326032 2 8 (-129203739988457) box12112_25_gram782 box12112_25_gram783
private theorem box12112_25_gram781_checked : box12112_25_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram780_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram781_run box12112_25_gram781_left_eq box12112_25_gram781_right_eq box12112_25_gram782_checked box12112_25_gram783_checked

private def box12112_25_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram780_right.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_25_gram786_run0 : Option (Grid 12) := box12112_25_gram786_run0Rows.map Grid.ofRows
private theorem box12112_25_gram786_run0_eq : (box12112_25_gram780_right.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_25_gram786_run0 := by decide +kernel

private theorem box12112_25_gram786_run : box12112_25_gram780_right.bind (run row12112Orientation.signs 2 0x91626132) = box12112_25_gram786_run0 :=
  box12112_25_gram786_run0_eq

private def box12112_25_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram786_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram786_left : Option (Grid 12) := box12112_25_gram786_leftRows.map Grid.ofRows
private theorem box12112_25_gram786_left_eq : splitChild? row12112Orientation.signs box12112_25_gram786_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram786_left := by decide +kernel

private def box12112_25_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram786_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram786_right : Option (Grid 12) := box12112_25_gram786_rightRows.map Grid.ofRows
private theorem box12112_25_gram786_right_eq : splitChild? row12112Orientation.signs box12112_25_gram786_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram786_right := by decide +kernel

private def box12112_25_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram786_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b3724031b263b372439172859183b263b3729362927175217283b26381528132))).map Grid.toRows)
private def box12112_25_gram787_run0 : Option (Grid 12) := box12112_25_gram787_run0Rows.map Grid.ofRows
private theorem box12112_25_gram787_run0_eq : (box12112_25_gram786_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b3724031b263b372439172859183b263b3729362927175217283b26381528132)) = box12112_25_gram787_run0 := by decide +kernel

private theorem box12112_25_gram787_run : box12112_25_gram786_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b3724031b263b372439172859183b263b3729362927175217283b26381528132) = box12112_25_gram787_run0 :=
  box12112_25_gram787_run0_eq

private def box12112_25_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram787_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram787_left : Option (Grid 12) := box12112_25_gram787_leftRows.map Grid.ofRows
private theorem box12112_25_gram787_left_eq : splitChild? row12112Orientation.signs box12112_25_gram787_run0 0 0 2 3 (71448222525592) false = box12112_25_gram787_left := by decide +kernel

private def box12112_25_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram787_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram787_right : Option (Grid 12) := box12112_25_gram787_rightRows.map Grid.ofRows
private theorem box12112_25_gram787_right_eq : splitChild? row12112Orientation.signs box12112_25_gram787_run0 0 0 2 3 (71448222525592) true = box12112_25_gram787_right := by decide +kernel

private def box12112_25_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram787_left.bind (run row12112Orientation.signs 31 0xb194b964b164b463b972b372436242b19271b45164514351425154bab1a5a194978372839183b563b263b372b17293626532b43271326132513243212130))).map Grid.toRows)
private def box12112_25_gram788_run0 : Option (Grid 12) := box12112_25_gram788_run0Rows.map Grid.ofRows
private theorem box12112_25_gram788_run0_eq : (box12112_25_gram787_left.bind (run row12112Orientation.signs 31 0xb194b964b164b463b972b372436242b19271b45164514351425154bab1a5a194978372839183b563b263b372b17293626532b43271326132513243212130)) = box12112_25_gram788_run0 := by decide +kernel

private theorem box12112_25_gram788_run : box12112_25_gram787_left.bind (run row12112Orientation.signs 31 0xb194b964b164b463b972b372436242b19271b45164514351425154bab1a5a194978372839183b563b263b372b17293626532b43271326132513243212130) = box12112_25_gram788_run0 :=
  box12112_25_gram788_run0_eq

def box12112_25_gram788 : Tree 12 := .close 31 0xb194b964b164b463b972b372436242b19271b45164514351425154bab1a5a194978372839183b563b263b372b17293626532b43271326132513243212130
private theorem box12112_25_gram788_checked : box12112_25_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram787_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram788_run (by decide +kernel)

private def box12112_25_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram787_right.bind (run row12112Orientation.signs 10 0x3198819691838673936286327632813261322130))).map Grid.toRows)
private def box12112_25_gram789_run0 : Option (Grid 12) := box12112_25_gram789_run0Rows.map Grid.ofRows
private theorem box12112_25_gram789_run0_eq : (box12112_25_gram787_right.bind (run row12112Orientation.signs 10 0x3198819691838673936286327632813261322130)) = box12112_25_gram789_run0 := by decide +kernel

private theorem box12112_25_gram789_run : box12112_25_gram787_right.bind (run row12112Orientation.signs 10 0x3198819691838673936286327632813261322130) = box12112_25_gram789_run0 :=
  box12112_25_gram789_run0_eq

def box12112_25_gram789 : Tree 12 := .close 10 0x3198819691838673936286327632813261322130
private theorem box12112_25_gram789_checked : box12112_25_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram787_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram789_run (by decide +kernel)

def box12112_25_gram787 : Tree 12 := .split 20 0xb263b3724210b263b3724031b263b372439172859183b263b3729362927175217283b26381528132 2 3 (71448222525592) box12112_25_gram788 box12112_25_gram789
private theorem box12112_25_gram787_checked : box12112_25_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram786_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram787_run box12112_25_gram787_left_eq box12112_25_gram787_right_eq box12112_25_gram788_checked box12112_25_gram789_checked

private def box12112_25_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram786_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724031b263b37243917285b26393627521718381528132))).map Grid.toRows)
private def box12112_25_gram790_run0 : Option (Grid 12) := box12112_25_gram790_run0Rows.map Grid.ofRows
private theorem box12112_25_gram790_run0_eq : (box12112_25_gram786_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724031b263b37243917285b26393627521718381528132)) = box12112_25_gram790_run0 := by decide +kernel

private theorem box12112_25_gram790_run : box12112_25_gram786_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3724031b263b37243917285b26393627521718381528132) = box12112_25_gram790_run0 :=
  box12112_25_gram790_run0_eq

private def box12112_25_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram790_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram790_left : Option (Grid 12) := box12112_25_gram790_leftRows.map Grid.ofRows
private theorem box12112_25_gram790_left_eq : splitChild? row12112Orientation.signs box12112_25_gram790_run0 0 0 2 3 (71448222525592) false = box12112_25_gram790_left := by decide +kernel

private def box12112_25_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram790_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram790_right : Option (Grid 12) := box12112_25_gram790_rightRows.map Grid.ofRows
private theorem box12112_25_gram790_right_eq : splitChild? row12112Orientation.signs box12112_25_gram790_run0 0 0 2 3 (71448222525592) true = box12112_25_gram790_right := by decide +kernel

private def box12112_25_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram790_left.bind (run row12112Orientation.signs 32 0x543254b142b15461b4514251b541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130))).map Grid.toRows)
private def box12112_25_gram791_run0 : Option (Grid 12) := box12112_25_gram791_run0Rows.map Grid.ofRows
private theorem box12112_25_gram791_run0_eq : (box12112_25_gram790_left.bind (run row12112Orientation.signs 32 0x543254b142b15461b4514251b541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130)) = box12112_25_gram791_run0 := by decide +kernel

private def box12112_25_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram791_run0.bind (run row12112Orientation.signs 15 0x543254b142b15461b4514251b541b521b42154ba51ba42a5b1a4a194b563))).map Grid.toRows)
private def box12112_25_gram791_run32 : Option (Grid 12) := box12112_25_gram791_run32Rows.map Grid.ofRows
private theorem box12112_25_gram791_run32_eq : (box12112_25_gram791_run0.bind (run row12112Orientation.signs 15 0x543254b142b15461b4514251b541b521b42154ba51ba42a5b1a4a194b563)) = box12112_25_gram791_run32 := by decide +kernel

private theorem box12112_25_gram791_run : box12112_25_gram790_left.bind (run row12112Orientation.signs 47 0x543254b142b15461b4514251b541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130) = box12112_25_gram791_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x543254b142b15461b4514251b541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130 box12112_25_gram791_run0_eq (box12112_25_gram791_run32_eq)

def box12112_25_gram791 : Tree 12 := .close 47 0x543254b142b15461b4514251b541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130
private theorem box12112_25_gram791_checked : box12112_25_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram790_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram791_run (by decide +kernel)

private def box12112_25_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram790_right.bind (run row12112Orientation.signs 29 0xb241b42142104296b43264514031432154bab563b263b372b172b4324391421072837183b2634253b37293629162653281326132513292712130))).map Grid.toRows)
private def box12112_25_gram792_run0 : Option (Grid 12) := box12112_25_gram792_run0Rows.map Grid.ofRows
private theorem box12112_25_gram792_run0_eq : (box12112_25_gram790_right.bind (run row12112Orientation.signs 29 0xb241b42142104296b43264514031432154bab563b263b372b172b4324391421072837183b2634253b37293629162653281326132513292712130)) = box12112_25_gram792_run0 := by decide +kernel

private theorem box12112_25_gram792_run : box12112_25_gram790_right.bind (run row12112Orientation.signs 29 0xb241b42142104296b43264514031432154bab563b263b372b172b4324391421072837183b2634253b37293629162653281326132513292712130) = box12112_25_gram792_run0 :=
  box12112_25_gram792_run0_eq

def box12112_25_gram792 : Tree 12 := .close 29 0xb241b42142104296b43264514031432154bab563b263b372b172b4324391421072837183b2634253b37293629162653281326132513292712130
private theorem box12112_25_gram792_checked : box12112_25_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram790_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram792_run (by decide +kernel)

def box12112_25_gram790 : Tree 12 := .split 17 0xb263b372b263b372b263b3724031b263b37243917285b26393627521718381528132 2 3 (71448222525592) box12112_25_gram791 box12112_25_gram792
private theorem box12112_25_gram790_checked : box12112_25_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram786_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram790_run box12112_25_gram790_left_eq box12112_25_gram790_right_eq box12112_25_gram791_checked box12112_25_gram792_checked

def box12112_25_gram786 : Tree 12 := .split 2 0x91626132 2 8 (-129203739988457) box12112_25_gram787 box12112_25_gram790
private theorem box12112_25_gram786_checked : box12112_25_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram780_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram786_run box12112_25_gram786_left_eq box12112_25_gram786_right_eq box12112_25_gram787_checked box12112_25_gram790_checked

def box12112_25_gram780 : Tree 12 := .split 9 0x927172857521421072834253b16251322130 3 6 (55104310989342) box12112_25_gram781 box12112_25_gram786
private theorem box12112_25_gram780_checked : box12112_25_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram768_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram780_run box12112_25_gram780_left_eq box12112_25_gram780_right_eq box12112_25_gram781_checked box12112_25_gram786_checked

def box12112_25_gram768 : Tree 12 := .split 2 0x91727285 2 3 (65117759929233) box12112_25_gram769 box12112_25_gram780
private theorem box12112_25_gram768_checked : box12112_25_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram758_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram768_run box12112_25_gram768_left_eq box12112_25_gram768_right_eq box12112_25_gram769_checked box12112_25_gram780_checked

def box12112_25_gram758 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-140544712837055) box12112_25_gram759 box12112_25_gram768
theorem box12112_25_gram758_checked : box12112_25_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram726_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram758_run box12112_25_gram758_left_eq box12112_25_gram758_right_eq box12112_25_gram759_checked box12112_25_gram768_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
