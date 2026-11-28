module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram759_right.bind (run row17503Orientation.signs 3 0x903191a88431))).map Grid.toRows)
private def box17503_11_gram803_run0 : Option (Grid 11) := box17503_11_gram803_run0Rows.map Grid.ofRows
private theorem box17503_11_gram803_run0_eq : (box17503_11_gram759_right.bind (run row17503Orientation.signs 3 0x903191a88431)) = box17503_11_gram803_run0 := by decide +kernel

private theorem box17503_11_gram803_run : box17503_11_gram759_right.bind (run row17503Orientation.signs 3 0x903191a88431) = box17503_11_gram803_run0 :=
  box17503_11_gram803_run0_eq

private def box17503_11_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram803_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram803_left : Option (Grid 11) := box17503_11_gram803_leftRows.map Grid.ofRows
private theorem box17503_11_gram803_left_eq : splitChild? row17503Orientation.signs box17503_11_gram803_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram803_left := by decide +kernel

private def box17503_11_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram803_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram803_right : Option (Grid 11) := box17503_11_gram803_rightRows.map Grid.ofRows
private theorem box17503_11_gram803_right_eq : splitChild? row17503Orientation.signs box17503_11_gram803_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram803_right := by decide +kernel

private def box17503_11_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram803_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_11_gram804_run0 : Option (Grid 11) := box17503_11_gram804_run0Rows.map Grid.ofRows
private theorem box17503_11_gram804_run0_eq : (box17503_11_gram803_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_11_gram804_run0 := by decide +kernel

private theorem box17503_11_gram804_run : box17503_11_gram803_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_11_gram804_run0 :=
  box17503_11_gram804_run0_eq

def box17503_11_gram804 : Tree 11 := .close 1 0xa081
private theorem box17503_11_gram804_checked : box17503_11_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram803_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram804_run (by decide +kernel)

private theorem box17503_11_gram805_run : box17503_11_gram803_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram803_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram803_right

private def box17503_11_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram803_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram805_left : Option (Grid 11) := box17503_11_gram805_leftRows.map Grid.ofRows
private theorem box17503_11_gram805_left_eq : splitChild? row17503Orientation.signs box17503_11_gram803_right 0 0 1 8 (175158244879040) false = box17503_11_gram805_left := by decide +kernel

private def box17503_11_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram803_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram805_right : Option (Grid 11) := box17503_11_gram805_rightRows.map Grid.ofRows
private theorem box17503_11_gram805_right_eq : splitChild? row17503Orientation.signs box17503_11_gram803_right 0 0 1 8 (175158244879040) true = box17503_11_gram805_right := by decide +kernel

private def box17503_11_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram805_left.bind (run row17503Orientation.signs 2 0x718387a1))).map Grid.toRows)
private def box17503_11_gram806_run0 : Option (Grid 11) := box17503_11_gram806_run0Rows.map Grid.ofRows
private theorem box17503_11_gram806_run0_eq : (box17503_11_gram805_left.bind (run row17503Orientation.signs 2 0x718387a1)) = box17503_11_gram806_run0 := by decide +kernel

private theorem box17503_11_gram806_run : box17503_11_gram805_left.bind (run row17503Orientation.signs 2 0x718387a1) = box17503_11_gram806_run0 :=
  box17503_11_gram806_run0_eq

private def box17503_11_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram806_run0 0 0 1 10 (120379277609089) false).map Grid.toRows)
private def box17503_11_gram806_left : Option (Grid 11) := box17503_11_gram806_leftRows.map Grid.ofRows
private theorem box17503_11_gram806_left_eq : splitChild? row17503Orientation.signs box17503_11_gram806_run0 0 0 1 10 (120379277609089) false = box17503_11_gram806_left := by decide +kernel

private def box17503_11_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram806_run0 0 0 1 10 (120379277609089) true).map Grid.toRows)
private def box17503_11_gram806_right : Option (Grid 11) := box17503_11_gram806_rightRows.map Grid.ofRows
private theorem box17503_11_gram806_right_eq : splitChild? row17503Orientation.signs box17503_11_gram806_run0 0 0 1 10 (120379277609089) true = box17503_11_gram806_right := by decide +kernel

private def box17503_11_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram806_left.bind (run row17503Orientation.signs 5 0x619464a961a997a1a941))).map Grid.toRows)
private def box17503_11_gram807_run0 : Option (Grid 11) := box17503_11_gram807_run0Rows.map Grid.ofRows
private theorem box17503_11_gram807_run0_eq : (box17503_11_gram806_left.bind (run row17503Orientation.signs 5 0x619464a961a997a1a941)) = box17503_11_gram807_run0 := by decide +kernel

private theorem box17503_11_gram807_run : box17503_11_gram806_left.bind (run row17503Orientation.signs 5 0x619464a961a997a1a941) = box17503_11_gram807_run0 :=
  box17503_11_gram807_run0_eq

private def box17503_11_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram807_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram807_left : Option (Grid 11) := box17503_11_gram807_leftRows.map Grid.ofRows
private theorem box17503_11_gram807_left_eq : splitChild? row17503Orientation.signs box17503_11_gram807_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram807_left := by decide +kernel

private def box17503_11_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram807_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram807_right : Option (Grid 11) := box17503_11_gram807_rightRows.map Grid.ofRows
private theorem box17503_11_gram807_right_eq : splitChild? row17503Orientation.signs box17503_11_gram807_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram807_right := by decide +kernel

private def box17503_11_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram807_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_11_gram808_run0 : Option (Grid 11) := box17503_11_gram808_run0Rows.map Grid.ofRows
private theorem box17503_11_gram808_run0_eq : (box17503_11_gram807_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_11_gram808_run0 := by decide +kernel

private theorem box17503_11_gram808_run : box17503_11_gram807_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_11_gram808_run0 :=
  box17503_11_gram808_run0_eq

def box17503_11_gram808 : Tree 11 := .close 1 0x91a8
private theorem box17503_11_gram808_checked : box17503_11_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram807_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram808_run (by decide +kernel)

private def box17503_11_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram807_right.bind (run row17503Orientation.signs 4 0x54a153a851a8a381))).map Grid.toRows)
private def box17503_11_gram809_run0 : Option (Grid 11) := box17503_11_gram809_run0Rows.map Grid.ofRows
private theorem box17503_11_gram809_run0_eq : (box17503_11_gram807_right.bind (run row17503Orientation.signs 4 0x54a153a851a8a381)) = box17503_11_gram809_run0 := by decide +kernel

private theorem box17503_11_gram809_run : box17503_11_gram807_right.bind (run row17503Orientation.signs 4 0x54a153a851a8a381) = box17503_11_gram809_run0 :=
  box17503_11_gram809_run0_eq

private def box17503_11_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram809_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram809_left : Option (Grid 11) := box17503_11_gram809_leftRows.map Grid.ofRows
private theorem box17503_11_gram809_left_eq : splitChild? row17503Orientation.signs box17503_11_gram809_run0 0 0 1 8 (163049309957412) false = box17503_11_gram809_left := by decide +kernel

private def box17503_11_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram809_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram809_right : Option (Grid 11) := box17503_11_gram809_rightRows.map Grid.ofRows
private theorem box17503_11_gram809_right_eq : splitChild? row17503Orientation.signs box17503_11_gram809_run0 0 0 1 8 (163049309957412) true = box17503_11_gram809_right := by decide +kernel

private def box17503_11_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram809_left.bind (run row17503Orientation.signs 8 0x80646052657140318690648061a9605275a143814081a6718671657175a851a850a85198a098a697508495a3718384a1a3819381a081908140818031))).map Grid.toRows)
private def box17503_11_gram810_run0 : Option (Grid 11) := box17503_11_gram810_run0Rows.map Grid.ofRows
private theorem box17503_11_gram810_run0_eq : (box17503_11_gram809_left.bind (run row17503Orientation.signs 8 0x80646052657140318690648061a9605275a143814081a6718671657175a851a850a85198a098a697508495a3718384a1a3819381a081908140818031)) = box17503_11_gram810_run0 := by decide +kernel

private def box17503_11_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram810_run0.bind (run row17503Orientation.signs 8 0x80646052657140318690648061a9605275a143814081a6718671657175a851a850a85198a098a697508495a3))).map Grid.toRows)
private def box17503_11_gram810_run8 : Option (Grid 11) := box17503_11_gram810_run8Rows.map Grid.ofRows
private theorem box17503_11_gram810_run8_eq : (box17503_11_gram810_run0.bind (run row17503Orientation.signs 8 0x80646052657140318690648061a9605275a143814081a6718671657175a851a850a85198a098a697508495a3)) = box17503_11_gram810_run8 := by decide +kernel

private def box17503_11_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram810_run8.bind (run row17503Orientation.signs 8 0x80646052657140318690648061a9605275a143814081a67186716571))).map Grid.toRows)
private def box17503_11_gram810_run16 : Option (Grid 11) := box17503_11_gram810_run16Rows.map Grid.ofRows
private theorem box17503_11_gram810_run16_eq : (box17503_11_gram810_run8.bind (run row17503Orientation.signs 8 0x80646052657140318690648061a9605275a143814081a67186716571)) = box17503_11_gram810_run16 := by decide +kernel

private def box17503_11_gram810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram810_run16.bind (run row17503Orientation.signs 6 0x806460526571403186906480))).map Grid.toRows)
private def box17503_11_gram810_run24 : Option (Grid 11) := box17503_11_gram810_run24Rows.map Grid.ofRows
private theorem box17503_11_gram810_run24_eq : (box17503_11_gram810_run16.bind (run row17503Orientation.signs 6 0x806460526571403186906480)) = box17503_11_gram810_run24 := by decide +kernel

private theorem box17503_11_gram810_run : box17503_11_gram809_left.bind (run row17503Orientation.signs 30 0x80646052657140318690648061a9605275a143814081a6718671657175a851a850a85198a098a697508495a3718384a1a3819381a081908140818031) = box17503_11_gram810_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80646052657140318690648061a9605275a143814081a6718671657175a851a850a85198a098a697508495a3718384a1a3819381a081908140818031 box17503_11_gram810_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80646052657140318690648061a9605275a143814081a6718671657175a851a850a85198a098a697508495a3 box17503_11_gram810_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80646052657140318690648061a9605275a143814081a67186716571 box17503_11_gram810_run16_eq (box17503_11_gram810_run24_eq)))

def box17503_11_gram810 : Tree 11 := .close 30 0x80646052657140318690648061a9605275a143814081a6718671657175a851a850a85198a098a697508495a3718384a1a3819381a081908140818031
private theorem box17503_11_gram810_checked : box17503_11_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram809_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram810_run (by decide +kernel)

private def box17503_11_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram809_right.bind (run row17503Orientation.signs 8 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a975a891a851a85198a098a69795a387a184a140a1a3819381a081908184318031))).map Grid.toRows)
private def box17503_11_gram811_run0 : Option (Grid 11) := box17503_11_gram811_run0Rows.map Grid.ofRows
private theorem box17503_11_gram811_run0_eq : (box17503_11_gram809_right.bind (run row17503Orientation.signs 8 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a975a891a851a85198a098a69795a387a184a140a1a3819381a081908184318031)) = box17503_11_gram811_run0 := by decide +kernel

private def box17503_11_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram811_run0.bind (run row17503Orientation.signs 8 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a975a891a851a85198a098a69795a387a1))).map Grid.toRows)
private def box17503_11_gram811_run8 : Option (Grid 11) := box17503_11_gram811_run8Rows.map Grid.ofRows
private theorem box17503_11_gram811_run8_eq : (box17503_11_gram811_run0.bind (run row17503Orientation.signs 8 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a975a891a851a85198a098a69795a387a1)) = box17503_11_gram811_run8 := by decide +kernel

private def box17503_11_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram811_run8.bind (run row17503Orientation.signs 8 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a9))).map Grid.toRows)
private def box17503_11_gram811_run16 : Option (Grid 11) := box17503_11_gram811_run16Rows.map Grid.ofRows
private theorem box17503_11_gram811_run16_eq : (box17503_11_gram811_run8.bind (run row17503Orientation.signs 8 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a9)) = box17503_11_gram811_run16 := by decide +kernel

private def box17503_11_gram811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram811_run16.bind (run row17503Orientation.signs 7 0x21766194648264a142a1a6718671))).map Grid.toRows)
private def box17503_11_gram811_run24 : Option (Grid 11) := box17503_11_gram811_run24Rows.map Grid.ofRows
private theorem box17503_11_gram811_run24_eq : (box17503_11_gram811_run16.bind (run row17503Orientation.signs 7 0x21766194648264a142a1a6718671)) = box17503_11_gram811_run24 := by decide +kernel

private theorem box17503_11_gram811_run : box17503_11_gram809_right.bind (run row17503Orientation.signs 31 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a975a891a851a85198a098a69795a387a184a140a1a3819381a081908184318031) = box17503_11_gram811_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a975a891a851a85198a098a69795a387a184a140a1a3819381a081908184318031 box17503_11_gram811_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a975a891a851a85198a098a69795a387a1 box17503_11_gram811_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a9 box17503_11_gram811_run16_eq (box17503_11_gram811_run24_eq)))

def box17503_11_gram811 : Tree 11 := .close 31 0x21766194648264a142a1a6718671a25172514251823121a0a210421061a975a891a851a85198a098a69795a387a184a140a1a3819381a081908184318031
private theorem box17503_11_gram811_checked : box17503_11_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram809_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram811_run (by decide +kernel)

def box17503_11_gram809 : Tree 11 := .split 4 0x54a153a851a8a381 1 8 (163049309957412) box17503_11_gram810 box17503_11_gram811
private theorem box17503_11_gram809_checked : box17503_11_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram807_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram809_run box17503_11_gram809_left_eq box17503_11_gram809_right_eq box17503_11_gram810_checked box17503_11_gram811_checked

def box17503_11_gram807 : Tree 11 := .split 5 0x619464a961a997a1a941 8 10 (-161947168607979) box17503_11_gram808 box17503_11_gram809
private theorem box17503_11_gram807_checked : box17503_11_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram806_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram807_run box17503_11_gram807_left_eq box17503_11_gram807_right_eq box17503_11_gram808_checked box17503_11_gram809_checked

private def box17503_11_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram806_right.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_11_gram812_run0 : Option (Grid 11) := box17503_11_gram812_run0Rows.map Grid.ofRows
private theorem box17503_11_gram812_run0_eq : (box17503_11_gram806_right.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_11_gram812_run0 := by decide +kernel

private theorem box17503_11_gram812_run : box17503_11_gram806_right.bind (run row17503Orientation.signs 1 0x41a8) = box17503_11_gram812_run0 :=
  box17503_11_gram812_run0_eq

def box17503_11_gram812 : Tree 11 := .close 1 0x41a8
private theorem box17503_11_gram812_checked : box17503_11_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram806_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram812_run (by decide +kernel)

def box17503_11_gram806 : Tree 11 := .split 2 0x718387a1 1 10 (120379277609089) box17503_11_gram807 box17503_11_gram812
private theorem box17503_11_gram806_checked : box17503_11_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram805_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram806_run box17503_11_gram806_left_eq box17503_11_gram806_right_eq box17503_11_gram807_checked box17503_11_gram812_checked

private def box17503_11_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram805_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_11_gram813_run0 : Option (Grid 11) := box17503_11_gram813_run0Rows.map Grid.ofRows
private theorem box17503_11_gram813_run0_eq : (box17503_11_gram805_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_11_gram813_run0 := by decide +kernel

private theorem box17503_11_gram813_run : box17503_11_gram805_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_11_gram813_run0 :=
  box17503_11_gram813_run0_eq

def box17503_11_gram813 : Tree 11 := .close 1 0xa081
private theorem box17503_11_gram813_checked : box17503_11_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram805_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram813_run (by decide +kernel)

def box17503_11_gram805 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram806 box17503_11_gram813
private theorem box17503_11_gram805_checked : box17503_11_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram803_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram805_run box17503_11_gram805_left_eq box17503_11_gram805_right_eq box17503_11_gram806_checked box17503_11_gram813_checked

def box17503_11_gram803 : Tree 11 := .split 3 0x903191a88431 8 10 (-174423483979418) box17503_11_gram804 box17503_11_gram805
theorem box17503_11_gram803_checked : box17503_11_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram759_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram803_run box17503_11_gram803_left_eq box17503_11_gram803_right_eq box17503_11_gram804_checked box17503_11_gram805_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
