module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram532_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_4_gram533_run0 : Option (Grid 12) := box27686_4_gram533_run0Rows.map Grid.ofRows
private theorem box27686_4_gram533_run0_eq : (box27686_4_gram532_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_4_gram533_run0 := by decide +kernel

private theorem box27686_4_gram533_run : box27686_4_gram532_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_4_gram533_run0 :=
  box27686_4_gram533_run0_eq

private def box27686_4_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram533_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram533_left : Option (Grid 12) := box27686_4_gram533_leftRows.map Grid.ofRows
private theorem box27686_4_gram533_left_eq : splitChild? row27686Orientation.signs box27686_4_gram533_run0 0 0 3 7 (95779963080124) false = box27686_4_gram533_left := by decide +kernel

private def box27686_4_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram533_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram533_right : Option (Grid 12) := box27686_4_gram533_rightRows.map Grid.ofRows
private theorem box27686_4_gram533_right_eq : splitChild? row27686Orientation.signs box27686_4_gram533_run0 0 0 3 7 (95779963080124) true = box27686_4_gram533_right := by decide +kernel

private def box27686_4_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram533_left.bind (run row27686Orientation.signs 5 0x97833270983080737031))).map Grid.toRows)
private def box27686_4_gram534_run0 : Option (Grid 12) := box27686_4_gram534_run0Rows.map Grid.ofRows
private theorem box27686_4_gram534_run0_eq : (box27686_4_gram533_left.bind (run row27686Orientation.signs 5 0x97833270983080737031)) = box27686_4_gram534_run0 := by decide +kernel

private theorem box27686_4_gram534_run : box27686_4_gram533_left.bind (run row27686Orientation.signs 5 0x97833270983080737031) = box27686_4_gram534_run0 :=
  box27686_4_gram534_run0_eq

private def box27686_4_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram534_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram534_left : Option (Grid 12) := box27686_4_gram534_leftRows.map Grid.ofRows
private theorem box27686_4_gram534_left_eq : splitChild? row27686Orientation.signs box27686_4_gram534_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram534_left := by decide +kernel

private def box27686_4_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram534_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram534_right : Option (Grid 12) := box27686_4_gram534_rightRows.map Grid.ofRows
private theorem box27686_4_gram534_right_eq : splitChild? row27686Orientation.signs box27686_4_gram534_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram534_right := by decide +kernel

private def box27686_4_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram534_left.bind (run row27686Orientation.signs 32 0x8174817387a184909840819391838173807387a14081847187419031918098409174849381939783817387a184a198714371973184a08490918043a791748173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_4_gram535_run0 : Option (Grid 12) := box27686_4_gram535_run0Rows.map Grid.ofRows
private theorem box27686_4_gram535_run0_eq : (box27686_4_gram534_left.bind (run row27686Orientation.signs 32 0x8174817387a184909840819391838173807387a14081847187419031918098409174849381939783817387a184a198714371973184a08490918043a791748173a073807387a1a471a3717031)) = box27686_4_gram535_run0 := by decide +kernel

private def box27686_4_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram535_run0.bind (run row27686Orientation.signs 6 0x8174817387a1849098408193))).map Grid.toRows)
private def box27686_4_gram535_run32 : Option (Grid 12) := box27686_4_gram535_run32Rows.map Grid.ofRows
private theorem box27686_4_gram535_run32_eq : (box27686_4_gram535_run0.bind (run row27686Orientation.signs 6 0x8174817387a1849098408193)) = box27686_4_gram535_run32 := by decide +kernel

private theorem box27686_4_gram535_run : box27686_4_gram534_left.bind (run row27686Orientation.signs 38 0x8174817387a184909840819391838173807387a14081847187419031918098409174849381939783817387a184a198714371973184a08490918043a791748173a073807387a1a471a3717031) = box27686_4_gram535_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x8174817387a184909840819391838173807387a14081847187419031918098409174849381939783817387a184a198714371973184a08490918043a791748173a073807387a1a471a3717031 box27686_4_gram535_run0_eq (box27686_4_gram535_run32_eq)

def box27686_4_gram535 : Tree 12 := .close 38 0x8174817387a184909840819391838173807387a14081847187419031918098409174849381939783817387a184a198714371973184a08490918043a791748173a073807387a1a471a3717031
private theorem box27686_4_gram535_checked : box27686_4_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram534_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram535_run (by decide +kernel)

private def box27686_4_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram534_right.bind (run row27686Orientation.signs 8 0x2130537132702173607275a176517031))).map Grid.toRows)
private def box27686_4_gram536_run0 : Option (Grid 12) := box27686_4_gram536_run0Rows.map Grid.ofRows
private theorem box27686_4_gram536_run0_eq : (box27686_4_gram534_right.bind (run row27686Orientation.signs 8 0x2130537132702173607275a176517031)) = box27686_4_gram536_run0 := by decide +kernel

private theorem box27686_4_gram536_run : box27686_4_gram534_right.bind (run row27686Orientation.signs 8 0x2130537132702173607275a176517031) = box27686_4_gram536_run0 :=
  box27686_4_gram536_run0_eq

private def box27686_4_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram536_run0 0 0 1 10 (74802887105747) false).map Grid.toRows)
private def box27686_4_gram536_left : Option (Grid 12) := box27686_4_gram536_leftRows.map Grid.ofRows
private theorem box27686_4_gram536_left_eq : splitChild? row27686Orientation.signs box27686_4_gram536_run0 0 0 1 10 (74802887105747) false = box27686_4_gram536_left := by decide +kernel

private def box27686_4_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram536_run0 0 0 1 10 (74802887105747) true).map Grid.toRows)
private def box27686_4_gram536_right : Option (Grid 12) := box27686_4_gram536_rightRows.map Grid.ofRows
private theorem box27686_4_gram536_right_eq : splitChild? row27686Orientation.signs box27686_4_gram536_run0 0 0 1 10 (74802887105747) true = box27686_4_gram536_right := by decide +kernel

private def box27686_4_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram536_left.bind (run row27686Orientation.signs 32 0x52868675826586738273763287a163a886a5a685a6537653635285718640632064a5a685857352738173607287a184a18571547153716451405184a7817380735073765387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_4_gram537_run0 : Option (Grid 12) := box27686_4_gram537_run0Rows.map Grid.ofRows
private theorem box27686_4_gram537_run0_eq : (box27686_4_gram536_left.bind (run row27686Orientation.signs 32 0x52868675826586738273763287a163a886a5a685a6537653635285718640632064a5a685857352738173607287a184a18571547153716451405184a7817380735073765387a175a154a1a471a3716320)) = box27686_4_gram537_run0 := by decide +kernel

private def box27686_4_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram537_run0.bind (run row27686Orientation.signs 8 0x52868675826586738273763287a163a8))).map Grid.toRows)
private def box27686_4_gram537_run32 : Option (Grid 12) := box27686_4_gram537_run32Rows.map Grid.ofRows
private theorem box27686_4_gram537_run32_eq : (box27686_4_gram537_run0.bind (run row27686Orientation.signs 8 0x52868675826586738273763287a163a8)) = box27686_4_gram537_run32 := by decide +kernel

private theorem box27686_4_gram537_run : box27686_4_gram536_left.bind (run row27686Orientation.signs 40 0x52868675826586738273763287a163a886a5a685a6537653635285718640632064a5a685857352738173607287a184a18571547153716451405184a7817380735073765387a175a154a1a471a3716320) = box27686_4_gram537_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52868675826586738273763287a163a886a5a685a6537653635285718640632064a5a685857352738173607287a184a18571547153716451405184a7817380735073765387a175a154a1a471a3716320 box27686_4_gram537_run0_eq (box27686_4_gram537_run32_eq)

def box27686_4_gram537 : Tree 12 := .close 40 0x52868675826586738273763287a163a886a5a685a6537653635285718640632064a5a685857352738173607287a184a18571547153716451405184a7817380735073765387a175a154a1a471a3716320
private theorem box27686_4_gram537_checked : box27686_4_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram537_run (by decide +kernel)

private def box27686_4_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram536_right.bind (run row27686Orientation.signs 28 0x10636372617260727632768163a8a685617587a1a67186718571762161a58173a6537653635263205273607287a15371765375a1a3716320))).map Grid.toRows)
private def box27686_4_gram538_run0 : Option (Grid 12) := box27686_4_gram538_run0Rows.map Grid.ofRows
private theorem box27686_4_gram538_run0_eq : (box27686_4_gram536_right.bind (run row27686Orientation.signs 28 0x10636372617260727632768163a8a685617587a1a67186718571762161a58173a6537653635263205273607287a15371765375a1a3716320)) = box27686_4_gram538_run0 := by decide +kernel

private theorem box27686_4_gram538_run : box27686_4_gram536_right.bind (run row27686Orientation.signs 28 0x10636372617260727632768163a8a685617587a1a67186718571762161a58173a6537653635263205273607287a15371765375a1a3716320) = box27686_4_gram538_run0 :=
  box27686_4_gram538_run0_eq

def box27686_4_gram538 : Tree 12 := .close 28 0x10636372617260727632768163a8a685617587a1a67186718571762161a58173a6537653635263205273607287a15371765375a1a3716320
private theorem box27686_4_gram538_checked : box27686_4_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram536_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram538_run (by decide +kernel)

def box27686_4_gram536 : Tree 12 := .split 8 0x2130537132702173607275a176517031 1 10 (74802887105747) box27686_4_gram537 box27686_4_gram538
private theorem box27686_4_gram536_checked : box27686_4_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram534_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram536_run box27686_4_gram536_left_eq box27686_4_gram536_right_eq box27686_4_gram537_checked box27686_4_gram538_checked

def box27686_4_gram534 : Tree 12 := .split 5 0x97833270983080737031 1 7 (-27563401360259) box27686_4_gram535 box27686_4_gram536
private theorem box27686_4_gram534_checked : box27686_4_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram533_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram534_run box27686_4_gram534_left_eq box27686_4_gram534_right_eq box27686_4_gram535_checked box27686_4_gram536_checked

private theorem box27686_4_gram539_run : box27686_4_gram533_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram533_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram533_right

private def box27686_4_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram533_right 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram539_left : Option (Grid 12) := box27686_4_gram539_leftRows.map Grid.ofRows
private theorem box27686_4_gram539_left_eq : splitChild? row27686Orientation.signs box27686_4_gram533_right 0 0 1 7 (-27563401360259) false = box27686_4_gram539_left := by decide +kernel

private def box27686_4_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram533_right 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram539_right : Option (Grid 12) := box27686_4_gram539_rightRows.map Grid.ofRows
private theorem box27686_4_gram539_right_eq : splitChild? row27686Orientation.signs box27686_4_gram533_right 0 0 1 7 (-27563401360259) true = box27686_4_gram539_right := by decide +kernel

private def box27686_4_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram539_left.bind (run row27686Orientation.signs 30 0x8174817387a18490984081938173807387a1408191748193978380739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031))).map Grid.toRows)
private def box27686_4_gram540_run0 : Option (Grid 12) := box27686_4_gram540_run0Rows.map Grid.ofRows
private theorem box27686_4_gram540_run0_eq : (box27686_4_gram539_left.bind (run row27686Orientation.signs 30 0x8174817387a18490984081938173807387a1408191748193978380739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031)) = box27686_4_gram540_run0 := by decide +kernel

private theorem box27686_4_gram540_run : box27686_4_gram539_left.bind (run row27686Orientation.signs 30 0x8174817387a18490984081938173807387a1408191748193978380739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031) = box27686_4_gram540_run0 :=
  box27686_4_gram540_run0_eq

def box27686_4_gram540 : Tree 12 := .close 30 0x8174817387a18490984081938173807387a1408191748193978380739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031
private theorem box27686_4_gram540_checked : box27686_4_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram539_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram540_run (by decide +kernel)

private def box27686_4_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram539_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_4_gram541_run0 : Option (Grid 12) := box27686_4_gram541_run0Rows.map Grid.ofRows
private theorem box27686_4_gram541_run0_eq : (box27686_4_gram539_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_4_gram541_run0 := by decide +kernel

private theorem box27686_4_gram541_run : box27686_4_gram539_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_4_gram541_run0 :=
  box27686_4_gram541_run0_eq

private def box27686_4_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram541_run0 0 0 1 10 (74802887105747) false).map Grid.toRows)
private def box27686_4_gram541_left : Option (Grid 12) := box27686_4_gram541_leftRows.map Grid.ofRows
private theorem box27686_4_gram541_left_eq : splitChild? row27686Orientation.signs box27686_4_gram541_run0 0 0 1 10 (74802887105747) false = box27686_4_gram541_left := by decide +kernel

private def box27686_4_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram541_run0 0 0 1 10 (74802887105747) true).map Grid.toRows)
private def box27686_4_gram541_right : Option (Grid 12) := box27686_4_gram541_rightRows.map Grid.ofRows
private theorem box27686_4_gram541_right_eq : splitChild? row27686Orientation.signs box27686_4_gram541_run0 0 0 1 10 (74802887105747) true = box27686_4_gram541_right := by decide +kernel

private def box27686_4_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram541_left.bind (run row27686Orientation.signs 12 0x765384a18571632060725471645184a787a175a154a1a471))).map Grid.toRows)
private def box27686_4_gram542_run0 : Option (Grid 12) := box27686_4_gram542_run0Rows.map Grid.ofRows
private theorem box27686_4_gram542_run0_eq : (box27686_4_gram541_left.bind (run row27686Orientation.signs 12 0x765384a18571632060725471645184a787a175a154a1a471)) = box27686_4_gram542_run0 := by decide +kernel

private theorem box27686_4_gram542_run : box27686_4_gram541_left.bind (run row27686Orientation.signs 12 0x765384a18571632060725471645184a787a175a154a1a471) = box27686_4_gram542_run0 :=
  box27686_4_gram542_run0_eq

private def box27686_4_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram542_run0 0 0 3 7 (101831713625997) false).map Grid.toRows)
private def box27686_4_gram542_left : Option (Grid 12) := box27686_4_gram542_leftRows.map Grid.ofRows
private theorem box27686_4_gram542_left_eq : splitChild? row27686Orientation.signs box27686_4_gram542_run0 0 0 3 7 (101831713625997) false = box27686_4_gram542_left := by decide +kernel

private def box27686_4_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram542_run0 0 0 3 7 (101831713625997) true).map Grid.toRows)
private def box27686_4_gram542_right : Option (Grid 12) := box27686_4_gram542_rightRows.map Grid.ofRows
private theorem box27686_4_gram542_right_eq : splitChild? row27686Orientation.signs box27686_4_gram542_run0 0 0 3 7 (101831713625997) true = box27686_4_gram542_right := by decide +kernel

private def box27686_4_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram542_left.bind (run row27686Orientation.signs 24 0x81766175763287a163a886a5a685a6536352857132708640632064a5a68585735273817380736072a371537170313270))).map Grid.toRows)
private def box27686_4_gram543_run0 : Option (Grid 12) := box27686_4_gram543_run0Rows.map Grid.ofRows
private theorem box27686_4_gram543_run0_eq : (box27686_4_gram542_left.bind (run row27686Orientation.signs 24 0x81766175763287a163a886a5a685a6536352857132708640632064a5a68585735273817380736072a371537170313270)) = box27686_4_gram543_run0 := by decide +kernel

private theorem box27686_4_gram543_run : box27686_4_gram542_left.bind (run row27686Orientation.signs 24 0x81766175763287a163a886a5a685a6536352857132708640632064a5a68585735273817380736072a371537170313270) = box27686_4_gram543_run0 :=
  box27686_4_gram543_run0_eq

def box27686_4_gram543 : Tree 12 := .close 24 0x81766175763287a163a886a5a685a6536352857132708640632064a5a68585735273817380736072a371537170313270
private theorem box27686_4_gram543_checked : box27686_4_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram542_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram543_run (by decide +kernel)

private def box27686_4_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram542_right.bind (run row27686Orientation.signs 32 0x2186867561758265857382735263763263a8a685a65376536352857186406320527321738073607287a184a16451405150318490327061a5a68585738173807350737653a37153717031))).map Grid.toRows)
private def box27686_4_gram544_run0 : Option (Grid 12) := box27686_4_gram544_run0Rows.map Grid.ofRows
private theorem box27686_4_gram544_run0_eq : (box27686_4_gram542_right.bind (run row27686Orientation.signs 32 0x2186867561758265857382735263763263a8a685a65376536352857186406320527321738073607287a184a16451405150318490327061a5a68585738173807350737653a37153717031)) = box27686_4_gram544_run0 := by decide +kernel

private def box27686_4_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram544_run0.bind (run row27686Orientation.signs 5 0x21868675617582658573))).map Grid.toRows)
private def box27686_4_gram544_run32 : Option (Grid 12) := box27686_4_gram544_run32Rows.map Grid.ofRows
private theorem box27686_4_gram544_run32_eq : (box27686_4_gram544_run0.bind (run row27686Orientation.signs 5 0x21868675617582658573)) = box27686_4_gram544_run32 := by decide +kernel

private theorem box27686_4_gram544_run : box27686_4_gram542_right.bind (run row27686Orientation.signs 37 0x2186867561758265857382735263763263a8a685a65376536352857186406320527321738073607287a184a16451405150318490327061a5a68585738173807350737653a37153717031) = box27686_4_gram544_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x2186867561758265857382735263763263a8a685a65376536352857186406320527321738073607287a184a16451405150318490327061a5a68585738173807350737653a37153717031 box27686_4_gram544_run0_eq (box27686_4_gram544_run32_eq)

def box27686_4_gram544 : Tree 12 := .close 37 0x2186867561758265857382735263763263a8a685a65376536352857186406320527321738073607287a184a16451405150318490327061a5a68585738173807350737653a37153717031
private theorem box27686_4_gram544_checked : box27686_4_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram542_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram544_run (by decide +kernel)

def box27686_4_gram542 : Tree 12 := .split 12 0x765384a18571632060725471645184a787a175a154a1a471 3 7 (101831713625997) box27686_4_gram543 box27686_4_gram544
private theorem box27686_4_gram542_checked : box27686_4_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram542_run box27686_4_gram542_left_eq box27686_4_gram542_right_eq box27686_4_gram543_checked box27686_4_gram544_checked

private def box27686_4_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram541_right.bind (run row27686Orientation.signs 16 0x76536320607276536320607287a154715371405184a78173507375a154a1a471))).map Grid.toRows)
private def box27686_4_gram545_run0 : Option (Grid 12) := box27686_4_gram545_run0Rows.map Grid.ofRows
private theorem box27686_4_gram545_run0_eq : (box27686_4_gram541_right.bind (run row27686Orientation.signs 16 0x76536320607276536320607287a154715371405184a78173507375a154a1a471)) = box27686_4_gram545_run0 := by decide +kernel

private theorem box27686_4_gram545_run : box27686_4_gram541_right.bind (run row27686Orientation.signs 16 0x76536320607276536320607287a154715371405184a78173507375a154a1a471) = box27686_4_gram545_run0 :=
  box27686_4_gram545_run0_eq

private def box27686_4_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram545_run0 0 0 3 7 (101831713625997) false).map Grid.toRows)
private def box27686_4_gram545_left : Option (Grid 12) := box27686_4_gram545_leftRows.map Grid.ofRows
private theorem box27686_4_gram545_left_eq : splitChild? row27686Orientation.signs box27686_4_gram545_run0 0 0 3 7 (101831713625997) false = box27686_4_gram545_left := by decide +kernel

private def box27686_4_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram545_run0 0 0 3 7 (101831713625997) true).map Grid.toRows)
private def box27686_4_gram545_right : Option (Grid 12) := box27686_4_gram545_rightRows.map Grid.ofRows
private theorem box27686_4_gram545_right_eq : splitChild? row27686Orientation.signs box27686_4_gram545_run0 0 0 3 7 (101831713625997) true = box27686_4_gram545_right := by decide +kernel

private def box27686_4_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram545_left.bind (run row27686Orientation.signs 32 0x96b898b6967586759783857387a19671857195417621984096b886a561a5978381732173a65376539143635287a184a185714051503184a0849032709830632043a752738173a073807350736072a371537170313270))).map Grid.toRows)
private def box27686_4_gram546_run0 : Option (Grid 12) := box27686_4_gram546_run0Rows.map Grid.ofRows
private theorem box27686_4_gram546_run0_eq : (box27686_4_gram545_left.bind (run row27686Orientation.signs 32 0x96b898b6967586759783857387a19671857195417621984096b886a561a5978381732173a65376539143635287a184a185714051503184a0849032709830632043a752738173a073807350736072a371537170313270)) = box27686_4_gram546_run0 := by decide +kernel

private def box27686_4_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram546_run0.bind (run row27686Orientation.signs 11 0x96b898b6967586759783857387a19671857195417621))).map Grid.toRows)
private def box27686_4_gram546_run32 : Option (Grid 12) := box27686_4_gram546_run32Rows.map Grid.ofRows
private theorem box27686_4_gram546_run32_eq : (box27686_4_gram546_run0.bind (run row27686Orientation.signs 11 0x96b898b6967586759783857387a19671857195417621)) = box27686_4_gram546_run32 := by decide +kernel

private theorem box27686_4_gram546_run : box27686_4_gram545_left.bind (run row27686Orientation.signs 43 0x96b898b6967586759783857387a19671857195417621984096b886a561a5978381732173a65376539143635287a184a185714051503184a0849032709830632043a752738173a073807350736072a371537170313270) = box27686_4_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b6967586759783857387a19671857195417621984096b886a561a5978381732173a65376539143635287a184a185714051503184a0849032709830632043a752738173a073807350736072a371537170313270 box27686_4_gram546_run0_eq (box27686_4_gram546_run32_eq)

def box27686_4_gram546 : Tree 12 := .close 43 0x96b898b6967586759783857387a19671857195417621984096b886a561a5978381732173a65376539143635287a184a185714051503184a0849032709830632043a752738173a073807350736072a371537170313270
private theorem box27686_4_gram546_checked : box27686_4_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram546_run (by decide +kernel)

private def box27686_4_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram545_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867585719541762196b886a561a5978391838573a6537653635287a1632060725273817321737653327098306320807391436072a3715371437170313270))).map Grid.toRows)
private def box27686_4_gram547_run0 : Option (Grid 12) := box27686_4_gram547_run0Rows.map Grid.ofRows
private theorem box27686_4_gram547_run0_eq : (box27686_4_gram545_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867585719541762196b886a561a5978391838573a6537653635287a1632060725273817321737653327098306320807391436072a3715371437170313270)) = box27686_4_gram547_run0 := by decide +kernel

private def box27686_4_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram547_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_4_gram547_run32 : Option (Grid 12) := box27686_4_gram547_run32Rows.map Grid.ofRows
private theorem box27686_4_gram547_run32_eq : (box27686_4_gram547_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_4_gram547_run32 := by decide +kernel

private theorem box27686_4_gram547_run : box27686_4_gram545_right.bind (run row27686Orientation.signs 36 0x63b996b8b39898b69675867585719541762196b886a561a5978391838573a6537653635287a1632060725273817321737653327098306320807391436072a3715371437170313270) = box27686_4_gram547_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b69675867585719541762196b886a561a5978391838573a6537653635287a1632060725273817321737653327098306320807391436072a3715371437170313270 box27686_4_gram547_run0_eq (box27686_4_gram547_run32_eq)

def box27686_4_gram547 : Tree 12 := .close 36 0x63b996b8b39898b69675867585719541762196b886a561a5978391838573a6537653635287a1632060725273817321737653327098306320807391436072a3715371437170313270
private theorem box27686_4_gram547_checked : box27686_4_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram545_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram547_run (by decide +kernel)

def box27686_4_gram545 : Tree 12 := .split 16 0x76536320607276536320607287a154715371405184a78173507375a154a1a471 3 7 (101831713625997) box27686_4_gram546 box27686_4_gram547
private theorem box27686_4_gram545_checked : box27686_4_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram545_run box27686_4_gram545_left_eq box27686_4_gram545_right_eq box27686_4_gram546_checked box27686_4_gram547_checked

def box27686_4_gram541 : Tree 12 := .split 2 0x32707031 1 10 (74802887105747) box27686_4_gram542 box27686_4_gram545
private theorem box27686_4_gram541_checked : box27686_4_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram541_run box27686_4_gram541_left_eq box27686_4_gram541_right_eq box27686_4_gram542_checked box27686_4_gram545_checked

def box27686_4_gram539 : Tree 12 := .split 0 0x0 1 7 (-27563401360259) box27686_4_gram540 box27686_4_gram541
private theorem box27686_4_gram539_checked : box27686_4_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram533_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram539_run box27686_4_gram539_left_eq box27686_4_gram539_right_eq box27686_4_gram540_checked box27686_4_gram541_checked

def box27686_4_gram533 : Tree 12 := .split 1 0x87a1 3 7 (95779963080124) box27686_4_gram534 box27686_4_gram539
theorem box27686_4_gram533_checked : box27686_4_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram532_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram533_run box27686_4_gram533_left_eq box27686_4_gram533_right_eq box27686_4_gram534_checked box27686_4_gram539_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
