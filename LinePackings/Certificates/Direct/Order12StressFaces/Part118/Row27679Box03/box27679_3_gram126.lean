module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_3_gram126_run : box27679_3_gram70_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram70_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram70_right

private def box27679_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram70_right 0 0 3 4 (164699247287208) false).map Grid.toRows)
private def box27679_3_gram126_left : Option (Grid 12) := box27679_3_gram126_leftRows.map Grid.ofRows
private theorem box27679_3_gram126_left_eq : splitChild? row27679Orientation.signs box27679_3_gram70_right 0 0 3 4 (164699247287208) false = box27679_3_gram126_left := by decide +kernel

private def box27679_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram70_right 0 0 3 4 (164699247287208) true).map Grid.toRows)
private def box27679_3_gram126_right : Option (Grid 12) := box27679_3_gram126_rightRows.map Grid.ofRows
private theorem box27679_3_gram126_right_eq : splitChild? row27679Orientation.signs box27679_3_gram70_right 0 0 3 4 (164699247287208) true = box27679_3_gram126_right := by decide +kernel

private def box27679_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram126_left.bind (run row27679Orientation.signs 3 0xb184b1939143))).map Grid.toRows)
private def box27679_3_gram127_run0 : Option (Grid 12) := box27679_3_gram127_run0Rows.map Grid.ofRows
private theorem box27679_3_gram127_run0_eq : (box27679_3_gram126_left.bind (run row27679Orientation.signs 3 0xb184b1939143)) = box27679_3_gram127_run0 := by decide +kernel

private theorem box27679_3_gram127_run : box27679_3_gram126_left.bind (run row27679Orientation.signs 3 0xb184b1939143) = box27679_3_gram127_run0 :=
  box27679_3_gram127_run0_eq

private def box27679_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram127_run0 0 0 1 7 (-37946005361032) false).map Grid.toRows)
private def box27679_3_gram127_left : Option (Grid 12) := box27679_3_gram127_leftRows.map Grid.ofRows
private theorem box27679_3_gram127_left_eq : splitChild? row27679Orientation.signs box27679_3_gram127_run0 0 0 1 7 (-37946005361032) false = box27679_3_gram127_left := by decide +kernel

private def box27679_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram127_run0 0 0 1 7 (-37946005361032) true).map Grid.toRows)
private def box27679_3_gram127_right : Option (Grid 12) := box27679_3_gram127_rightRows.map Grid.ofRows
private theorem box27679_3_gram127_right_eq : splitChild? row27679Orientation.signs box27679_3_gram127_run0 0 0 1 7 (-37946005361032) true = box27679_3_gram127_right := by decide +kernel

private theorem box27679_3_gram128_run : box27679_3_gram127_left.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram127_left :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram127_left

private def box27679_3_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram127_left 0 0 3 4 (144416057547689) false).map Grid.toRows)
private def box27679_3_gram128_left : Option (Grid 12) := box27679_3_gram128_leftRows.map Grid.ofRows
private theorem box27679_3_gram128_left_eq : splitChild? row27679Orientation.signs box27679_3_gram127_left 0 0 3 4 (144416057547689) false = box27679_3_gram128_left := by decide +kernel

private def box27679_3_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram127_left 0 0 3 4 (144416057547689) true).map Grid.toRows)
private def box27679_3_gram128_right : Option (Grid 12) := box27679_3_gram128_rightRows.map Grid.ofRows
private theorem box27679_3_gram128_right_eq : splitChild? row27679Orientation.signs box27679_3_gram127_left 0 0 3 4 (144416057547689) true = box27679_3_gram128_right := by decide +kernel

private def box27679_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram128_left.bind (run row27679Orientation.signs 6 0xa187a8b7b781b741b1939143))).map Grid.toRows)
private def box27679_3_gram129_run0 : Option (Grid 12) := box27679_3_gram129_run0Rows.map Grid.ofRows
private theorem box27679_3_gram129_run0_eq : (box27679_3_gram128_left.bind (run row27679Orientation.signs 6 0xa187a8b7b781b741b1939143)) = box27679_3_gram129_run0 := by decide +kernel

private theorem box27679_3_gram129_run : box27679_3_gram128_left.bind (run row27679Orientation.signs 6 0xa187a8b7b781b741b1939143) = box27679_3_gram129_run0 :=
  box27679_3_gram129_run0_eq

private def box27679_3_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram129_run0 0 0 1 7 (-48504875463227) false).map Grid.toRows)
private def box27679_3_gram129_left : Option (Grid 12) := box27679_3_gram129_leftRows.map Grid.ofRows
private theorem box27679_3_gram129_left_eq : splitChild? row27679Orientation.signs box27679_3_gram129_run0 0 0 1 7 (-48504875463227) false = box27679_3_gram129_left := by decide +kernel

private def box27679_3_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram129_run0 0 0 1 7 (-48504875463227) true).map Grid.toRows)
private def box27679_3_gram129_right : Option (Grid 12) := box27679_3_gram129_rightRows.map Grid.ofRows
private theorem box27679_3_gram129_right_eq : splitChild? row27679Orientation.signs box27679_3_gram129_run0 0 0 1 7 (-48504875463227) true = box27679_3_gram129_right := by decide +kernel

private def box27679_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram129_left.bind (run row27679Orientation.signs 2 0x54719741))).map Grid.toRows)
private def box27679_3_gram130_run0 : Option (Grid 12) := box27679_3_gram130_run0Rows.map Grid.ofRows
private theorem box27679_3_gram130_run0_eq : (box27679_3_gram129_left.bind (run row27679Orientation.signs 2 0x54719741)) = box27679_3_gram130_run0 := by decide +kernel

private theorem box27679_3_gram130_run : box27679_3_gram129_left.bind (run row27679Orientation.signs 2 0x54719741) = box27679_3_gram130_run0 :=
  box27679_3_gram130_run0_eq

private def box27679_3_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram130_run0 0 0 3 4 (134274462677930) false).map Grid.toRows)
private def box27679_3_gram130_left : Option (Grid 12) := box27679_3_gram130_leftRows.map Grid.ofRows
private theorem box27679_3_gram130_left_eq : splitChild? row27679Orientation.signs box27679_3_gram130_run0 0 0 3 4 (134274462677930) false = box27679_3_gram130_left := by decide +kernel

private def box27679_3_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram130_run0 0 0 3 4 (134274462677930) true).map Grid.toRows)
private def box27679_3_gram130_right : Option (Grid 12) := box27679_3_gram130_rightRows.map Grid.ofRows
private theorem box27679_3_gram130_right_eq : splitChild? row27679Orientation.signs box27679_3_gram130_run0 0 0 3 4 (134274462677930) true = box27679_3_gram130_right := by decide +kernel

private def box27679_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram130_left.bind (run row27679Orientation.signs 32 0x4096648560838653607276815481867185718051504185ba86b984a76175b68475a3a8718671b5715471a371a49086b9a8b76197a387a087a17575a3b673763275a1b7819871a47132707620a897a397a097a1878193984360436072974170319840a3879143904380437341704164314031))).map Grid.toRows)
private def box27679_3_gram131_run0 : Option (Grid 12) := box27679_3_gram131_run0Rows.map Grid.ofRows
private theorem box27679_3_gram131_run0_eq : (box27679_3_gram130_left.bind (run row27679Orientation.signs 32 0x4096648560838653607276815481867185718051504185ba86b984a76175b68475a3a8718671b5715471a371a49086b9a8b76197a387a087a17575a3b673763275a1b7819871a47132707620a897a397a097a1878193984360436072974170319840a3879143904380437341704164314031)) = box27679_3_gram131_run0 := by decide +kernel

private def box27679_3_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram131_run0.bind (run row27679Orientation.signs 25 0x4096648560838653607276815481867185718051504185ba86b984a76175b68475a3a8718671b5715471a371a49086b9a8b7))).map Grid.toRows)
private def box27679_3_gram131_run32 : Option (Grid 12) := box27679_3_gram131_run32Rows.map Grid.ofRows
private theorem box27679_3_gram131_run32_eq : (box27679_3_gram131_run0.bind (run row27679Orientation.signs 25 0x4096648560838653607276815481867185718051504185ba86b984a76175b68475a3a8718671b5715471a371a49086b9a8b7)) = box27679_3_gram131_run32 := by decide +kernel

private theorem box27679_3_gram131_run : box27679_3_gram130_left.bind (run row27679Orientation.signs 57 0x4096648560838653607276815481867185718051504185ba86b984a76175b68475a3a8718671b5715471a371a49086b9a8b76197a387a087a17575a3b673763275a1b7819871a47132707620a897a397a097a1878193984360436072974170319840a3879143904380437341704164314031) = box27679_3_gram131_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0x4096648560838653607276815481867185718051504185ba86b984a76175b68475a3a8718671b5715471a371a49086b9a8b76197a387a087a17575a3b673763275a1b7819871a47132707620a897a397a097a1878193984360436072974170319840a3879143904380437341704164314031 box27679_3_gram131_run0_eq (box27679_3_gram131_run32_eq)

def box27679_3_gram131 : Tree 12 := .close 57 0x4096648560838653607276815481867185718051504185ba86b984a76175b68475a3a8718671b5715471a371a49086b9a8b76197a387a087a17575a3b673763275a1b7819871a47132707620a897a397a097a1878193984360436072974170319840a3879143904380437341704164314031
private theorem box27679_3_gram131_checked : box27679_3_gram131.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram130_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram131_run (by decide +kernel)

private def box27679_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram130_right.bind (run row27679Orientation.signs 28 0x3275326575a352a3a273a3715371a376a17575a375635263763232707620a397a65360436072974170417031a397a3879143734153414031))).map Grid.toRows)
private def box27679_3_gram132_run0 : Option (Grid 12) := box27679_3_gram132_run0Rows.map Grid.ofRows
private theorem box27679_3_gram132_run0_eq : (box27679_3_gram130_right.bind (run row27679Orientation.signs 28 0x3275326575a352a3a273a3715371a376a17575a375635263763232707620a397a65360436072974170417031a397a3879143734153414031)) = box27679_3_gram132_run0 := by decide +kernel

private theorem box27679_3_gram132_run : box27679_3_gram130_right.bind (run row27679Orientation.signs 28 0x3275326575a352a3a273a3715371a376a17575a375635263763232707620a397a65360436072974170417031a397a3879143734153414031) = box27679_3_gram132_run0 :=
  box27679_3_gram132_run0_eq

def box27679_3_gram132 : Tree 12 := .close 28 0x3275326575a352a3a273a3715371a376a17575a375635263763232707620a397a65360436072974170417031a397a3879143734153414031
private theorem box27679_3_gram132_checked : box27679_3_gram132.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram130_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram132_run (by decide +kernel)

def box27679_3_gram130 : Tree 12 := .split 2 0x54719741 3 4 (134274462677930) box27679_3_gram131 box27679_3_gram132
private theorem box27679_3_gram130_checked : box27679_3_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram129_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram130_run box27679_3_gram130_left_eq box27679_3_gram130_right_eq box27679_3_gram131_checked box27679_3_gram132_checked

private def box27679_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram129_right.bind (run row27679Orientation.signs 32 0x406364536372607254715371327170515341703121307385326552737653504375815481857185baa871b5713270a8b7a17575a3b19375a1b78153417031a397a387a187a175a8b4b384b174a4718471547197417341))).map Grid.toRows)
private def box27679_3_gram133_run0 : Option (Grid 12) := box27679_3_gram133_run0Rows.map Grid.ofRows
private theorem box27679_3_gram133_run0_eq : (box27679_3_gram129_right.bind (run row27679Orientation.signs 32 0x406364536372607254715371327170515341703121307385326552737653504375815481857185baa871b5713270a8b7a17575a3b19375a1b78153417031a397a387a187a175a8b4b384b174a4718471547197417341)) = box27679_3_gram133_run0 := by decide +kernel

private def box27679_3_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram133_run0.bind (run row27679Orientation.signs 11 0x40636453637260725471537132717051534170312130))).map Grid.toRows)
private def box27679_3_gram133_run32 : Option (Grid 12) := box27679_3_gram133_run32Rows.map Grid.ofRows
private theorem box27679_3_gram133_run32_eq : (box27679_3_gram133_run0.bind (run row27679Orientation.signs 11 0x40636453637260725471537132717051534170312130)) = box27679_3_gram133_run32 := by decide +kernel

private theorem box27679_3_gram133_run : box27679_3_gram129_right.bind (run row27679Orientation.signs 43 0x406364536372607254715371327170515341703121307385326552737653504375815481857185baa871b5713270a8b7a17575a3b19375a1b78153417031a397a387a187a175a8b4b384b174a4718471547197417341) = box27679_3_gram133_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x406364536372607254715371327170515341703121307385326552737653504375815481857185baa871b5713270a8b7a17575a3b19375a1b78153417031a397a387a187a175a8b4b384b174a4718471547197417341 box27679_3_gram133_run0_eq (box27679_3_gram133_run32_eq)

def box27679_3_gram133 : Tree 12 := .close 43 0x406364536372607254715371327170515341703121307385326552737653504375815481857185baa871b5713270a8b7a17575a3b19375a1b78153417031a397a387a187a175a8b4b384b174a4718471547197417341
private theorem box27679_3_gram133_checked : box27679_3_gram133.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram129_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram133_run (by decide +kernel)

def box27679_3_gram129 : Tree 12 := .split 6 0xa187a8b7b781b741b1939143 1 7 (-48504875463227) box27679_3_gram130 box27679_3_gram133
private theorem box27679_3_gram129_checked : box27679_3_gram129.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram128_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram129_run box27679_3_gram129_left_eq box27679_3_gram129_right_eq box27679_3_gram130_checked box27679_3_gram133_checked

private def box27679_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram128_right.bind (run row27679Orientation.signs 15 0x21303270a8b7b193b781b74170319140b384b19398439143904373414031))).map Grid.toRows)
private def box27679_3_gram134_run0 : Option (Grid 12) := box27679_3_gram134_run0Rows.map Grid.ofRows
private theorem box27679_3_gram134_run0_eq : (box27679_3_gram128_right.bind (run row27679Orientation.signs 15 0x21303270a8b7b193b781b74170319140b384b19398439143904373414031)) = box27679_3_gram134_run0 := by decide +kernel

private theorem box27679_3_gram134_run : box27679_3_gram128_right.bind (run row27679Orientation.signs 15 0x21303270a8b7b193b781b74170319140b384b19398439143904373414031) = box27679_3_gram134_run0 :=
  box27679_3_gram134_run0_eq

private def box27679_3_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram134_run0 0 0 1 7 (-48504875463227) false).map Grid.toRows)
private def box27679_3_gram134_left : Option (Grid 12) := box27679_3_gram134_leftRows.map Grid.ofRows
private theorem box27679_3_gram134_left_eq : splitChild? row27679Orientation.signs box27679_3_gram134_run0 0 0 1 7 (-48504875463227) false = box27679_3_gram134_left := by decide +kernel

private def box27679_3_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram134_run0 0 0 1 7 (-48504875463227) true).map Grid.toRows)
private def box27679_3_gram134_right : Option (Grid 12) := box27679_3_gram134_rightRows.map Grid.ofRows
private theorem box27679_3_gram134_right_eq : splitChild? row27679Orientation.signs box27679_3_gram134_run0 0 0 1 7 (-48504875463227) true = box27679_3_gram134_right := by decide +kernel

private def box27679_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram134_left.bind (run row27679Orientation.signs 32 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a6737653b7817581a871b5718571a371a341534185baa8b7b1a5a17575a37563b781b5715471a3415341b1a5a17575a375638653b5715471a3415341a17575a3756375a1a4715471a3415341a17575a1a4715471a175756375a15341a17575a164715471a175617375637632534132709840a397a187807376535471974173417041))).map Grid.toRows)
private def box27679_3_gram135_run0 : Option (Grid 12) := box27679_3_gram135_run0Rows.map Grid.ofRows
private theorem box27679_3_gram135_run0_eq : (box27679_3_gram134_left.bind (run row27679Orientation.signs 32 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a6737653b7817581a871b5718571a371a341534185baa8b7b1a5a17575a37563b781b5715471a3415341b1a5a17575a375638653b5715471a3415341a17575a3756375a1a4715471a3415341a17575a1a4715471a175756375a15341a17575a164715471a175617375637632534132709840a397a187807376535471974173417041)) = box27679_3_gram135_run0 := by decide +kernel

private def box27679_3_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram135_run0.bind (run row27679Orientation.signs 32 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a6737653b7817581a871b5718571a371a341534185baa8b7b1a5a17575a37563b781b5715471a3415341b1a5a17575a375638653b5715471a3415341a17575a37563))).map Grid.toRows)
private def box27679_3_gram135_run32 : Option (Grid 12) := box27679_3_gram135_run32Rows.map Grid.ofRows
private theorem box27679_3_gram135_run32_eq : (box27679_3_gram135_run0.bind (run row27679Orientation.signs 32 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a6737653b7817581a871b5718571a371a341534185baa8b7b1a5a17575a37563b781b5715471a3415341b1a5a17575a375638653b5715471a3415341a17575a37563)) = box27679_3_gram135_run32 := by decide +kernel

private def box27679_3_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram135_run32.bind (run row27679Orientation.signs 23 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a673))).map Grid.toRows)
private def box27679_3_gram135_run64 : Option (Grid 12) := box27679_3_gram135_run64Rows.map Grid.ofRows
private theorem box27679_3_gram135_run64_eq : (box27679_3_gram135_run32.bind (run row27679Orientation.signs 23 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a673)) = box27679_3_gram135_run64 := by decide +kernel

private theorem box27679_3_gram135_run : box27679_3_gram134_left.bind (run row27679Orientation.signs 87 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a6737653b7817581a871b5718571a371a341534185baa8b7b1a5a17575a37563b781b5715471a3415341b1a5a17575a375638653b5715471a3415341a17575a3756375a1a4715471a3415341a17575a1a4715471a175756375a15341a17575a164715471a175617375637632534132709840a397a187807376535471974173417041) = box27679_3_gram135_run64 :=
  run_from_eq row27679Orientation.signs 32 55 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a6737653b7817581a871b5718571a371a341534185baa8b7b1a5a17575a37563b781b5715471a3415341b1a5a17575a375638653b5715471a3415341a17575a3756375a1a4715471a3415341a17575a1a4715471a175756375a15341a17575a164715471a175617375637632534132709840a397a187807376535471974173417041 box27679_3_gram135_run0_eq (run_from_eq row27679Orientation.signs 32 23 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a6737653b7817581a871b5718571a371a341534185baa8b7b1a5a17575a37563b781b5715471a3415341b1a5a17575a375638653b5715471a3415341a17575a37563 box27679_3_gram135_run32_eq (box27679_3_gram135_run64_eq))

def box27679_3_gram135 : Tree 12 := .close 87 0xa087a09670866083a67380637063a65386537653604360727581a971867185ba86b9a3b8a187a08761a5b673a6737653b7817581a871b5718571a371a341534185baa8b7b1a5a17575a37563b781b5715471a3415341b1a5a17575a375638653b5715471a3415341a17575a3756375a1a4715471a3415341a17575a1a4715471a175756375a15341a17575a164715471a175617375637632534132709840a397a187807376535471974173417041
private theorem box27679_3_gram135_checked : box27679_3_gram135.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram134_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram135_run (by decide +kernel)

private def box27679_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram134_right.bind (run row27679Orientation.signs 22 0xa17575a375637632a37153413210a187a1752173327021303210a8b7a3972173b78154719741734170417031))).map Grid.toRows)
private def box27679_3_gram136_run0 : Option (Grid 12) := box27679_3_gram136_run0Rows.map Grid.ofRows
private theorem box27679_3_gram136_run0_eq : (box27679_3_gram134_right.bind (run row27679Orientation.signs 22 0xa17575a375637632a37153413210a187a1752173327021303210a8b7a3972173b78154719741734170417031)) = box27679_3_gram136_run0 := by decide +kernel

private theorem box27679_3_gram136_run : box27679_3_gram134_right.bind (run row27679Orientation.signs 22 0xa17575a375637632a37153413210a187a1752173327021303210a8b7a3972173b78154719741734170417031) = box27679_3_gram136_run0 :=
  box27679_3_gram136_run0_eq

def box27679_3_gram136 : Tree 12 := .close 22 0xa17575a375637632a37153413210a187a1752173327021303210a8b7a3972173b78154719741734170417031
private theorem box27679_3_gram136_checked : box27679_3_gram136.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram134_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram136_run (by decide +kernel)

def box27679_3_gram134 : Tree 12 := .split 15 0x21303270a8b7b193b781b74170319140b384b19398439143904373414031 1 7 (-48504875463227) box27679_3_gram135 box27679_3_gram136
private theorem box27679_3_gram134_checked : box27679_3_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram128_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram134_run box27679_3_gram134_left_eq box27679_3_gram134_right_eq box27679_3_gram135_checked box27679_3_gram136_checked

def box27679_3_gram128 : Tree 12 := .split 0 0x0 3 4 (144416057547689) box27679_3_gram129 box27679_3_gram134
private theorem box27679_3_gram128_checked : box27679_3_gram128.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram127_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram128_run box27679_3_gram128_left_eq box27679_3_gram128_right_eq box27679_3_gram129_checked box27679_3_gram134_checked

private def box27679_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram127_right.bind (run row27679Orientation.signs 32 0x806386536072867185718031703185ba73858054765375815481b57185bab57375a15031a187b781a87185415341a8b7b174a1748174b78184715471b7417341))).map Grid.toRows)
private def box27679_3_gram137_run0 : Option (Grid 12) := box27679_3_gram137_run0Rows.map Grid.ofRows
private theorem box27679_3_gram137_run0_eq : (box27679_3_gram127_right.bind (run row27679Orientation.signs 32 0x806386536072867185718031703185ba73858054765375815481b57185bab57375a15031a187b781a87185415341a8b7b174a1748174b78184715471b7417341)) = box27679_3_gram137_run0 := by decide +kernel

private theorem box27679_3_gram137_run : box27679_3_gram127_right.bind (run row27679Orientation.signs 32 0x806386536072867185718031703185ba73858054765375815481b57185bab57375a15031a187b781a87185415341a8b7b174a1748174b78184715471b7417341) = box27679_3_gram137_run0 :=
  box27679_3_gram137_run0_eq

def box27679_3_gram137 : Tree 12 := .close 32 0x806386536072867185718031703185ba73858054765375815481b57185bab57375a15031a187b781a87185415341a8b7b174a1748174b78184715471b7417341
private theorem box27679_3_gram137_checked : box27679_3_gram137.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram127_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram137_run (by decide +kernel)

def box27679_3_gram127 : Tree 12 := .split 3 0xb184b1939143 1 7 (-37946005361032) box27679_3_gram128 box27679_3_gram137
private theorem box27679_3_gram127_checked : box27679_3_gram127.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram126_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram127_run box27679_3_gram127_left_eq box27679_3_gram127_right_eq box27679_3_gram128_checked box27679_3_gram137_checked

private def box27679_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram126_right.bind (run row27679Orientation.signs 6 0x703232707032327070317341))).map Grid.toRows)
private def box27679_3_gram138_run0 : Option (Grid 12) := box27679_3_gram138_run0Rows.map Grid.ofRows
private theorem box27679_3_gram138_run0_eq : (box27679_3_gram126_right.bind (run row27679Orientation.signs 6 0x703232707032327070317341)) = box27679_3_gram138_run0 := by decide +kernel

private theorem box27679_3_gram138_run : box27679_3_gram126_right.bind (run row27679Orientation.signs 6 0x703232707032327070317341) = box27679_3_gram138_run0 :=
  box27679_3_gram138_run0_eq

private def box27679_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram138_run0 0 0 1 7 (-37946005361032) false).map Grid.toRows)
private def box27679_3_gram138_left : Option (Grid 12) := box27679_3_gram138_leftRows.map Grid.ofRows
private theorem box27679_3_gram138_left_eq : splitChild? row27679Orientation.signs box27679_3_gram138_run0 0 0 1 7 (-37946005361032) false = box27679_3_gram138_left := by decide +kernel

private def box27679_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram138_run0 0 0 1 7 (-37946005361032) true).map Grid.toRows)
private def box27679_3_gram138_right : Option (Grid 12) := box27679_3_gram138_rightRows.map Grid.ofRows
private theorem box27679_3_gram138_right_eq : splitChild? row27679Orientation.signs box27679_3_gram138_run0 0 0 1 7 (-37946005361032) true = box27679_3_gram138_right := by decide +kernel

private def box27679_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram138_left.bind (run row27679Orientation.signs 28 0x71656173763275a13210a187a175217375637632a82121303210a17582732173756376328271213032102173213032102173734132702130))).map Grid.toRows)
private def box27679_3_gram139_run0 : Option (Grid 12) := box27679_3_gram139_run0Rows.map Grid.ofRows
private theorem box27679_3_gram139_run0_eq : (box27679_3_gram138_left.bind (run row27679Orientation.signs 28 0x71656173763275a13210a187a175217375637632a82121303210a17582732173756376328271213032102173213032102173734132702130)) = box27679_3_gram139_run0 := by decide +kernel

private theorem box27679_3_gram139_run : box27679_3_gram138_left.bind (run row27679Orientation.signs 28 0x71656173763275a13210a187a175217375637632a82121303210a17582732173756376328271213032102173213032102173734132702130) = box27679_3_gram139_run0 :=
  box27679_3_gram139_run0_eq

def box27679_3_gram139 : Tree 12 := .close 28 0x71656173763275a13210a187a175217375637632a82121303210a17582732173756376328271213032102173213032102173734132702130
private theorem box27679_3_gram139_checked : box27679_3_gram139.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram138_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram139_run (by decide +kernel)

private def box27679_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram138_right.bind (run row27679Orientation.signs 5 0x80438471718381737341))).map Grid.toRows)
private def box27679_3_gram140_run0 : Option (Grid 12) := box27679_3_gram140_run0Rows.map Grid.ofRows
private theorem box27679_3_gram140_run0_eq : (box27679_3_gram138_right.bind (run row27679Orientation.signs 5 0x80438471718381737341)) = box27679_3_gram140_run0 := by decide +kernel

private theorem box27679_3_gram140_run : box27679_3_gram138_right.bind (run row27679Orientation.signs 5 0x80438471718381737341) = box27679_3_gram140_run0 :=
  box27679_3_gram140_run0_eq

def box27679_3_gram140 : Tree 12 := .close 5 0x80438471718381737341
private theorem box27679_3_gram140_checked : box27679_3_gram140.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram138_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram140_run (by decide +kernel)

def box27679_3_gram138 : Tree 12 := .split 6 0x703232707032327070317341 1 7 (-37946005361032) box27679_3_gram139 box27679_3_gram140
private theorem box27679_3_gram138_checked : box27679_3_gram138.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram126_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram138_run box27679_3_gram138_left_eq box27679_3_gram138_right_eq box27679_3_gram139_checked box27679_3_gram140_checked

def box27679_3_gram126 : Tree 12 := .split 0 0x0 3 4 (164699247287208) box27679_3_gram127 box27679_3_gram138
theorem box27679_3_gram126_checked : box27679_3_gram126.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram70_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram126_run box27679_3_gram126_left_eq box27679_3_gram126_right_eq box27679_3_gram127_checked box27679_3_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
