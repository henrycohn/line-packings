module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1489_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_18_gram1490_run0 : Option (Grid 12) := box27686_18_gram1490_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1490_run0_eq : (box27686_18_gram1489_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_18_gram1490_run0 := by decide +kernel

private theorem box27686_18_gram1490_run : box27686_18_gram1489_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_18_gram1490_run0 :=
  box27686_18_gram1490_run0_eq

private def box27686_18_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1490_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram1490_left : Option (Grid 12) := box27686_18_gram1490_leftRows.map Grid.ofRows
private theorem box27686_18_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1490_run0 0 0 3 7 (100117796505132) false = box27686_18_gram1490_left := by decide +kernel

private def box27686_18_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1490_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram1490_right : Option (Grid 12) := box27686_18_gram1490_rightRows.map Grid.ofRows
private theorem box27686_18_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1490_run0 0 0 3 7 (100117796505132) true = box27686_18_gram1490_right := by decide +kernel

private def box27686_18_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1490_left.bind (run row27686Orientation.signs 4 0x9230954154314371))).map Grid.toRows)
private def box27686_18_gram1491_run0 : Option (Grid 12) := box27686_18_gram1491_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1491_run0_eq : (box27686_18_gram1490_left.bind (run row27686Orientation.signs 4 0x9230954154314371)) = box27686_18_gram1491_run0 := by decide +kernel

private theorem box27686_18_gram1491_run : box27686_18_gram1490_left.bind (run row27686Orientation.signs 4 0x9230954154314371) = box27686_18_gram1491_run0 :=
  box27686_18_gram1491_run0_eq

private def box27686_18_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1491_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1491_left : Option (Grid 12) := box27686_18_gram1491_leftRows.map Grid.ofRows
private theorem box27686_18_gram1491_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1491_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram1491_left := by decide +kernel

private def box27686_18_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1491_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1491_right : Option (Grid 12) := box27686_18_gram1491_rightRows.map Grid.ofRows
private theorem box27686_18_gram1491_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1491_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram1491_right := by decide +kernel

private def box27686_18_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1491_left.bind (run row27686Orientation.signs 18 0x81939840849384a080734031983084a787a3a073807350739143a471a371437132717031))).map Grid.toRows)
private def box27686_18_gram1492_run0 : Option (Grid 12) := box27686_18_gram1492_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1492_run0_eq : (box27686_18_gram1491_left.bind (run row27686Orientation.signs 18 0x81939840849384a080734031983084a787a3a073807350739143a471a371437132717031)) = box27686_18_gram1492_run0 := by decide +kernel

private theorem box27686_18_gram1492_run : box27686_18_gram1491_left.bind (run row27686Orientation.signs 18 0x81939840849384a080734031983084a787a3a073807350739143a471a371437132717031) = box27686_18_gram1492_run0 :=
  box27686_18_gram1492_run0_eq

private def box27686_18_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1492_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1492_left : Option (Grid 12) := box27686_18_gram1492_leftRows.map Grid.ofRows
private theorem box27686_18_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1492_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1492_left := by decide +kernel

private def box27686_18_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1492_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1492_right : Option (Grid 12) := box27686_18_gram1492_rightRows.map Grid.ofRows
private theorem box27686_18_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1492_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1492_right := by decide +kernel

private def box27686_18_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1492_left.bind (run row27686Orientation.signs 32 0xb562b281b57182712180b19882a7b19752b6b785b265917497838573b27382738173807387a185a1b781b5719741854187319840b398b198b18481939173b78140818741903184a084909840b1989174b7939783b1839173807387a184a084909840b398819380739174978387a19840819352739843a051503184a03270917484939783807387a15371705187a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_18_gram1493_run0 : Option (Grid 12) := box27686_18_gram1493_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1493_run0_eq : (box27686_18_gram1492_left.bind (run row27686Orientation.signs 32 0xb562b281b57182712180b19882a7b19752b6b785b265917497838573b27382738173807387a185a1b781b5719741854187319840b398b198b18481939173b78140818741903184a084909840b1989174b7939783b1839173807387a184a084909840b398819380739174978387a19840819352739843a051503184a03270917484939783807387a15371705187a3a07375a1a471a371a051)) = box27686_18_gram1493_run0 := by decide +kernel

private def box27686_18_gram1493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1493_run0.bind (run row27686Orientation.signs 32 0xb562b281b57182712180b19882a7b19752b6b785b265917497838573b27382738173807387a185a1b781b5719741854187319840b398b198b18481939173b78140818741903184a084909840b1989174b7939783b1839173))).map Grid.toRows)
private def box27686_18_gram1493_run32 : Option (Grid 12) := box27686_18_gram1493_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1493_run32_eq : (box27686_18_gram1493_run0.bind (run row27686Orientation.signs 32 0xb562b281b57182712180b19882a7b19752b6b785b265917497838573b27382738173807387a185a1b781b5719741854187319840b398b198b18481939173b78140818741903184a084909840b1989174b7939783b1839173)) = box27686_18_gram1493_run32 := by decide +kernel

private def box27686_18_gram1493_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1493_run32.bind (run row27686Orientation.signs 12 0xb562b281b57182712180b19882a7b19752b6b785b2659174))).map Grid.toRows)
private def box27686_18_gram1493_run64 : Option (Grid 12) := box27686_18_gram1493_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1493_run64_eq : (box27686_18_gram1493_run32.bind (run row27686Orientation.signs 12 0xb562b281b57182712180b19882a7b19752b6b785b2659174)) = box27686_18_gram1493_run64 := by decide +kernel

private theorem box27686_18_gram1493_run : box27686_18_gram1492_left.bind (run row27686Orientation.signs 76 0xb562b281b57182712180b19882a7b19752b6b785b265917497838573b27382738173807387a185a1b781b5719741854187319840b398b198b18481939173b78140818741903184a084909840b1989174b7939783b1839173807387a184a084909840b398819380739174978387a19840819352739843a051503184a03270917484939783807387a15371705187a3a07375a1a471a371a051) = box27686_18_gram1493_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb562b281b57182712180b19882a7b19752b6b785b265917497838573b27382738173807387a185a1b781b5719741854187319840b398b198b18481939173b78140818741903184a084909840b1989174b7939783b1839173807387a184a084909840b398819380739174978387a19840819352739843a051503184a03270917484939783807387a15371705187a3a07375a1a471a371a051 box27686_18_gram1493_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb562b281b57182712180b19882a7b19752b6b785b265917497838573b27382738173807387a185a1b781b5719741854187319840b398b198b18481939173b78140818741903184a084909840b1989174b7939783b1839173 box27686_18_gram1493_run32_eq (box27686_18_gram1493_run64_eq))

def box27686_18_gram1493 : Tree 12 := .close 76 0xb562b281b57182712180b19882a7b19752b6b785b265917497838573b27382738173807387a185a1b781b5719741854187319840b398b198b18481939173b78140818741903184a084909840b1989174b7939783b1839173807387a184a084909840b398819380739174978387a19840819352739843a051503184a03270917484939783807387a15371705187a3a07375a1a471a371a051
private theorem box27686_18_gram1493_checked : box27686_18_gram1493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1492_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1493_run (by decide +kernel)

private def box27686_18_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1492_right.bind (run row27686Orientation.signs 8 0x3270705143a775a154a1a471a371a051))).map Grid.toRows)
private def box27686_18_gram1494_run0 : Option (Grid 12) := box27686_18_gram1494_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1494_run0_eq : (box27686_18_gram1492_right.bind (run row27686Orientation.signs 8 0x3270705143a775a154a1a471a371a051)) = box27686_18_gram1494_run0 := by decide +kernel

private theorem box27686_18_gram1494_run : box27686_18_gram1492_right.bind (run row27686Orientation.signs 8 0x3270705143a775a154a1a471a371a051) = box27686_18_gram1494_run0 :=
  box27686_18_gram1494_run0_eq

private def box27686_18_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1494_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram1494_left : Option (Grid 12) := box27686_18_gram1494_leftRows.map Grid.ofRows
private theorem box27686_18_gram1494_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1494_run0 0 0 3 7 (94163367185730) false = box27686_18_gram1494_left := by decide +kernel

private def box27686_18_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1494_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram1494_right : Option (Grid 12) := box27686_18_gram1494_rightRows.map Grid.ofRows
private theorem box27686_18_gram1494_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1494_run0 0 0 3 7 (94163367185730) true = box27686_18_gram1494_right := by decide +kernel

private def box27686_18_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1494_left.bind (run row27686Orientation.signs 32 0x98b69675957186217621984096b882a761a5978382738073a653984376929672635287a18741862184a092a0a980a94097402130849381939783a2738273527380739543914390436372615287a195719741403182a03270213043a732a787a381935273a073765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1495_run0 : Option (Grid 12) := box27686_18_gram1495_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1495_run0_eq : (box27686_18_gram1494_left.bind (run row27686Orientation.signs 32 0x98b69675957186217621984096b882a761a5978382738073a653984376929672635287a18741862184a092a0a980a94097402130849381939783a2738273527380739543914390436372615287a195719741403182a03270213043a732a787a381935273a073765391436372a3715371437170313270)) = box27686_18_gram1495_run0 := by decide +kernel

private def box27686_18_gram1495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1495_run0.bind (run row27686Orientation.signs 27 0x98b69675957186217621984096b882a761a5978382738073a653984376929672635287a18741862184a092a0a980a940974021308493))).map Grid.toRows)
private def box27686_18_gram1495_run32 : Option (Grid 12) := box27686_18_gram1495_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1495_run32_eq : (box27686_18_gram1495_run0.bind (run row27686Orientation.signs 27 0x98b69675957186217621984096b882a761a5978382738073a653984376929672635287a18741862184a092a0a980a940974021308493)) = box27686_18_gram1495_run32 := by decide +kernel

private theorem box27686_18_gram1495_run : box27686_18_gram1494_left.bind (run row27686Orientation.signs 59 0x98b69675957186217621984096b882a761a5978382738073a653984376929672635287a18741862184a092a0a980a94097402130849381939783a2738273527380739543914390436372615287a195719741403182a03270213043a732a787a381935273a073765391436372a3715371437170313270) = box27686_18_gram1495_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b69675957186217621984096b882a761a5978382738073a653984376929672635287a18741862184a092a0a980a94097402130849381939783a2738273527380739543914390436372615287a195719741403182a03270213043a732a787a381935273a073765391436372a3715371437170313270 box27686_18_gram1495_run0_eq (box27686_18_gram1495_run32_eq)

def box27686_18_gram1495 : Tree 12 := .close 59 0x98b69675957186217621984096b882a761a5978382738073a653984376929672635287a18741862184a092a0a980a94097402130849381939783a2738273527380739543914390436372615287a195719741403182a03270213043a732a787a381935273a073765391436372a3715371437170313270
private theorem box27686_18_gram1495_checked : box27686_18_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1494_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1495_run (by decide +kernel)

private def box27686_18_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1494_right.bind (run row27686Orientation.signs 32 0x98b6967597839843954387a195718621762184a082a09740213061a584938193a2738073a653914363524031327043a732a787a35273a0739753765363725471a37153713271705175317031))).map Grid.toRows)
private def box27686_18_gram1496_run0 : Option (Grid 12) := box27686_18_gram1496_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1496_run0_eq : (box27686_18_gram1494_right.bind (run row27686Orientation.signs 32 0x98b6967597839843954387a195718621762184a082a09740213061a584938193a2738073a653914363524031327043a732a787a35273a0739753765363725471a37153713271705175317031)) = box27686_18_gram1496_run0 := by decide +kernel

private def box27686_18_gram1496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1496_run0.bind (run row27686Orientation.signs 6 0x98b6967597839843954387a1))).map Grid.toRows)
private def box27686_18_gram1496_run32 : Option (Grid 12) := box27686_18_gram1496_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1496_run32_eq : (box27686_18_gram1496_run0.bind (run row27686Orientation.signs 6 0x98b6967597839843954387a1)) = box27686_18_gram1496_run32 := by decide +kernel

private theorem box27686_18_gram1496_run : box27686_18_gram1494_right.bind (run row27686Orientation.signs 38 0x98b6967597839843954387a195718621762184a082a09740213061a584938193a2738073a653914363524031327043a732a787a35273a0739753765363725471a37153713271705175317031) = box27686_18_gram1496_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6967597839843954387a195718621762184a082a09740213061a584938193a2738073a653914363524031327043a732a787a35273a0739753765363725471a37153713271705175317031 box27686_18_gram1496_run0_eq (box27686_18_gram1496_run32_eq)

def box27686_18_gram1496 : Tree 12 := .close 38 0x98b6967597839843954387a195718621762184a082a09740213061a584938193a2738073a653914363524031327043a732a787a35273a0739753765363725471a37153713271705175317031
private theorem box27686_18_gram1496_checked : box27686_18_gram1496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1494_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1496_run (by decide +kernel)

def box27686_18_gram1494 : Tree 12 := .split 8 0x3270705143a775a154a1a471a371a051 3 7 (94163367185730) box27686_18_gram1495 box27686_18_gram1496
private theorem box27686_18_gram1494_checked : box27686_18_gram1494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1492_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1494_run box27686_18_gram1494_left_eq box27686_18_gram1494_right_eq box27686_18_gram1495_checked box27686_18_gram1496_checked

def box27686_18_gram1492 : Tree 12 := .split 18 0x81939840849384a080734031983084a787a3a073807350739143a471a371437132717031 1 10 (126806222895172) box27686_18_gram1493 box27686_18_gram1494
private theorem box27686_18_gram1492_checked : box27686_18_gram1492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1491_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1492_run box27686_18_gram1492_left_eq box27686_18_gram1492_right_eq box27686_18_gram1493_checked box27686_18_gram1494_checked

private def box27686_18_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1491_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_18_gram1497_run0 : Option (Grid 12) := box27686_18_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1497_run0_eq : (box27686_18_gram1491_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_18_gram1497_run0 := by decide +kernel

private theorem box27686_18_gram1497_run : box27686_18_gram1491_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_18_gram1497_run0 :=
  box27686_18_gram1497_run0_eq

private def box27686_18_gram1497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1497_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1497_left : Option (Grid 12) := box27686_18_gram1497_leftRows.map Grid.ofRows
private theorem box27686_18_gram1497_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1497_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1497_left := by decide +kernel

private def box27686_18_gram1497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1497_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1497_right : Option (Grid 12) := box27686_18_gram1497_rightRows.map Grid.ofRows
private theorem box27686_18_gram1497_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1497_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1497_right := by decide +kernel

private def box27686_18_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1497_left.bind (run row27686Orientation.signs 10 0x984084a0403184a743a7a073807375a1a471a051))).map Grid.toRows)
private def box27686_18_gram1498_run0 : Option (Grid 12) := box27686_18_gram1498_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1498_run0_eq : (box27686_18_gram1497_left.bind (run row27686Orientation.signs 10 0x984084a0403184a743a7a073807375a1a471a051)) = box27686_18_gram1498_run0 := by decide +kernel

private theorem box27686_18_gram1498_run : box27686_18_gram1497_left.bind (run row27686Orientation.signs 10 0x984084a0403184a743a7a073807375a1a471a051) = box27686_18_gram1498_run0 :=
  box27686_18_gram1498_run0_eq

private def box27686_18_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1498_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram1498_left : Option (Grid 12) := box27686_18_gram1498_leftRows.map Grid.ofRows
private theorem box27686_18_gram1498_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1498_run0 0 0 3 7 (94163367185730) false = box27686_18_gram1498_left := by decide +kernel

private def box27686_18_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1498_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram1498_right : Option (Grid 12) := box27686_18_gram1498_rightRows.map Grid.ofRows
private theorem box27686_18_gram1498_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1498_run0 0 0 3 7 (94163367185730) true = box27686_18_gram1498_right := by decide +kernel

private def box27686_18_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1498_left.bind (run row27686Orientation.signs 32 0x98b6967596718621762196b861a5a621862161a5a65363529840637282738073769287a19571973184a092a082a0a94081939783a2735273217380739143904387a14031327043a732a784938193a983a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1499_run0 : Option (Grid 12) := box27686_18_gram1499_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1499_run0_eq : (box27686_18_gram1498_left.bind (run row27686Orientation.signs 32 0x98b6967596718621762196b861a5a621862161a5a65363529840637282738073769287a19571973184a092a082a0a94081939783a2735273217380739143904387a14031327043a732a784938193a983a0739143a072a371537143717031)) = box27686_18_gram1499_run0 := by decide +kernel

private def box27686_18_gram1499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1499_run0.bind (run row27686Orientation.signs 15 0x98b6967596718621762196b861a5a621862161a5a6536352984063728273))).map Grid.toRows)
private def box27686_18_gram1499_run32 : Option (Grid 12) := box27686_18_gram1499_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1499_run32_eq : (box27686_18_gram1499_run0.bind (run row27686Orientation.signs 15 0x98b6967596718621762196b861a5a621862161a5a6536352984063728273)) = box27686_18_gram1499_run32 := by decide +kernel

private theorem box27686_18_gram1499_run : box27686_18_gram1498_left.bind (run row27686Orientation.signs 47 0x98b6967596718621762196b861a5a621862161a5a65363529840637282738073769287a19571973184a092a082a0a94081939783a2735273217380739143904387a14031327043a732a784938193a983a0739143a072a371537143717031) = box27686_18_gram1499_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b6967596718621762196b861a5a621862161a5a65363529840637282738073769287a19571973184a092a082a0a94081939783a2735273217380739143904387a14031327043a732a784938193a983a0739143a072a371537143717031 box27686_18_gram1499_run0_eq (box27686_18_gram1499_run32_eq)

def box27686_18_gram1499 : Tree 12 := .close 47 0x98b6967596718621762196b861a5a621862161a5a65363529840637282738073769287a19571973184a092a082a0a94081939783a2735273217380739143904387a14031327043a732a784938193a983a0739143a072a371537143717031
private theorem box27686_18_gram1499_checked : box27686_18_gram1499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1498_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1499_run (by decide +kernel)

private def box27686_18_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1498_right.bind (run row27686Orientation.signs 32 0x862186b996b8967561758621762161a5a6537692635296b86372984076929571862184a082a0978382738073615287a1974192a0a940213084938193a2735273914390434031327043a732a7a983a073a072a37153717031))).map Grid.toRows)
private def box27686_18_gram1500_run0 : Option (Grid 12) := box27686_18_gram1500_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1500_run0_eq : (box27686_18_gram1498_right.bind (run row27686Orientation.signs 32 0x862186b996b8967561758621762161a5a6537692635296b86372984076929571862184a082a0978382738073615287a1974192a0a940213084938193a2735273914390434031327043a732a7a983a073a072a37153717031)) = box27686_18_gram1500_run0 := by decide +kernel

private def box27686_18_gram1500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1500_run0.bind (run row27686Orientation.signs 12 0x862186b996b8967561758621762161a5a6537692635296b8))).map Grid.toRows)
private def box27686_18_gram1500_run32 : Option (Grid 12) := box27686_18_gram1500_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1500_run32_eq : (box27686_18_gram1500_run0.bind (run row27686Orientation.signs 12 0x862186b996b8967561758621762161a5a6537692635296b8)) = box27686_18_gram1500_run32 := by decide +kernel

private theorem box27686_18_gram1500_run : box27686_18_gram1498_right.bind (run row27686Orientation.signs 44 0x862186b996b8967561758621762161a5a6537692635296b86372984076929571862184a082a0978382738073615287a1974192a0a940213084938193a2735273914390434031327043a732a7a983a073a072a37153717031) = box27686_18_gram1500_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862186b996b8967561758621762161a5a6537692635296b86372984076929571862184a082a0978382738073615287a1974192a0a940213084938193a2735273914390434031327043a732a7a983a073a072a37153717031 box27686_18_gram1500_run0_eq (box27686_18_gram1500_run32_eq)

def box27686_18_gram1500 : Tree 12 := .close 44 0x862186b996b8967561758621762161a5a6537692635296b86372984076929571862184a082a0978382738073615287a1974192a0a940213084938193a2735273914390434031327043a732a7a983a073a072a37153717031
private theorem box27686_18_gram1500_checked : box27686_18_gram1500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1498_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1500_run (by decide +kernel)

def box27686_18_gram1498 : Tree 12 := .split 10 0x984084a0403184a743a7a073807375a1a471a051 3 7 (94163367185730) box27686_18_gram1499 box27686_18_gram1500
private theorem box27686_18_gram1498_checked : box27686_18_gram1498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1497_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1498_run box27686_18_gram1498_left_eq box27686_18_gram1498_right_eq box27686_18_gram1499_checked box27686_18_gram1500_checked

private def box27686_18_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1497_right.bind (run row27686Orientation.signs 15 0x7653637276a254715371a2714031213043a732a7a273a07375a1a471a371))).map Grid.toRows)
private def box27686_18_gram1501_run0 : Option (Grid 12) := box27686_18_gram1501_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1501_run0_eq : (box27686_18_gram1497_right.bind (run row27686Orientation.signs 15 0x7653637276a254715371a2714031213043a732a7a273a07375a1a471a371)) = box27686_18_gram1501_run0 := by decide +kernel

private theorem box27686_18_gram1501_run : box27686_18_gram1497_right.bind (run row27686Orientation.signs 15 0x7653637276a254715371a2714031213043a732a7a273a07375a1a471a371) = box27686_18_gram1501_run0 :=
  box27686_18_gram1501_run0_eq

private def box27686_18_gram1501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1501_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram1501_left : Option (Grid 12) := box27686_18_gram1501_leftRows.map Grid.ofRows
private theorem box27686_18_gram1501_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1501_run0 0 0 3 7 (94163367185730) false = box27686_18_gram1501_left := by decide +kernel

private def box27686_18_gram1501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1501_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram1501_right : Option (Grid 12) := box27686_18_gram1501_rightRows.map Grid.ofRows
private theorem box27686_18_gram1501_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1501_run0 0 0 3 7 (94163367185730) true = box27686_18_gram1501_right := by decide +kernel

private def box27686_18_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1501_left.bind (run row27686Orientation.signs 32 0x96b898b6967586217621984061a59731a62184a0213021a784938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1502_run0 : Option (Grid 12) := box27686_18_gram1502_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1502_run0_eq : (box27686_18_gram1501_left.bind (run row27686Orientation.signs 32 0x96b898b6967586217621984061a59731a62184a0213021a784938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a3715371437170313270)) = box27686_18_gram1502_run0 := by decide +kernel

private def box27686_18_gram1502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1502_run0.bind (run row27686Orientation.signs 9 0x96b898b6967586217621984061a59731a621))).map Grid.toRows)
private def box27686_18_gram1502_run32 : Option (Grid 12) := box27686_18_gram1502_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1502_run32_eq : (box27686_18_gram1502_run0.bind (run row27686Orientation.signs 9 0x96b898b6967586217621984061a59731a621)) = box27686_18_gram1502_run32 := by decide +kernel

private theorem box27686_18_gram1502_run : box27686_18_gram1501_left.bind (run row27686Orientation.signs 41 0x96b898b6967586217621984061a59731a62184a0213021a784938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a3715371437170313270) = box27686_18_gram1502_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b6967586217621984061a59731a62184a0213021a784938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a3715371437170313270 box27686_18_gram1502_run0_eq (box27686_18_gram1502_run32_eq)

def box27686_18_gram1502 : Tree 12 := .close 41 0x96b898b6967586217621984061a59731a62184a0213021a784938193a273827380739543914361529571a05197315031403198a03270a940213043a732a787a3527380739143a072a3715371437170313270
private theorem box27686_18_gram1502_checked : box27686_18_gram1502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1501_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1502_run (by decide +kernel)

private def box27686_18_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1501_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a65395439143635252a1957198a03270a940213043a732a787a35273a07380739753765391436372a072a371537170313270))).map Grid.toRows)
private def box27686_18_gram1503_run0 : Option (Grid 12) := box27686_18_gram1503_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1503_run0_eq : (box27686_18_gram1501_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a65395439143635252a1957198a03270a940213043a732a787a35273a07380739753765391436372a072a371537170313270)) = box27686_18_gram1503_run0 := by decide +kernel

private def box27686_18_gram1503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1503_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759843957197418621762184a082a02130))).map Grid.toRows)
private def box27686_18_gram1503_run32 : Option (Grid 12) := box27686_18_gram1503_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1503_run32_eq : (box27686_18_gram1503_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759843957197418621762184a082a02130)) = box27686_18_gram1503_run32 := by decide +kernel

private theorem box27686_18_gram1503_run : box27686_18_gram1501_right.bind (run row27686Orientation.signs 44 0x86b996b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a65395439143635252a1957198a03270a940213043a732a787a35273a07380739753765391436372a072a371537170313270) = box27686_18_gram1503_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a65395439143635252a1957198a03270a940213043a732a787a35273a07380739753765391436372a072a371537170313270 box27686_18_gram1503_run0_eq (box27686_18_gram1503_run32_eq)

def box27686_18_gram1503 : Tree 12 := .close 44 0x86b996b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a65395439143635252a1957198a03270a940213043a732a787a35273a07380739753765391436372a072a371537170313270
private theorem box27686_18_gram1503_checked : box27686_18_gram1503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1501_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1503_run (by decide +kernel)

def box27686_18_gram1501 : Tree 12 := .split 15 0x7653637276a254715371a2714031213043a732a7a273a07375a1a471a371 3 7 (94163367185730) box27686_18_gram1502 box27686_18_gram1503
private theorem box27686_18_gram1501_checked : box27686_18_gram1501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1497_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1501_run box27686_18_gram1501_left_eq box27686_18_gram1501_right_eq box27686_18_gram1502_checked box27686_18_gram1503_checked

def box27686_18_gram1497 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (126806222895172) box27686_18_gram1498 box27686_18_gram1501
private theorem box27686_18_gram1497_checked : box27686_18_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1491_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1497_run box27686_18_gram1497_left_eq box27686_18_gram1497_right_eq box27686_18_gram1498_checked box27686_18_gram1501_checked

def box27686_18_gram1491 : Tree 12 := .split 4 0x9230954154314371 1 7 (-57813678873001) box27686_18_gram1492 box27686_18_gram1497
private theorem box27686_18_gram1491_checked : box27686_18_gram1491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1490_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1491_run box27686_18_gram1491_left_eq box27686_18_gram1491_right_eq box27686_18_gram1492_checked box27686_18_gram1497_checked

private def box27686_18_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1490_right.bind (run row27686Orientation.signs 4 0x9541a2739173a371))).map Grid.toRows)
private def box27686_18_gram1504_run0 : Option (Grid 12) := box27686_18_gram1504_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1504_run0_eq : (box27686_18_gram1490_right.bind (run row27686Orientation.signs 4 0x9541a2739173a371)) = box27686_18_gram1504_run0 := by decide +kernel

private theorem box27686_18_gram1504_run : box27686_18_gram1490_right.bind (run row27686Orientation.signs 4 0x9541a2739173a371) = box27686_18_gram1504_run0 :=
  box27686_18_gram1504_run0_eq

private def box27686_18_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1504_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1504_left : Option (Grid 12) := box27686_18_gram1504_leftRows.map Grid.ofRows
private theorem box27686_18_gram1504_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1504_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram1504_left := by decide +kernel

private def box27686_18_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1504_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1504_right : Option (Grid 12) := box27686_18_gram1504_rightRows.map Grid.ofRows
private theorem box27686_18_gram1504_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1504_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram1504_right := by decide +kernel

private def box27686_18_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1504_left.bind (run row27686Orientation.signs 19 0x632040316021213087a3327043a7a3755371705184a7807375a1a471a3713271873175317031))).map Grid.toRows)
private def box27686_18_gram1505_run0 : Option (Grid 12) := box27686_18_gram1505_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1505_run0_eq : (box27686_18_gram1504_left.bind (run row27686Orientation.signs 19 0x632040316021213087a3327043a7a3755371705184a7807375a1a471a3713271873175317031)) = box27686_18_gram1505_run0 := by decide +kernel

private theorem box27686_18_gram1505_run : box27686_18_gram1504_left.bind (run row27686Orientation.signs 19 0x632040316021213087a3327043a7a3755371705184a7807375a1a471a3713271873175317031) = box27686_18_gram1505_run0 :=
  box27686_18_gram1505_run0_eq

private def box27686_18_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1505_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1505_left : Option (Grid 12) := box27686_18_gram1505_leftRows.map Grid.ofRows
private theorem box27686_18_gram1505_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1505_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1505_left := by decide +kernel

private def box27686_18_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1505_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1505_right : Option (Grid 12) := box27686_18_gram1505_rightRows.map Grid.ofRows
private theorem box27686_18_gram1505_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1505_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1505_right := by decide +kernel

private def box27686_18_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1505_left.bind (run row27686Orientation.signs 32 0x98b6967597839753954387a195718621762187a082a09840213061a584938193978376539143804343514031a62184a0327080436152547153714351705198a084a0a9405273a073807375a154a1a471a271a051))).map Grid.toRows)
private def box27686_18_gram1506_run0 : Option (Grid 12) := box27686_18_gram1506_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1506_run0_eq : (box27686_18_gram1505_left.bind (run row27686Orientation.signs 32 0x98b6967597839753954387a195718621762187a082a09840213061a584938193978376539143804343514031a62184a0327080436152547153714351705198a084a0a9405273a073807375a154a1a471a271a051)) = box27686_18_gram1506_run0 := by decide +kernel

private def box27686_18_gram1506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1506_run0.bind (run row27686Orientation.signs 10 0x98b6967597839753954387a195718621762187a0))).map Grid.toRows)
private def box27686_18_gram1506_run32 : Option (Grid 12) := box27686_18_gram1506_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1506_run32_eq : (box27686_18_gram1506_run0.bind (run row27686Orientation.signs 10 0x98b6967597839753954387a195718621762187a0)) = box27686_18_gram1506_run32 := by decide +kernel

private theorem box27686_18_gram1506_run : box27686_18_gram1505_left.bind (run row27686Orientation.signs 42 0x98b6967597839753954387a195718621762187a082a09840213061a584938193978376539143804343514031a62184a0327080436152547153714351705198a084a0a9405273a073807375a154a1a471a271a051) = box27686_18_gram1506_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b6967597839753954387a195718621762187a082a09840213061a584938193978376539143804343514031a62184a0327080436152547153714351705198a084a0a9405273a073807375a154a1a471a271a051 box27686_18_gram1506_run0_eq (box27686_18_gram1506_run32_eq)

def box27686_18_gram1506 : Tree 12 := .close 42 0x98b6967597839753954387a195718621762187a082a09840213061a584938193978376539143804343514031a62184a0327080436152547153714351705198a084a0a9405273a073807375a154a1a471a271a051
private theorem box27686_18_gram1506_checked : box27686_18_gram1506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1505_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1506_run (by decide +kernel)

private def box27686_18_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1505_right.bind (run row27686Orientation.signs 32 0x98b696758675975487a397539843954385439571a35143519741854154318621762184a082a0213061a58493a6537653804363525471537184a032a0984043a7a37584935273a07375a1a271a451a351a051543184a09840))).map Grid.toRows)
private def box27686_18_gram1507_run0 : Option (Grid 12) := box27686_18_gram1507_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1507_run0_eq : (box27686_18_gram1505_right.bind (run row27686Orientation.signs 32 0x98b696758675975487a397539843954385439571a35143519741854154318621762184a082a0213061a58493a6537653804363525471537184a032a0984043a7a37584935273a07375a1a271a451a351a051543184a09840)) = box27686_18_gram1507_run0 := by decide +kernel

private def box27686_18_gram1507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1507_run0.bind (run row27686Orientation.signs 12 0x98b696758675975487a397539843954385439571a3514351))).map Grid.toRows)
private def box27686_18_gram1507_run32 : Option (Grid 12) := box27686_18_gram1507_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1507_run32_eq : (box27686_18_gram1507_run0.bind (run row27686Orientation.signs 12 0x98b696758675975487a397539843954385439571a3514351)) = box27686_18_gram1507_run32 := by decide +kernel

private theorem box27686_18_gram1507_run : box27686_18_gram1505_right.bind (run row27686Orientation.signs 44 0x98b696758675975487a397539843954385439571a35143519741854154318621762184a082a0213061a58493a6537653804363525471537184a032a0984043a7a37584935273a07375a1a271a451a351a051543184a09840) = box27686_18_gram1507_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696758675975487a397539843954385439571a35143519741854154318621762184a082a0213061a58493a6537653804363525471537184a032a0984043a7a37584935273a07375a1a271a451a351a051543184a09840 box27686_18_gram1507_run0_eq (box27686_18_gram1507_run32_eq)

def box27686_18_gram1507 : Tree 12 := .close 44 0x98b696758675975487a397539843954385439571a35143519741854154318621762184a082a0213061a58493a6537653804363525471537184a032a0984043a7a37584935273a07375a1a271a451a351a051543184a09840
private theorem box27686_18_gram1507_checked : box27686_18_gram1507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1505_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1507_run (by decide +kernel)

def box27686_18_gram1505 : Tree 12 := .split 19 0x632040316021213087a3327043a7a3755371705184a7807375a1a471a3713271873175317031 1 10 (126806222895172) box27686_18_gram1506 box27686_18_gram1507
private theorem box27686_18_gram1505_checked : box27686_18_gram1505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1504_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1505_run box27686_18_gram1505_left_eq box27686_18_gram1505_right_eq box27686_18_gram1506_checked box27686_18_gram1507_checked

private def box27686_18_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1504_right.bind (run row27686Orientation.signs 7 0x327084a732a7a471a37187317031))).map Grid.toRows)
private def box27686_18_gram1508_run0 : Option (Grid 12) := box27686_18_gram1508_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1508_run0_eq : (box27686_18_gram1504_right.bind (run row27686Orientation.signs 7 0x327084a732a7a471a37187317031)) = box27686_18_gram1508_run0 := by decide +kernel

private theorem box27686_18_gram1508_run : box27686_18_gram1504_right.bind (run row27686Orientation.signs 7 0x327084a732a7a471a37187317031) = box27686_18_gram1508_run0 :=
  box27686_18_gram1508_run0_eq

private def box27686_18_gram1508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1508_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1508_left : Option (Grid 12) := box27686_18_gram1508_leftRows.map Grid.ofRows
private theorem box27686_18_gram1508_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1508_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1508_left := by decide +kernel

private def box27686_18_gram1508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1508_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1508_right : Option (Grid 12) := box27686_18_gram1508_rightRows.map Grid.ofRows
private theorem box27686_18_gram1508_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1508_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1508_right := by decide +kernel

private def box27686_18_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1508_left.bind (run row27686Orientation.signs 13 0x84a03270807387a15471705143a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_18_gram1509_run0 : Option (Grid 12) := box27686_18_gram1509_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1509_run0_eq : (box27686_18_gram1508_left.bind (run row27686Orientation.signs 13 0x84a03270807387a15471705143a787a3a07375a1a471a371a051)) = box27686_18_gram1509_run0 := by decide +kernel

private theorem box27686_18_gram1509_run : box27686_18_gram1508_left.bind (run row27686Orientation.signs 13 0x84a03270807387a15471705143a787a3a07375a1a471a371a051) = box27686_18_gram1509_run0 :=
  box27686_18_gram1509_run0_eq

private def box27686_18_gram1509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1509_run0 0 0 3 7 (106072225824534) false).map Grid.toRows)
private def box27686_18_gram1509_left : Option (Grid 12) := box27686_18_gram1509_leftRows.map Grid.ofRows
private theorem box27686_18_gram1509_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1509_run0 0 0 3 7 (106072225824534) false = box27686_18_gram1509_left := by decide +kernel

private def box27686_18_gram1509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1509_run0 0 0 3 7 (106072225824534) true).map Grid.toRows)
private def box27686_18_gram1509_right : Option (Grid 12) := box27686_18_gram1509_rightRows.map Grid.ofRows
private theorem box27686_18_gram1509_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1509_run0 0 0 3 7 (106072225824534) true = box27686_18_gram1509_right := by decide +kernel

private def box27686_18_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1509_left.bind (run row27686Orientation.signs 32 0x409898b6967586759571762184a096b861a5978385738073984376a287a197318731a621862184a082a021308193827380739143615287a152a1a27140313270213043a732a781935273a0739143a37153714371703132709840))).map Grid.toRows)
private def box27686_18_gram1510_run0 : Option (Grid 12) := box27686_18_gram1510_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1510_run0_eq : (box27686_18_gram1509_left.bind (run row27686Orientation.signs 32 0x409898b6967586759571762184a096b861a5978385738073984376a287a197318731a621862184a082a021308193827380739143615287a152a1a27140313270213043a732a781935273a0739143a37153714371703132709840)) = box27686_18_gram1510_run0 := by decide +kernel

private def box27686_18_gram1510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1510_run0.bind (run row27686Orientation.signs 13 0x409898b6967586759571762184a096b861a59783857380739843))).map Grid.toRows)
private def box27686_18_gram1510_run32 : Option (Grid 12) := box27686_18_gram1510_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1510_run32_eq : (box27686_18_gram1510_run0.bind (run row27686Orientation.signs 13 0x409898b6967586759571762184a096b861a59783857380739843)) = box27686_18_gram1510_run32 := by decide +kernel

private theorem box27686_18_gram1510_run : box27686_18_gram1509_left.bind (run row27686Orientation.signs 45 0x409898b6967586759571762184a096b861a5978385738073984376a287a197318731a621862184a082a021308193827380739143615287a152a1a27140313270213043a732a781935273a0739143a37153714371703132709840) = box27686_18_gram1510_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b6967586759571762184a096b861a5978385738073984376a287a197318731a621862184a082a021308193827380739143615287a152a1a27140313270213043a732a781935273a0739143a37153714371703132709840 box27686_18_gram1510_run0_eq (box27686_18_gram1510_run32_eq)

def box27686_18_gram1510 : Tree 12 := .close 45 0x409898b6967586759571762184a096b861a5978385738073984376a287a197318731a621862184a082a021308193827380739143615287a152a1a27140313270213043a732a781935273a0739143a37153714371703132709840
private theorem box27686_18_gram1510_checked : box27686_18_gram1510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1509_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1510_run (by decide +kernel)

private def box27686_18_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1509_right.bind (run row27686Orientation.signs 32 0x826182a086b996b896a561a58073984387a1a2719541a621862184a082a0a980213081939843914390438043615252a1a2715431403184a03270a9409840213043a732a75273a0738073a371537132717031))).map Grid.toRows)
private def box27686_18_gram1511_run0 : Option (Grid 12) := box27686_18_gram1511_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1511_run0_eq : (box27686_18_gram1509_right.bind (run row27686Orientation.signs 32 0x826182a086b996b896a561a58073984387a1a2719541a621862184a082a0a980213081939843914390438043615252a1a2715431403184a03270a9409840213043a732a75273a0738073a371537132717031)) = box27686_18_gram1511_run0 := by decide +kernel

private def box27686_18_gram1511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1511_run0.bind (run row27686Orientation.signs 9 0x826182a086b996b896a561a58073984387a1))).map Grid.toRows)
private def box27686_18_gram1511_run32 : Option (Grid 12) := box27686_18_gram1511_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1511_run32_eq : (box27686_18_gram1511_run0.bind (run row27686Orientation.signs 9 0x826182a086b996b896a561a58073984387a1)) = box27686_18_gram1511_run32 := by decide +kernel

private theorem box27686_18_gram1511_run : box27686_18_gram1509_right.bind (run row27686Orientation.signs 41 0x826182a086b996b896a561a58073984387a1a2719541a621862184a082a0a980213081939843914390438043615252a1a2715431403184a03270a9409840213043a732a75273a0738073a371537132717031) = box27686_18_gram1511_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826182a086b996b896a561a58073984387a1a2719541a621862184a082a0a980213081939843914390438043615252a1a2715431403184a03270a9409840213043a732a75273a0738073a371537132717031 box27686_18_gram1511_run0_eq (box27686_18_gram1511_run32_eq)

def box27686_18_gram1511 : Tree 12 := .close 41 0x826182a086b996b896a561a58073984387a1a2719541a621862184a082a0a980213081939843914390438043615252a1a2715431403184a03270a9409840213043a732a75273a0738073a371537132717031
private theorem box27686_18_gram1511_checked : box27686_18_gram1511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1509_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1511_run (by decide +kernel)

def box27686_18_gram1509 : Tree 12 := .split 13 0x84a03270807387a15471705143a787a3a07375a1a471a371a051 3 7 (106072225824534) box27686_18_gram1510 box27686_18_gram1511
private theorem box27686_18_gram1509_checked : box27686_18_gram1509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1508_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1509_run box27686_18_gram1509_left_eq box27686_18_gram1509_right_eq box27686_18_gram1510_checked box27686_18_gram1511_checked

private def box27686_18_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1508_right.bind (run row27686Orientation.signs 32 0x108381a280a2a271826182a086b9967561758073975370a2762198409540213061a59571a0515031a62184a0327080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_18_gram1512_run0 : Option (Grid 12) := box27686_18_gram1512_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1512_run0_eq : (box27686_18_gram1508_right.bind (run row27686Orientation.signs 32 0x108381a280a2a271826182a086b9967561758073975370a2762198409540213061a59571a0515031a62184a0327080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051)) = box27686_18_gram1512_run0 := by decide +kernel

private def box27686_18_gram1512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1512_run0.bind (run row27686Orientation.signs 12 0x108381a280a2a271826182a086b9967561758073975370a2))).map Grid.toRows)
private def box27686_18_gram1512_run32 : Option (Grid 12) := box27686_18_gram1512_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1512_run32_eq : (box27686_18_gram1512_run0.bind (run row27686Orientation.signs 12 0x108381a280a2a271826182a086b9967561758073975370a2)) = box27686_18_gram1512_run32 := by decide +kernel

private theorem box27686_18_gram1512_run : box27686_18_gram1508_right.bind (run row27686Orientation.signs 44 0x108381a280a2a271826182a086b9967561758073975370a2762198409540213061a59571a0515031a62184a0327080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051) = box27686_18_gram1512_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x108381a280a2a271826182a086b9967561758073975370a2762198409540213061a59571a0515031a62184a0327080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051 box27686_18_gram1512_run0_eq (box27686_18_gram1512_run32_eq)

def box27686_18_gram1512 : Tree 12 := .close 44 0x108381a280a2a271826182a086b9967561758073975370a2762198409540213061a59571a0515031a62184a0327080739753914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051
private theorem box27686_18_gram1512_checked : box27686_18_gram1512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1508_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1512_run (by decide +kernel)

def box27686_18_gram1508 : Tree 12 := .split 7 0x327084a732a7a471a37187317031 1 10 (126806222895172) box27686_18_gram1509 box27686_18_gram1512
private theorem box27686_18_gram1508_checked : box27686_18_gram1508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1504_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1508_run box27686_18_gram1508_left_eq box27686_18_gram1508_right_eq box27686_18_gram1509_checked box27686_18_gram1512_checked

def box27686_18_gram1504 : Tree 12 := .split 4 0x9541a2739173a371 1 7 (-57813678873001) box27686_18_gram1505 box27686_18_gram1508
private theorem box27686_18_gram1504_checked : box27686_18_gram1504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1490_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1504_run box27686_18_gram1504_left_eq box27686_18_gram1504_right_eq box27686_18_gram1505_checked box27686_18_gram1508_checked

def box27686_18_gram1490 : Tree 12 := .split 3 0xa051507375a1 3 7 (100117796505132) box27686_18_gram1491 box27686_18_gram1504
theorem box27686_18_gram1490_checked : box27686_18_gram1490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1489_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1490_run box27686_18_gram1490_left_eq box27686_18_gram1490_right_eq box27686_18_gram1491_checked box27686_18_gram1504_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
