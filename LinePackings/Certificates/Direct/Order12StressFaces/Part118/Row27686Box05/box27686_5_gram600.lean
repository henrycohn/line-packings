module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram599_left.bind (run row27686Orientation.signs 7 0x9230a94195414375a47154717031))).map Grid.toRows)
private def box27686_5_gram600_run0 : Option (Grid 12) := box27686_5_gram600_run0Rows.map Grid.ofRows
private theorem box27686_5_gram600_run0_eq : (box27686_5_gram599_left.bind (run row27686Orientation.signs 7 0x9230a94195414375a47154717031)) = box27686_5_gram600_run0 := by decide +kernel

private theorem box27686_5_gram600_run : box27686_5_gram599_left.bind (run row27686Orientation.signs 7 0x9230a94195414375a47154717031) = box27686_5_gram600_run0 :=
  box27686_5_gram600_run0_eq

private def box27686_5_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram600_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram600_left : Option (Grid 12) := box27686_5_gram600_leftRows.map Grid.ofRows
private theorem box27686_5_gram600_left_eq : splitChild? row27686Orientation.signs box27686_5_gram600_run0 0 0 1 10 (134169114948800) false = box27686_5_gram600_left := by decide +kernel

private def box27686_5_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram600_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram600_right : Option (Grid 12) := box27686_5_gram600_rightRows.map Grid.ofRows
private theorem box27686_5_gram600_right_eq : splitChild? row27686Orientation.signs box27686_5_gram600_run0 0 0 1 10 (134169114948800) true = box27686_5_gram600_right := by decide +kernel

private def box27686_5_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram600_left.bind (run row27686Orientation.signs 5 0x5471a051507375a1a471))).map Grid.toRows)
private def box27686_5_gram601_run0 : Option (Grid 12) := box27686_5_gram601_run0Rows.map Grid.ofRows
private theorem box27686_5_gram601_run0_eq : (box27686_5_gram600_left.bind (run row27686Orientation.signs 5 0x5471a051507375a1a471)) = box27686_5_gram601_run0 := by decide +kernel

private theorem box27686_5_gram601_run : box27686_5_gram600_left.bind (run row27686Orientation.signs 5 0x5471a051507375a1a471) = box27686_5_gram601_run0 :=
  box27686_5_gram601_run0_eq

private def box27686_5_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram601_run0 0 0 3 7 (23545753902577) false).map Grid.toRows)
private def box27686_5_gram601_left : Option (Grid 12) := box27686_5_gram601_leftRows.map Grid.ofRows
private theorem box27686_5_gram601_left_eq : splitChild? row27686Orientation.signs box27686_5_gram601_run0 0 0 3 7 (23545753902577) false = box27686_5_gram601_left := by decide +kernel

private def box27686_5_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram601_run0 0 0 3 7 (23545753902577) true).map Grid.toRows)
private def box27686_5_gram601_right : Option (Grid 12) := box27686_5_gram601_rightRows.map Grid.ofRows
private theorem box27686_5_gram601_right_eq : splitChild? row27686Orientation.signs box27686_5_gram601_run0 0 0 3 7 (23545753902577) true = box27686_5_gram601_right := by decide +kernel

private theorem box27686_5_gram602_run : box27686_5_gram601_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram601_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram601_left

private def box27686_5_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram601_left 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram602_left : Option (Grid 12) := box27686_5_gram602_leftRows.map Grid.ofRows
private theorem box27686_5_gram602_left_eq : splitChild? row27686Orientation.signs box27686_5_gram601_left 0 0 1 7 (-98805576993545) false = box27686_5_gram602_left := by decide +kernel

private def box27686_5_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram601_left 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram602_right : Option (Grid 12) := box27686_5_gram602_rightRows.map Grid.ofRows
private theorem box27686_5_gram602_right_eq : splitChild? row27686Orientation.signs box27686_5_gram601_left 0 0 1 7 (-98805576993545) true = box27686_5_gram602_right := by decide +kernel

private def box27686_5_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram602_left.bind (run row27686Orientation.signs 15 0xa094a0848493a98380738091981087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram603_run0 : Option (Grid 12) := box27686_5_gram603_run0Rows.map Grid.ofRows
private theorem box27686_5_gram603_run0_eq : (box27686_5_gram602_left.bind (run row27686Orientation.signs 15 0xa094a0848493a98380738091981087a380a3a0739143a471a37143717031)) = box27686_5_gram603_run0 := by decide +kernel

private theorem box27686_5_gram603_run : box27686_5_gram602_left.bind (run row27686Orientation.signs 15 0xa094a0848493a98380738091981087a380a3a0739143a471a37143717031) = box27686_5_gram603_run0 :=
  box27686_5_gram603_run0_eq

def box27686_5_gram603 : Tree 12 := .close 15 0xa094a0848493a98380738091981087a380a3a0739143a471a37143717031
private theorem box27686_5_gram603_checked : box27686_5_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram602_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram603_run (by decide +kernel)

private def box27686_5_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram602_right.bind (run row27686Orientation.signs 21 0x80a4a0948493a9838073809198718471a3419731403184a0843087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram604_run0 : Option (Grid 12) := box27686_5_gram604_run0Rows.map Grid.ofRows
private theorem box27686_5_gram604_run0_eq : (box27686_5_gram602_right.bind (run row27686Orientation.signs 21 0x80a4a0948493a9838073809198718471a3419731403184a0843087a380a3a0739143a471a37143717031)) = box27686_5_gram604_run0 := by decide +kernel

private theorem box27686_5_gram604_run : box27686_5_gram602_right.bind (run row27686Orientation.signs 21 0x80a4a0948493a9838073809198718471a3419731403184a0843087a380a3a0739143a471a37143717031) = box27686_5_gram604_run0 :=
  box27686_5_gram604_run0_eq

def box27686_5_gram604 : Tree 12 := .close 21 0x80a4a0948493a9838073809198718471a3419731403184a0843087a380a3a0739143a471a37143717031
private theorem box27686_5_gram604_checked : box27686_5_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram602_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram604_run (by decide +kernel)

def box27686_5_gram602 : Tree 12 := .split 0 0x0 1 7 (-98805576993545) box27686_5_gram603 box27686_5_gram604
private theorem box27686_5_gram602_checked : box27686_5_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram601_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram602_run box27686_5_gram602_left_eq box27686_5_gram602_right_eq box27686_5_gram603_checked box27686_5_gram604_checked

private def box27686_5_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram601_right.bind (run row27686Orientation.signs 32 0xa981a971973181907194917497839173807387a1819397839873917387a1917487a397839873a341a49097a387a38793a983a073a341a490a98398a098408493a9839871974084a5857380739741a940914087a3a073a34140319143a37143717031))).map Grid.toRows)
private def box27686_5_gram605_run0 : Option (Grid 12) := box27686_5_gram605_run0Rows.map Grid.ofRows
private theorem box27686_5_gram605_run0_eq : (box27686_5_gram601_right.bind (run row27686Orientation.signs 32 0xa981a971973181907194917497839173807387a1819397839873917387a1917487a397839873a341a49097a387a38793a983a073a341a490a98398a098408493a9839871974084a5857380739741a940914087a3a073a34140319143a37143717031)) = box27686_5_gram605_run0 := by decide +kernel

private def box27686_5_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram605_run0.bind (run row27686Orientation.signs 17 0xa981a971973181907194917497839173807387a1819397839873917387a1917487a3))).map Grid.toRows)
private def box27686_5_gram605_run32 : Option (Grid 12) := box27686_5_gram605_run32Rows.map Grid.ofRows
private theorem box27686_5_gram605_run32_eq : (box27686_5_gram605_run0.bind (run row27686Orientation.signs 17 0xa981a971973181907194917497839173807387a1819397839873917387a1917487a3)) = box27686_5_gram605_run32 := by decide +kernel

private theorem box27686_5_gram605_run : box27686_5_gram601_right.bind (run row27686Orientation.signs 49 0xa981a971973181907194917497839173807387a1819397839873917387a1917487a397839873a341a49097a387a38793a983a073a341a490a98398a098408493a9839871974084a5857380739741a940914087a3a073a34140319143a37143717031) = box27686_5_gram605_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa981a971973181907194917497839173807387a1819397839873917387a1917487a397839873a341a49097a387a38793a983a073a341a490a98398a098408493a9839871974084a5857380739741a940914087a3a073a34140319143a37143717031 box27686_5_gram605_run0_eq (box27686_5_gram605_run32_eq)

def box27686_5_gram605 : Tree 12 := .close 49 0xa981a971973181907194917497839173807387a1819397839873917387a1917487a397839873a341a49097a387a38793a983a073a341a490a98398a098408493a9839871974084a5857380739741a940914087a3a073a34140319143a37143717031
private theorem box27686_5_gram605_checked : box27686_5_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram601_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram605_run (by decide +kernel)

def box27686_5_gram601 : Tree 12 := .split 5 0x5471a051507375a1a471 3 7 (23545753902577) box27686_5_gram602 box27686_5_gram605
private theorem box27686_5_gram601_checked : box27686_5_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram600_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram601_run box27686_5_gram601_left_eq box27686_5_gram601_right_eq box27686_5_gram602_checked box27686_5_gram605_checked

private def box27686_5_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram600_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_5_gram606_run0 : Option (Grid 12) := box27686_5_gram606_run0Rows.map Grid.ofRows
private theorem box27686_5_gram606_run0_eq : (box27686_5_gram600_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_5_gram606_run0 := by decide +kernel

private theorem box27686_5_gram606_run : box27686_5_gram600_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_5_gram606_run0 :=
  box27686_5_gram606_run0_eq

private def box27686_5_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram606_run0 0 0 3 7 (23545753902577) false).map Grid.toRows)
private def box27686_5_gram606_left : Option (Grid 12) := box27686_5_gram606_leftRows.map Grid.ofRows
private theorem box27686_5_gram606_left_eq : splitChild? row27686Orientation.signs box27686_5_gram606_run0 0 0 3 7 (23545753902577) false = box27686_5_gram606_left := by decide +kernel

private def box27686_5_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram606_run0 0 0 3 7 (23545753902577) true).map Grid.toRows)
private def box27686_5_gram606_right : Option (Grid 12) := box27686_5_gram606_rightRows.map Grid.ofRows
private theorem box27686_5_gram606_right_eq : splitChild? row27686Orientation.signs box27686_5_gram606_run0 0 0 3 7 (23545753902577) true = box27686_5_gram606_right := by decide +kernel

private def box27686_5_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram606_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_5_gram607_run0 : Option (Grid 12) := box27686_5_gram607_run0Rows.map Grid.ofRows
private theorem box27686_5_gram607_run0_eq : (box27686_5_gram606_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_5_gram607_run0 := by decide +kernel

private theorem box27686_5_gram607_run : box27686_5_gram606_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_5_gram607_run0 :=
  box27686_5_gram607_run0_eq

private def box27686_5_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram607_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram607_left : Option (Grid 12) := box27686_5_gram607_leftRows.map Grid.ofRows
private theorem box27686_5_gram607_left_eq : splitChild? row27686Orientation.signs box27686_5_gram607_run0 0 0 1 10 (145956960933885) false = box27686_5_gram607_left := by decide +kernel

private def box27686_5_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram607_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram607_right : Option (Grid 12) := box27686_5_gram607_rightRows.map Grid.ofRows
private theorem box27686_5_gram607_right_eq : splitChild? row27686Orientation.signs box27686_5_gram607_run0 0 0 1 10 (145956960933885) true = box27686_5_gram607_right := by decide +kernel

private theorem box27686_5_gram608_run : box27686_5_gram607_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram607_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram607_left

private def box27686_5_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram607_left 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram608_left : Option (Grid 12) := box27686_5_gram608_leftRows.map Grid.ofRows
private theorem box27686_5_gram608_left_eq : splitChild? row27686Orientation.signs box27686_5_gram607_left 0 0 1 7 (-98805576993545) false = box27686_5_gram608_left := by decide +kernel

private def box27686_5_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram607_left 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram608_right : Option (Grid 12) := box27686_5_gram608_rightRows.map Grid.ofRows
private theorem box27686_5_gram608_right_eq : splitChild? row27686Orientation.signs box27686_5_gram607_left 0 0 1 7 (-98805576993545) true = box27686_5_gram608_right := by decide +kernel

private def box27686_5_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram608_left.bind (run row27686Orientation.signs 12 0xa094a0848493a983981080a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram609_run0 : Option (Grid 12) := box27686_5_gram609_run0Rows.map Grid.ofRows
private theorem box27686_5_gram609_run0_eq : (box27686_5_gram608_left.bind (run row27686Orientation.signs 12 0xa094a0848493a983981080a3a0739143a471a37143717031)) = box27686_5_gram609_run0 := by decide +kernel

private theorem box27686_5_gram609_run : box27686_5_gram608_left.bind (run row27686Orientation.signs 12 0xa094a0848493a983981080a3a0739143a471a37143717031) = box27686_5_gram609_run0 :=
  box27686_5_gram609_run0_eq

def box27686_5_gram609 : Tree 12 := .close 12 0xa094a0848493a983981080a3a0739143a471a37143717031
private theorem box27686_5_gram609_checked : box27686_5_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram608_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram609_run (by decide +kernel)

private def box27686_5_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram608_right.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a9838073a3414031981087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram610_run0 : Option (Grid 12) := box27686_5_gram610_run0Rows.map Grid.ofRows
private theorem box27686_5_gram610_run0_eq : (box27686_5_gram608_right.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a9838073a3414031981087a380a3a0739143a471a37143717031)) = box27686_5_gram610_run0 := by decide +kernel

private theorem box27686_5_gram610_run : box27686_5_gram608_right.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a9838073a3414031981087a380a3a0739143a471a37143717031) = box27686_5_gram610_run0 :=
  box27686_5_gram610_run0_eq

def box27686_5_gram610 : Tree 12 := .close 17 0x40a880a4a0948493a9838073a3414031981087a380a3a0739143a471a37143717031
private theorem box27686_5_gram610_checked : box27686_5_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram608_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram610_run (by decide +kernel)

def box27686_5_gram608 : Tree 12 := .split 0 0x0 1 7 (-98805576993545) box27686_5_gram609 box27686_5_gram610
private theorem box27686_5_gram608_checked : box27686_5_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram608_run box27686_5_gram608_left_eq box27686_5_gram608_right_eq box27686_5_gram609_checked box27686_5_gram610_checked

private def box27686_5_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram607_right.bind (run row27686Orientation.signs 19 0x98408493a94098408493a05184a798a3807350735371a341a94087a3a07387a175a1a471a341))).map Grid.toRows)
private def box27686_5_gram611_run0 : Option (Grid 12) := box27686_5_gram611_run0Rows.map Grid.ofRows
private theorem box27686_5_gram611_run0_eq : (box27686_5_gram607_right.bind (run row27686Orientation.signs 19 0x98408493a94098408493a05184a798a3807350735371a341a94087a3a07387a175a1a471a341)) = box27686_5_gram611_run0 := by decide +kernel

private theorem box27686_5_gram611_run : box27686_5_gram607_right.bind (run row27686Orientation.signs 19 0x98408493a94098408493a05184a798a3807350735371a341a94087a3a07387a175a1a471a341) = box27686_5_gram611_run0 :=
  box27686_5_gram611_run0_eq

private def box27686_5_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram611_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram611_left : Option (Grid 12) := box27686_5_gram611_leftRows.map Grid.ofRows
private theorem box27686_5_gram611_left_eq : splitChild? row27686Orientation.signs box27686_5_gram611_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram611_left := by decide +kernel

private def box27686_5_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram611_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram611_right : Option (Grid 12) := box27686_5_gram611_rightRows.map Grid.ofRows
private theorem box27686_5_gram611_right_eq : splitChild? row27686Orientation.signs box27686_5_gram611_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram611_right := by decide +kernel

private def box27686_5_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram611_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b265a194917497a3b2a3b193a983b573a2739173b792ba32a341a62192a0a490b3a9b398917497a390a3a9839873a27352732173a051a3415031403198a03270a9409840974061a5a675b79497a387a390a3a983a073807375a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram612_run0 : Option (Grid 12) := box27686_5_gram612_run0Rows.map Grid.ofRows
private theorem box27686_5_gram612_run0_eq : (box27686_5_gram611_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b265a194917497a3b2a3b193a983b573a2739173b792ba32a341a62192a0a490b3a9b398917497a390a3a9839873a27352732173a051a3415031403198a03270a9409840974061a5a675b79497a387a390a3a983a073807375a1a471a371537143717031)) = box27686_5_gram612_run0 := by decide +kernel

private def box27686_5_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram612_run0.bind (run row27686Orientation.signs 21 0x21b6b1a561a5b265a194917497a3b2a3b193a983b573a2739173b792ba32a341a62192a0a490b3a9b398))).map Grid.toRows)
private def box27686_5_gram612_run32 : Option (Grid 12) := box27686_5_gram612_run32Rows.map Grid.ofRows
private theorem box27686_5_gram612_run32_eq : (box27686_5_gram612_run0.bind (run row27686Orientation.signs 21 0x21b6b1a561a5b265a194917497a3b2a3b193a983b573a2739173b792ba32a341a62192a0a490b3a9b398)) = box27686_5_gram612_run32 := by decide +kernel

private theorem box27686_5_gram612_run : box27686_5_gram611_left.bind (run row27686Orientation.signs 53 0x21b6b1a561a5b265a194917497a3b2a3b193a983b573a2739173b792ba32a341a62192a0a490b3a9b398917497a390a3a9839873a27352732173a051a3415031403198a03270a9409840974061a5a675b79497a387a390a3a983a073807375a1a471a371537143717031) = box27686_5_gram612_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x21b6b1a561a5b265a194917497a3b2a3b193a983b573a2739173b792ba32a341a62192a0a490b3a9b398917497a390a3a9839873a27352732173a051a3415031403198a03270a9409840974061a5a675b79497a387a390a3a983a073807375a1a471a371537143717031 box27686_5_gram612_run0_eq (box27686_5_gram612_run32_eq)

def box27686_5_gram612 : Tree 12 := .close 53 0x21b6b1a561a5b265a194917497a3b2a3b193a983b573a2739173b792ba32a341a62192a0a490b3a9b398917497a390a3a9839873a27352732173a051a3415031403198a03270a9409840974061a5a675b79497a387a390a3a983a073807375a1a471a371537143717031
private theorem box27686_5_gram612_checked : box27686_5_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram611_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram612_run (by decide +kernel)

private def box27686_5_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram611_right.bind (run row27686Orientation.signs 32 0x70627691609160819761762186b996b896a561a59873957376929671a6218621a94061a582739173807376929672a05187415031a62192a0a9409840974097a387a392a390a38493a983a27321737653637284715371a341a04140313270984084a761a5a67587a3849387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram613_run0 : Option (Grid 12) := box27686_5_gram613_run0Rows.map Grid.ofRows
private theorem box27686_5_gram613_run0_eq : (box27686_5_gram611_right.bind (run row27686Orientation.signs 32 0x70627691609160819761762186b996b896a561a59873957376929671a6218621a94061a582739173807376929672a05187415031a62192a0a9409840974097a387a392a390a38493a983a27321737653637284715371a341a04140313270984084a761a5a67587a3849387a175a1a471a37143717031)) = box27686_5_gram613_run0 := by decide +kernel

private def box27686_5_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram613_run0.bind (run row27686Orientation.signs 27 0x70627691609160819761762186b996b896a561a59873957376929671a6218621a94061a582739173807376929672a05187415031a621))).map Grid.toRows)
private def box27686_5_gram613_run32 : Option (Grid 12) := box27686_5_gram613_run32Rows.map Grid.ofRows
private theorem box27686_5_gram613_run32_eq : (box27686_5_gram613_run0.bind (run row27686Orientation.signs 27 0x70627691609160819761762186b996b896a561a59873957376929671a6218621a94061a582739173807376929672a05187415031a621)) = box27686_5_gram613_run32 := by decide +kernel

private theorem box27686_5_gram613_run : box27686_5_gram611_right.bind (run row27686Orientation.signs 59 0x70627691609160819761762186b996b896a561a59873957376929671a6218621a94061a582739173807376929672a05187415031a62192a0a9409840974097a387a392a390a38493a983a27321737653637284715371a341a04140313270984084a761a5a67587a3849387a175a1a471a37143717031) = box27686_5_gram613_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x70627691609160819761762186b996b896a561a59873957376929671a6218621a94061a582739173807376929672a05187415031a62192a0a9409840974097a387a392a390a38493a983a27321737653637284715371a341a04140313270984084a761a5a67587a3849387a175a1a471a37143717031 box27686_5_gram613_run0_eq (box27686_5_gram613_run32_eq)

def box27686_5_gram613 : Tree 12 := .close 59 0x70627691609160819761762186b996b896a561a59873957376929671a6218621a94061a582739173807376929672a05187415031a62192a0a9409840974097a387a392a390a38493a983a27321737653637284715371a341a04140313270984084a761a5a67587a3849387a175a1a471a37143717031
private theorem box27686_5_gram613_checked : box27686_5_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram611_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram613_run (by decide +kernel)

def box27686_5_gram611 : Tree 12 := .split 19 0x98408493a94098408493a05184a798a3807350735371a341a94087a3a07387a175a1a471a341 1 7 (-98805576993545) box27686_5_gram612 box27686_5_gram613
private theorem box27686_5_gram611_checked : box27686_5_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram607_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram611_run box27686_5_gram611_left_eq box27686_5_gram611_right_eq box27686_5_gram612_checked box27686_5_gram613_checked

def box27686_5_gram607 : Tree 12 := .split 3 0x403143717031 1 10 (145956960933885) box27686_5_gram608 box27686_5_gram611
private theorem box27686_5_gram607_checked : box27686_5_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram606_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram607_run box27686_5_gram607_left_eq box27686_5_gram607_right_eq box27686_5_gram608_checked box27686_5_gram611_checked

private def box27686_5_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram606_right.bind (run row27686Orientation.signs 17 0x8493985395739173974085739741914087a3a3414031327050739143637143717031))).map Grid.toRows)
private def box27686_5_gram614_run0 : Option (Grid 12) := box27686_5_gram614_run0Rows.map Grid.ofRows
private theorem box27686_5_gram614_run0_eq : (box27686_5_gram606_right.bind (run row27686Orientation.signs 17 0x8493985395739173974085739741914087a3a3414031327050739143637143717031)) = box27686_5_gram614_run0 := by decide +kernel

private theorem box27686_5_gram614_run : box27686_5_gram606_right.bind (run row27686Orientation.signs 17 0x8493985395739173974085739741914087a3a3414031327050739143637143717031) = box27686_5_gram614_run0 :=
  box27686_5_gram614_run0_eq

private def box27686_5_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram614_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram614_left : Option (Grid 12) := box27686_5_gram614_leftRows.map Grid.ofRows
private theorem box27686_5_gram614_left_eq : splitChild? row27686Orientation.signs box27686_5_gram614_run0 0 0 1 10 (145956960933885) false = box27686_5_gram614_left := by decide +kernel

private def box27686_5_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram614_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram614_right : Option (Grid 12) := box27686_5_gram614_rightRows.map Grid.ofRows
private theorem box27686_5_gram614_right_eq : splitChild? row27686Orientation.signs box27686_5_gram614_run0 0 0 1 10 (145956960933885) true = box27686_5_gram614_right := by decide +kernel

private def box27686_5_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram614_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b7929741a34192a032a0a490a940b3a9b39843a7b794917490a3a98397839873a2739173a073a34132a0a49097a387a390a3a9839873a273a341a490a98398a0a940984084a787a380a3a983a073a34175a1a471a051))).map Grid.toRows)
private def box27686_5_gram615_run0 : Option (Grid 12) := box27686_5_gram615_run0Rows.map Grid.ofRows
private theorem box27686_5_gram615_run0_eq : (box27686_5_gram614_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b7929741a34192a032a0a490a940b3a9b39843a7b794917490a3a98397839873a2739173a073a34132a0a49097a387a390a3a9839873a273a341a490a98398a0a940984084a787a380a3a983a073a34175a1a471a051)) = box27686_5_gram615_run0 := by decide +kernel

private def box27686_5_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram615_run0.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b7929741a34192a032a0a490a940b3a9b39843a7b794))).map Grid.toRows)
private def box27686_5_gram615_run32 : Option (Grid 12) := box27686_5_gram615_run32Rows.map Grid.ofRows
private theorem box27686_5_gram615_run32_eq : (box27686_5_gram615_run0.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b7929741a34192a032a0a490a940b3a9b39843a7b794)) = box27686_5_gram615_run32 := by decide +kernel

private theorem box27686_5_gram615_run : box27686_5_gram614_left.bind (run row27686Orientation.signs 48 0x52b6b2a3b573a2735273b7929741a34192a032a0a490a940b3a9b39843a7b794917490a3a98397839873a2739173a073a34132a0a49097a387a390a3a9839873a273a341a490a98398a0a940984084a787a380a3a983a073a34175a1a471a051) = box27686_5_gram615_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b2a3b573a2735273b7929741a34192a032a0a490a940b3a9b39843a7b794917490a3a98397839873a2739173a073a34132a0a49097a387a390a3a9839873a273a341a490a98398a0a940984084a787a380a3a983a073a34175a1a471a051 box27686_5_gram615_run0_eq (box27686_5_gram615_run32_eq)

def box27686_5_gram615 : Tree 12 := .close 48 0x52b6b2a3b573a2735273b7929741a34192a032a0a490a940b3a9b39843a7b794917490a3a98397839873a2739173a073a34132a0a49097a387a390a3a9839873a273a341a490a98398a0a940984084a787a380a3a983a073a34175a1a471a051
private theorem box27686_5_gram615_checked : box27686_5_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram614_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram615_run (by decide +kernel)

private def box27686_5_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram614_right.bind (run row27686Orientation.signs 32 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a2738273217376a28261a651a62132a061a59873a2732173a6516351a621862132a0984084a761a587938493a983a273827321738073a62132a0984084a761a587938493a273a62132a0a940984084a787938493a2732173807332a0984084a787a384939573a273a0735371a34132a0984084a761a587a3a273a073807375a1a471a051a341))).map Grid.toRows)
private def box27686_5_gram616_run0 : Option (Grid 12) := box27686_5_gram616_run0Rows.map Grid.ofRows
private theorem box27686_5_gram616_run0_eq : (box27686_5_gram614_right.bind (run row27686Orientation.signs 32 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a2738273217376a28261a651a62132a061a59873a2732173a6516351a621862132a0984084a761a587938493a983a273827321738073a62132a0984084a761a587938493a273a62132a0a940984084a787938493a2732173807332a0984084a787a384939573a273a0735371a34132a0984084a761a587a3a273a073807375a1a471a051a341)) = box27686_5_gram616_run0 := by decide +kernel

private def box27686_5_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram616_run0.bind (run row27686Orientation.signs 32 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a2738273217376a28261a651a62132a061a59873a2732173a6516351a621862132a0984084a761a587938493a983a273827321738073a62132a0984084a761a587938493a273))).map Grid.toRows)
private def box27686_5_gram616_run32 : Option (Grid 12) := box27686_5_gram616_run32Rows.map Grid.ofRows
private theorem box27686_5_gram616_run32_eq : (box27686_5_gram616_run0.bind (run row27686Orientation.signs 32 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a2738273217376a28261a651a62132a061a59873a2732173a6516351a621862132a0984084a761a587938493a983a273827321738073a62132a0984084a761a587938493a273)) = box27686_5_gram616_run32 := by decide +kernel

private def box27686_5_gram616_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram616_run32.bind (run row27686Orientation.signs 32 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a27382732173))).map Grid.toRows)
private def box27686_5_gram616_run64 : Option (Grid 12) := box27686_5_gram616_run64Rows.map Grid.ofRows
private theorem box27686_5_gram616_run64_eq : (box27686_5_gram616_run32.bind (run row27686Orientation.signs 32 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a27382732173)) = box27686_5_gram616_run64 := by decide +kernel

private def box27686_5_gram616_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram616_run64.bind (run row27686Orientation.signs 2 0x632163a9))).map Grid.toRows)
private def box27686_5_gram616_run96 : Option (Grid 12) := box27686_5_gram616_run96Rows.map Grid.ofRows
private theorem box27686_5_gram616_run96_eq : (box27686_5_gram616_run64.bind (run row27686Orientation.signs 2 0x632163a9)) = box27686_5_gram616_run96 := by decide +kernel

private theorem box27686_5_gram616_run : box27686_5_gram614_right.bind (run row27686Orientation.signs 98 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a2738273217376a28261a651a62132a061a59873a2732173a6516351a621862132a0984084a761a587938493a983a273827321738073a62132a0984084a761a587938493a273a62132a0a940984084a787938493a2732173807332a0984084a787a384939573a273a0735371a34132a0984084a761a587a3a273a073807375a1a471a051a341) = box27686_5_gram616_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a2738273217376a28261a651a62132a061a59873a2732173a6516351a621862132a0984084a761a587938493a983a273827321738073a62132a0984084a761a587938493a273a62132a0a940984084a787938493a2732173807332a0984084a787a384939573a273a0735371a34132a0984084a761a587a3a273a073807375a1a471a051a341 box27686_5_gram616_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a2738273217376a28261a651a62132a061a59873a2732173a6516351a621862132a0984084a761a587938493a983a273827321738073a62132a0984084a761a587938493a273 box27686_5_gram616_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a27382732173 box27686_5_gram616_run64_eq (box27686_5_gram616_run96_eq)))

def box27686_5_gram616 : Tree 12 := .close 98 0x632163a996b863b8b39898b696a561a5a6939671a6518621632186b996b861a5a69386b996b89671a6518621632186b996b861a576a29671a621862161a5a2738273217376a28261a651a62132a061a59873a2732173a6516351a621862132a0984084a761a587938493a983a273827321738073a62132a0984084a761a587938493a273a62132a0a940984084a787938493a2732173807332a0984084a787a384939573a273a0735371a34132a0984084a761a587a3a273a073807375a1a471a051a341
private theorem box27686_5_gram616_checked : box27686_5_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram614_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram616_run (by decide +kernel)

def box27686_5_gram614 : Tree 12 := .split 17 0x8493985395739173974085739741914087a3a3414031327050739143637143717031 1 10 (145956960933885) box27686_5_gram615 box27686_5_gram616
private theorem box27686_5_gram614_checked : box27686_5_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram606_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram614_run box27686_5_gram614_left_eq box27686_5_gram614_right_eq box27686_5_gram615_checked box27686_5_gram616_checked

def box27686_5_gram606 : Tree 12 := .split 2 0x75a1a471 3 7 (23545753902577) box27686_5_gram607 box27686_5_gram614
private theorem box27686_5_gram606_checked : box27686_5_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram600_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram606_run box27686_5_gram606_left_eq box27686_5_gram606_right_eq box27686_5_gram607_checked box27686_5_gram614_checked

def box27686_5_gram600 : Tree 12 := .split 7 0x9230a94195414375a47154717031 1 10 (134169114948800) box27686_5_gram601 box27686_5_gram606
theorem box27686_5_gram600_checked : box27686_5_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram599_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram600_run box27686_5_gram600_left_eq box27686_5_gram600_right_eq box27686_5_gram601_checked box27686_5_gram606_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
