module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram276_right.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_13_gram292_run0 : Option (Grid 12) := box21995_13_gram292_run0Rows.map Grid.ofRows
private theorem box21995_13_gram292_run0_eq : (box21995_13_gram276_right.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_13_gram292_run0 := by decide +kernel

private theorem box21995_13_gram292_run : box21995_13_gram276_right.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_13_gram292_run0 :=
  box21995_13_gram292_run0_eq

private def box21995_13_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram292_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box21995_13_gram292_left : Option (Grid 12) := box21995_13_gram292_leftRows.map Grid.ofRows
private theorem box21995_13_gram292_left_eq : splitChild? row21995Orientation.signs box21995_13_gram292_run0 0 0 0 5 (192848810022344) false = box21995_13_gram292_left := by decide +kernel

private def box21995_13_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram292_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box21995_13_gram292_right : Option (Grid 12) := box21995_13_gram292_rightRows.map Grid.ofRows
private theorem box21995_13_gram292_right_eq : splitChild? row21995Orientation.signs box21995_13_gram292_run0 0 0 0 5 (192848810022344) true = box21995_13_gram292_right := by decide +kernel

private def box21995_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram292_left.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310))).map Grid.toRows)
private def box21995_13_gram293_run0 : Option (Grid 12) := box21995_13_gram293_run0Rows.map Grid.ofRows
private theorem box21995_13_gram293_run0_eq : (box21995_13_gram292_left.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310)) = box21995_13_gram293_run0 := by decide +kernel

private theorem box21995_13_gram293_run : box21995_13_gram292_left.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310) = box21995_13_gram293_run0 :=
  box21995_13_gram293_run0_eq

private def box21995_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram293_run0 0 0 1 11 (112474937046254) false).map Grid.toRows)
private def box21995_13_gram293_left : Option (Grid 12) := box21995_13_gram293_leftRows.map Grid.ofRows
private theorem box21995_13_gram293_left_eq : splitChild? row21995Orientation.signs box21995_13_gram293_run0 0 0 1 11 (112474937046254) false = box21995_13_gram293_left := by decide +kernel

private def box21995_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram293_run0 0 0 1 11 (112474937046254) true).map Grid.toRows)
private def box21995_13_gram293_right : Option (Grid 12) := box21995_13_gram293_rightRows.map Grid.ofRows
private theorem box21995_13_gram293_right_eq : splitChild? row21995Orientation.signs box21995_13_gram293_run0 0 0 1 11 (112474937046254) true = box21995_13_gram293_right := by decide +kernel

private def box21995_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram293_left.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b690b46060b2b690738582b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram294_run0 : Option (Grid 12) := box21995_13_gram294_run0Rows.map Grid.ofRows
private theorem box21995_13_gram294_run0_eq : (box21995_13_gram293_left.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b690b46060b2b690738582b360b2b690b310b251b051)) = box21995_13_gram294_run0 := by decide +kernel

private theorem box21995_13_gram294_run : box21995_13_gram293_left.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b690b46060b2b690738582b360b2b690b310b251b051) = box21995_13_gram294_run0 :=
  box21995_13_gram294_run0_eq

private def box21995_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram294_run0 0 0 0 5 (190163614053472) false).map Grid.toRows)
private def box21995_13_gram294_left : Option (Grid 12) := box21995_13_gram294_leftRows.map Grid.ofRows
private theorem box21995_13_gram294_left_eq : splitChild? row21995Orientation.signs box21995_13_gram294_run0 0 0 0 5 (190163614053472) false = box21995_13_gram294_left := by decide +kernel

private def box21995_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram294_run0 0 0 0 5 (190163614053472) true).map Grid.toRows)
private def box21995_13_gram294_right : Option (Grid 12) := box21995_13_gram294_rightRows.map Grid.ofRows
private theorem box21995_13_gram294_right_eq : splitChild? row21995Orientation.signs box21995_13_gram294_run0 0 0 0 5 (190163614053472) true = box21995_13_gram294_right := by decide +kernel

private def box21995_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram294_left.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa1648253815361b2b762b7327621a6b061b0b69081307120a087738585b380b390838053a8b2a0b260b27052b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram295_run0 : Option (Grid 12) := box21995_13_gram295_run0Rows.map Grid.ofRows
private theorem box21995_13_gram295_run0_eq : (box21995_13_gram294_left.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa1648253815361b2b762b7327621a6b061b0b69081307120a087738585b380b390838053a8b2a0b260b27052b351b251b051325021505310)) = box21995_13_gram295_run0 := by decide +kernel

private def box21995_13_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram295_run0.bind (run row21995Orientation.signs 1 0xb283))).map Grid.toRows)
private def box21995_13_gram295_run32 : Option (Grid 12) := box21995_13_gram295_run32Rows.map Grid.ofRows
private theorem box21995_13_gram295_run32_eq : (box21995_13_gram295_run0.bind (run row21995Orientation.signs 1 0xb283)) = box21995_13_gram295_run32 := by decide +kernel

private theorem box21995_13_gram295_run : box21995_13_gram294_left.bind (run row21995Orientation.signs 33 0xb283b253b382827171baa1648253815361b2b762b7327621a6b061b0b69081307120a087738585b380b390838053a8b2a0b260b27052b351b251b051325021505310) = box21995_13_gram295_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb283b253b382827171baa1648253815361b2b762b7327621a6b061b0b69081307120a087738585b380b390838053a8b2a0b260b27052b351b251b051325021505310 box21995_13_gram295_run0_eq (box21995_13_gram295_run32_eq)

def box21995_13_gram295 : Tree 12 := .close 33 0xb283b253b382827171baa1648253815361b2b762b7327621a6b061b0b69081307120a087738585b380b390838053a8b2a0b260b27052b351b251b051325021505310
private theorem box21995_13_gram295_checked : box21995_13_gram295.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram294_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram295_run (by decide +kernel)

private def box21995_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram294_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b741743143b0a1b0b4a0b46074ba71baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b4a0b690b4607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram296_run0 : Option (Grid 12) := box21995_13_gram296_run0Rows.map Grid.ofRows
private theorem box21995_13_gram296_run0_eq : (box21995_13_gram294_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b741743143b0a1b0b4a0b46074ba71baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b4a0b690b4607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_13_gram296_run0 := by decide +kernel

private def box21995_13_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram296_run0.bind (run row21995Orientation.signs 19 0xa7b1b7a1b741743143b0a1b0b4a0b46074ba71baa087a164a06480b3a8b261b260b2b7627052))).map Grid.toRows)
private def box21995_13_gram296_run32 : Option (Grid 12) := box21995_13_gram296_run32Rows.map Grid.ofRows
private theorem box21995_13_gram296_run32_eq : (box21995_13_gram296_run0.bind (run row21995Orientation.signs 19 0xa7b1b7a1b741743143b0a1b0b4a0b46074ba71baa087a164a06480b3a8b261b260b2b7627052)) = box21995_13_gram296_run32 := by decide +kernel

private theorem box21995_13_gram296_run : box21995_13_gram294_right.bind (run row21995Orientation.signs 51 0xa7b1b7a1b741743143b0a1b0b4a0b46074ba71baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b4a0b690b4607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_13_gram296_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xa7b1b7a1b741743143b0a1b0b4a0b46074ba71baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b4a0b690b4607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_13_gram296_run0_eq (box21995_13_gram296_run32_eq)

def box21995_13_gram296 : Tree 12 := .close 51 0xa7b1b7a1b741743143b0a1b0b4a0b46074ba71baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b4a0b690b4607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_13_gram296_checked : box21995_13_gram296.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram294_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram296_run (by decide +kernel)

def box21995_13_gram294 : Tree 12 := .split 16 0x40b1b46040b1b46040b1b690b46060b2b690738582b360b2b690b310b251b051 0 5 (190163614053472) box21995_13_gram295 box21995_13_gram296
private theorem box21995_13_gram294_checked : box21995_13_gram294.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram293_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram294_run box21995_13_gram294_left_eq box21995_13_gram294_right_eq box21995_13_gram295_checked box21995_13_gram296_checked

private def box21995_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram293_right.bind (run row21995Orientation.signs 21 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b2b690738585b360b2b690b720b310b251b051))).map Grid.toRows)
private def box21995_13_gram297_run0 : Option (Grid 12) := box21995_13_gram297_run0Rows.map Grid.ofRows
private theorem box21995_13_gram297_run0_eq : (box21995_13_gram293_right.bind (run row21995Orientation.signs 21 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b2b690738585b360b2b690b720b310b251b051)) = box21995_13_gram297_run0 := by decide +kernel

private theorem box21995_13_gram297_run : box21995_13_gram293_right.bind (run row21995Orientation.signs 21 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b2b690738585b360b2b690b720b310b251b051) = box21995_13_gram297_run0 :=
  box21995_13_gram297_run0_eq

private def box21995_13_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram297_run0 0 0 0 5 (190163614053472) false).map Grid.toRows)
private def box21995_13_gram297_left : Option (Grid 12) := box21995_13_gram297_leftRows.map Grid.ofRows
private theorem box21995_13_gram297_left_eq : splitChild? row21995Orientation.signs box21995_13_gram297_run0 0 0 0 5 (190163614053472) false = box21995_13_gram297_left := by decide +kernel

private def box21995_13_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram297_run0 0 0 0 5 (190163614053472) true).map Grid.toRows)
private def box21995_13_gram297_right : Option (Grid 12) := box21995_13_gram297_rightRows.map Grid.ofRows
private theorem box21995_13_gram297_right_eq : splitChild? row21995Orientation.signs box21995_13_gram297_run0 0 0 0 5 (190163614053472) true = box21995_13_gram297_right := by decide +kernel

private def box21995_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram297_left.bind (run row21995Orientation.signs 32 0xb7a1b741b4a0b46074ba71baa197a087a1947194a16480b3a8b261b260b2b76276527052b732753240b174919741a6b091b0b690b46094607120b310321074ba97b8a087738598b385b382b380b390838053a8b265b260b2b7327532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram298_run0 : Option (Grid 12) := box21995_13_gram298_run0Rows.map Grid.ofRows
private theorem box21995_13_gram298_run0_eq : (box21995_13_gram297_left.bind (run row21995Orientation.signs 32 0xb7a1b741b4a0b46074ba71baa197a087a1947194a16480b3a8b261b260b2b76276527052b732753240b174919741a6b091b0b690b46094607120b310321074ba97b8a087738598b385b382b380b390838053a8b265b260b2b7327532713240b1b351b251b051b460325021505310)) = box21995_13_gram298_run0 := by decide +kernel

private def box21995_13_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram298_run0.bind (run row21995Orientation.signs 23 0xb7a1b741b4a0b46074ba71baa197a087a1947194a16480b3a8b261b260b2b76276527052b732753240b174919741))).map Grid.toRows)
private def box21995_13_gram298_run32 : Option (Grid 12) := box21995_13_gram298_run32Rows.map Grid.ofRows
private theorem box21995_13_gram298_run32_eq : (box21995_13_gram298_run0.bind (run row21995Orientation.signs 23 0xb7a1b741b4a0b46074ba71baa197a087a1947194a16480b3a8b261b260b2b76276527052b732753240b174919741)) = box21995_13_gram298_run32 := by decide +kernel

private theorem box21995_13_gram298_run : box21995_13_gram297_left.bind (run row21995Orientation.signs 55 0xb7a1b741b4a0b46074ba71baa197a087a1947194a16480b3a8b261b260b2b76276527052b732753240b174919741a6b091b0b690b46094607120b310321074ba97b8a087738598b385b382b380b390838053a8b265b260b2b7327532713240b1b351b251b051b460325021505310) = box21995_13_gram298_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xb7a1b741b4a0b46074ba71baa197a087a1947194a16480b3a8b261b260b2b76276527052b732753240b174919741a6b091b0b690b46094607120b310321074ba97b8a087738598b385b382b380b390838053a8b265b260b2b7327532713240b1b351b251b051b460325021505310 box21995_13_gram298_run0_eq (box21995_13_gram298_run32_eq)

def box21995_13_gram298 : Tree 12 := .close 55 0xb7a1b741b4a0b46074ba71baa197a087a1947194a16480b3a8b261b260b2b76276527052b732753240b174919741a6b091b0b690b46094607120b310321074ba97b8a087738598b385b382b380b390838053a8b265b260b2b7327532713240b1b351b251b051b460325021505310
private theorem box21995_13_gram298_checked : box21995_13_gram298.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram297_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram298_run (by decide +kernel)

private def box21995_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram297_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a194a164b73240b191b061b0b690a690b4609460b7207120b310a087738585b380b390838053a8b2a0b260b27052753240b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram299_run0 : Option (Grid 12) := box21995_13_gram299_run0Rows.map Grid.ofRows
private theorem box21995_13_gram299_run0_eq : (box21995_13_gram297_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a194a164b73240b191b061b0b690a690b4609460b7207120b310a087738585b380b390838053a8b2a0b260b27052753240b1b351b251b051325021505310)) = box21995_13_gram299_run0 := by decide +kernel

private def box21995_13_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram299_run0.bind (run row21995Orientation.signs 5 0xa9719741946074ba71ba))).map Grid.toRows)
private def box21995_13_gram299_run32 : Option (Grid 12) := box21995_13_gram299_run32Rows.map Grid.ofRows
private theorem box21995_13_gram299_run32_eq : (box21995_13_gram299_run0.bind (run row21995Orientation.signs 5 0xa9719741946074ba71ba)) = box21995_13_gram299_run32 := by decide +kernel

private theorem box21995_13_gram299_run : box21995_13_gram297_right.bind (run row21995Orientation.signs 37 0xa9719741946074ba71ba97b8a194a164b73240b191b061b0b690a690b4609460b7207120b310a087738585b380b390838053a8b2a0b260b27052753240b1b351b251b051325021505310) = box21995_13_gram299_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa9719741946074ba71ba97b8a194a164b73240b191b061b0b690a690b4609460b7207120b310a087738585b380b390838053a8b2a0b260b27052753240b1b351b251b051325021505310 box21995_13_gram299_run0_eq (box21995_13_gram299_run32_eq)

def box21995_13_gram299 : Tree 12 := .close 37 0xa9719741946074ba71ba97b8a194a164b73240b191b061b0b690a690b4609460b7207120b310a087738585b380b390838053a8b2a0b260b27052753240b1b351b251b051325021505310
private theorem box21995_13_gram299_checked : box21995_13_gram299.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram297_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram299_run (by decide +kernel)

def box21995_13_gram297 : Tree 12 := .split 21 0x40b1b46040b1b46040b1b46040b1b69060b2b690b46060b2b690738585b360b2b690b720b310b251b051 0 5 (190163614053472) box21995_13_gram298 box21995_13_gram299
private theorem box21995_13_gram297_checked : box21995_13_gram297.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram293_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram297_run box21995_13_gram297_left_eq box21995_13_gram297_right_eq box21995_13_gram298_checked box21995_13_gram299_checked

def box21995_13_gram293 : Tree 12 := .split 8 0x75327032321073859083805321505310 1 11 (112474937046254) box21995_13_gram294 box21995_13_gram297
private theorem box21995_13_gram293_checked : box21995_13_gram293.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram292_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram293_run box21995_13_gram293_left_eq box21995_13_gram293_right_eq box21995_13_gram294_checked box21995_13_gram297_checked

private def box21995_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram292_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310))).map Grid.toRows)
private def box21995_13_gram300_run0 : Option (Grid 12) := box21995_13_gram300_run0Rows.map Grid.ofRows
private theorem box21995_13_gram300_run0_eq : (box21995_13_gram292_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310)) = box21995_13_gram300_run0 := by decide +kernel

private theorem box21995_13_gram300_run : box21995_13_gram292_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310) = box21995_13_gram300_run0 :=
  box21995_13_gram300_run0_eq

private def box21995_13_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram300_run0 0 0 1 11 (112474937046254) false).map Grid.toRows)
private def box21995_13_gram300_left : Option (Grid 12) := box21995_13_gram300_leftRows.map Grid.ofRows
private theorem box21995_13_gram300_left_eq : splitChild? row21995Orientation.signs box21995_13_gram300_run0 0 0 1 11 (112474937046254) false = box21995_13_gram300_left := by decide +kernel

private def box21995_13_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram300_run0 0 0 1 11 (112474937046254) true).map Grid.toRows)
private def box21995_13_gram300_right : Option (Grid 12) := box21995_13_gram300_rightRows.map Grid.ofRows
private theorem box21995_13_gram300_right_eq : splitChild? row21995Orientation.signs box21995_13_gram300_run0 0 0 1 11 (112474937046254) true = box21995_13_gram300_right := by decide +kernel

private def box21995_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram300_left.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b46040b1b690b46060b2b69060b2b6907385b251b051))).map Grid.toRows)
private def box21995_13_gram301_run0 : Option (Grid 12) := box21995_13_gram301_run0Rows.map Grid.ofRows
private theorem box21995_13_gram301_run0_eq : (box21995_13_gram300_left.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b46040b1b690b46060b2b69060b2b6907385b251b051)) = box21995_13_gram301_run0 := by decide +kernel

private theorem box21995_13_gram301_run : box21995_13_gram300_left.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b46040b1b690b46060b2b69060b2b6907385b251b051) = box21995_13_gram301_run0 :=
  box21995_13_gram301_run0_eq

private def box21995_13_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram301_run0 0 0 0 5 (195534005991215) false).map Grid.toRows)
private def box21995_13_gram301_left : Option (Grid 12) := box21995_13_gram301_leftRows.map Grid.ofRows
private theorem box21995_13_gram301_left_eq : splitChild? row21995Orientation.signs box21995_13_gram301_run0 0 0 0 5 (195534005991215) false = box21995_13_gram301_left := by decide +kernel

private def box21995_13_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram301_run0 0 0 0 5 (195534005991215) true).map Grid.toRows)
private def box21995_13_gram301_right : Option (Grid 12) := box21995_13_gram301_rightRows.map Grid.ofRows
private theorem box21995_13_gram301_right_eq : splitChild? row21995Orientation.signs box21995_13_gram301_run0 0 0 0 5 (195534005991215) true = box21995_13_gram301_right := by decide +kernel

private def box21995_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram301_left.bind (run row21995Orientation.signs 32 0x97a1974194b0b4a0946074ba71ba97b8a187a087a194a16480b3a8b261b260b27052b732753240b191b0b4a0b690a690b4909460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram302_run0 : Option (Grid 12) := box21995_13_gram302_run0Rows.map Grid.ofRows
private theorem box21995_13_gram302_run0_eq : (box21995_13_gram301_left.bind (run row21995Orientation.signs 32 0x97a1974194b0b4a0946074ba71ba97b8a187a087a194a16480b3a8b261b260b27052b732753240b191b0b4a0b690a690b4909460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_13_gram302_run0 := by decide +kernel

private def box21995_13_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram302_run0.bind (run row21995Orientation.signs 19 0x97a1974194b0b4a0946074ba71ba97b8a187a087a194a16480b3a8b261b260b27052b7327532))).map Grid.toRows)
private def box21995_13_gram302_run32 : Option (Grid 12) := box21995_13_gram302_run32Rows.map Grid.ofRows
private theorem box21995_13_gram302_run32_eq : (box21995_13_gram302_run0.bind (run row21995Orientation.signs 19 0x97a1974194b0b4a0946074ba71ba97b8a187a087a194a16480b3a8b261b260b27052b7327532)) = box21995_13_gram302_run32 := by decide +kernel

private theorem box21995_13_gram302_run : box21995_13_gram301_left.bind (run row21995Orientation.signs 51 0x97a1974194b0b4a0946074ba71ba97b8a187a087a194a16480b3a8b261b260b27052b732753240b191b0b4a0b690a690b4909460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_13_gram302_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0x97a1974194b0b4a0946074ba71ba97b8a187a087a194a16480b3a8b261b260b27052b732753240b191b0b4a0b690a690b4909460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_13_gram302_run0_eq (box21995_13_gram302_run32_eq)

def box21995_13_gram302 : Tree 12 := .close 51 0x97a1974194b0b4a0946074ba71ba97b8a187a087a194a16480b3a8b261b260b27052b732753240b191b0b4a0b690a690b4909460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_13_gram302_checked : box21995_13_gram302.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram301_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram302_run (by decide +kernel)

private def box21995_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram301_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a1b5a194a164a5b3b73240b191b061b0b690a690b490b4609460b7207120b3103210a3b8a087738585b390838053a8b2a0b260b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_13_gram303_run0 : Option (Grid 12) := box21995_13_gram303_run0Rows.map Grid.ofRows
private theorem box21995_13_gram303_run0_eq : (box21995_13_gram301_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a1b5a194a164a5b3b73240b191b061b0b690a690b490b4609460b7207120b3103210a3b8a087738585b390838053a8b2a0b260b240b1b351b251b05121505310)) = box21995_13_gram303_run0 := by decide +kernel

private def box21995_13_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram303_run0.bind (run row21995Orientation.signs 6 0xa9719741946074ba71ba97b8))).map Grid.toRows)
private def box21995_13_gram303_run32 : Option (Grid 12) := box21995_13_gram303_run32Rows.map Grid.ofRows
private theorem box21995_13_gram303_run32_eq : (box21995_13_gram303_run0.bind (run row21995Orientation.signs 6 0xa9719741946074ba71ba97b8)) = box21995_13_gram303_run32 := by decide +kernel

private theorem box21995_13_gram303_run : box21995_13_gram301_right.bind (run row21995Orientation.signs 38 0xa9719741946074ba71ba97b8a1b5a194a164a5b3b73240b191b061b0b690a690b490b4609460b7207120b3103210a3b8a087738585b390838053a8b2a0b260b240b1b351b251b05121505310) = box21995_13_gram303_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa9719741946074ba71ba97b8a1b5a194a164a5b3b73240b191b061b0b690a690b490b4609460b7207120b3103210a3b8a087738585b390838053a8b2a0b260b240b1b351b251b05121505310 box21995_13_gram303_run0_eq (box21995_13_gram303_run32_eq)

def box21995_13_gram303 : Tree 12 := .close 38 0xa9719741946074ba71ba97b8a1b5a194a164a5b3b73240b191b061b0b690a690b490b4609460b7207120b3103210a3b8a087738585b390838053a8b2a0b260b240b1b351b251b05121505310
private theorem box21995_13_gram303_checked : box21995_13_gram303.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram301_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram303_run (by decide +kernel)

def box21995_13_gram301 : Tree 12 := .split 16 0x40b1b46040b1b46040b1b46040b1b690b46060b2b69060b2b6907385b251b051 0 5 (195534005991215) box21995_13_gram302 box21995_13_gram303
private theorem box21995_13_gram301_checked : box21995_13_gram301.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram300_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram301_run box21995_13_gram301_left_eq box21995_13_gram301_right_eq box21995_13_gram302_checked box21995_13_gram303_checked

private def box21995_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram300_right.bind (run row21995Orientation.signs 11 0x40b1b690b46060b240b1b690b46060b2b690b251b051))).map Grid.toRows)
private def box21995_13_gram304_run0 : Option (Grid 12) := box21995_13_gram304_run0Rows.map Grid.ofRows
private theorem box21995_13_gram304_run0_eq : (box21995_13_gram300_right.bind (run row21995Orientation.signs 11 0x40b1b690b46060b240b1b690b46060b2b690b251b051)) = box21995_13_gram304_run0 := by decide +kernel

private theorem box21995_13_gram304_run : box21995_13_gram300_right.bind (run row21995Orientation.signs 11 0x40b1b690b46060b240b1b690b46060b2b690b251b051) = box21995_13_gram304_run0 :=
  box21995_13_gram304_run0_eq

private def box21995_13_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram304_run0 0 0 0 5 (195534005991215) false).map Grid.toRows)
private def box21995_13_gram304_left : Option (Grid 12) := box21995_13_gram304_leftRows.map Grid.ofRows
private theorem box21995_13_gram304_left_eq : splitChild? row21995Orientation.signs box21995_13_gram304_run0 0 0 0 5 (195534005991215) false = box21995_13_gram304_left := by decide +kernel

private def box21995_13_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram304_run0 0 0 0 5 (195534005991215) true).map Grid.toRows)
private def box21995_13_gram304_right : Option (Grid 12) := box21995_13_gram304_rightRows.map Grid.ofRows
private theorem box21995_13_gram304_right_eq : splitChild? row21995Orientation.signs box21995_13_gram304_run0 0 0 0 5 (195534005991215) true = box21995_13_gram304_right := by decide +kernel

private def box21995_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram304_left.bind (run row21995Orientation.signs 32 0x30717031732171baa1877385a194a164b7627652b73275327132a6b091b061b0b69094607120b3103210a087738585b380b390838053a8b265b2a0b260b240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_13_gram305_run0 : Option (Grid 12) := box21995_13_gram305_run0Rows.map Grid.ofRows
private theorem box21995_13_gram305_run0_eq : (box21995_13_gram304_left.bind (run row21995Orientation.signs 32 0x30717031732171baa1877385a194a164b7627652b73275327132a6b091b061b0b69094607120b3103210a087738585b380b390838053a8b265b2a0b260b240b1b351b251b051b46021505310)) = box21995_13_gram305_run0 := by decide +kernel

private def box21995_13_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram305_run0.bind (run row21995Orientation.signs 6 0x30717031732171baa1877385))).map Grid.toRows)
private def box21995_13_gram305_run32 : Option (Grid 12) := box21995_13_gram305_run32Rows.map Grid.ofRows
private theorem box21995_13_gram305_run32_eq : (box21995_13_gram305_run0.bind (run row21995Orientation.signs 6 0x30717031732171baa1877385)) = box21995_13_gram305_run32 := by decide +kernel

private theorem box21995_13_gram305_run : box21995_13_gram304_left.bind (run row21995Orientation.signs 38 0x30717031732171baa1877385a194a164b7627652b73275327132a6b091b061b0b69094607120b3103210a087738585b380b390838053a8b265b2a0b260b240b1b351b251b051b46021505310) = box21995_13_gram305_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x30717031732171baa1877385a194a164b7627652b73275327132a6b091b061b0b69094607120b3103210a087738585b380b390838053a8b265b2a0b260b240b1b351b251b051b46021505310 box21995_13_gram305_run0_eq (box21995_13_gram305_run32_eq)

def box21995_13_gram305 : Tree 12 := .close 38 0x30717031732171baa1877385a194a164b7627652b73275327132a6b091b061b0b69094607120b3103210a087738585b380b390838053a8b265b2a0b260b240b1b351b251b051b46021505310
private theorem box21995_13_gram305_checked : box21995_13_gram305.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram304_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram305_run (by decide +kernel)

private def box21995_13_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram304_right.bind (run row21995Orientation.signs 32 0x30717031732171baa187a194a164b7627652b732713291b061b0b690a690946071203210a087738585b390838053a8b265b2a0b260b240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_13_gram306_run0 : Option (Grid 12) := box21995_13_gram306_run0Rows.map Grid.ofRows
private theorem box21995_13_gram306_run0_eq : (box21995_13_gram304_right.bind (run row21995Orientation.signs 32 0x30717031732171baa187a194a164b7627652b732713291b061b0b690a690946071203210a087738585b390838053a8b265b2a0b260b240b1b351b251b051b46021505310)) = box21995_13_gram306_run0 := by decide +kernel

private def box21995_13_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram306_run0.bind (run row21995Orientation.signs 2 0x30717031))).map Grid.toRows)
private def box21995_13_gram306_run32 : Option (Grid 12) := box21995_13_gram306_run32Rows.map Grid.ofRows
private theorem box21995_13_gram306_run32_eq : (box21995_13_gram306_run0.bind (run row21995Orientation.signs 2 0x30717031)) = box21995_13_gram306_run32 := by decide +kernel

private theorem box21995_13_gram306_run : box21995_13_gram304_right.bind (run row21995Orientation.signs 34 0x30717031732171baa187a194a164b7627652b732713291b061b0b690a690946071203210a087738585b390838053a8b265b2a0b260b240b1b351b251b051b46021505310) = box21995_13_gram306_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x30717031732171baa187a194a164b7627652b732713291b061b0b690a690946071203210a087738585b390838053a8b265b2a0b260b240b1b351b251b051b46021505310 box21995_13_gram306_run0_eq (box21995_13_gram306_run32_eq)

def box21995_13_gram306 : Tree 12 := .close 34 0x30717031732171baa187a194a164b7627652b732713291b061b0b690a690946071203210a087738585b390838053a8b265b2a0b260b240b1b351b251b051b46021505310
private theorem box21995_13_gram306_checked : box21995_13_gram306.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram304_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram306_run (by decide +kernel)

def box21995_13_gram304 : Tree 12 := .split 11 0x40b1b690b46060b240b1b690b46060b2b690b251b051 0 5 (195534005991215) box21995_13_gram305 box21995_13_gram306
private theorem box21995_13_gram304_checked : box21995_13_gram304.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram300_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram304_run box21995_13_gram304_left_eq box21995_13_gram304_right_eq box21995_13_gram305_checked box21995_13_gram306_checked

def box21995_13_gram300 : Tree 12 := .split 6 0x908380537032325021505310 1 11 (112474937046254) box21995_13_gram301 box21995_13_gram304
private theorem box21995_13_gram300_checked : box21995_13_gram300.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram292_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram300_run box21995_13_gram300_left_eq box21995_13_gram300_right_eq box21995_13_gram301_checked box21995_13_gram304_checked

def box21995_13_gram292 : Tree 12 := .split 3 0x98b3b310b051 0 5 (192848810022344) box21995_13_gram293 box21995_13_gram300
theorem box21995_13_gram292_checked : box21995_13_gram292.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram276_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram292_run box21995_13_gram292_left_eq box21995_13_gram292_right_eq box21995_13_gram293_checked box21995_13_gram300_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
