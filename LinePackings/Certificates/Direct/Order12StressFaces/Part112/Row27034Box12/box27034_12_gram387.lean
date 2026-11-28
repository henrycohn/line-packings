module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

/-! # Gram checks for row 27034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_12_gram387_run : box27034_12_gram386_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram386_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram386_left

private def box27034_12_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram386_left 0 0 4 6 (-117589355706549) false).map Grid.toRows)
private def box27034_12_gram387_left : Option (Grid 12) := box27034_12_gram387_leftRows.map Grid.ofRows
private theorem box27034_12_gram387_left_eq : splitChild? row27034Orientation.signs box27034_12_gram386_left 0 0 4 6 (-117589355706549) false = box27034_12_gram387_left := by decide +kernel

private def box27034_12_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram386_left 0 0 4 6 (-117589355706549) true).map Grid.toRows)
private def box27034_12_gram387_right : Option (Grid 12) := box27034_12_gram387_rightRows.map Grid.ofRows
private theorem box27034_12_gram387_right_eq : splitChild? row27034Orientation.signs box27034_12_gram386_left 0 0 4 6 (-117589355706549) true = box27034_12_gram387_right := by decide +kernel

private def box27034_12_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram387_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_12_gram388_run0 : Option (Grid 12) := box27034_12_gram388_run0Rows.map Grid.ofRows
private theorem box27034_12_gram388_run0_eq : (box27034_12_gram387_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_12_gram388_run0 := by decide +kernel

private theorem box27034_12_gram388_run : box27034_12_gram387_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_12_gram388_run0 :=
  box27034_12_gram388_run0_eq

private def box27034_12_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram388_run0 0 0 0 11 (161912834265273) false).map Grid.toRows)
private def box27034_12_gram388_left : Option (Grid 12) := box27034_12_gram388_leftRows.map Grid.ofRows
private theorem box27034_12_gram388_left_eq : splitChild? row27034Orientation.signs box27034_12_gram388_run0 0 0 0 11 (161912834265273) false = box27034_12_gram388_left := by decide +kernel

private def box27034_12_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram388_run0 0 0 0 11 (161912834265273) true).map Grid.toRows)
private def box27034_12_gram388_right : Option (Grid 12) := box27034_12_gram388_rightRows.map Grid.ofRows
private theorem box27034_12_gram388_right_eq : splitChild? row27034Orientation.signs box27034_12_gram388_run0 0 0 0 11 (161912834265273) true = box27034_12_gram388_right := by decide +kernel

private theorem box27034_12_gram389_run : box27034_12_gram388_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram388_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram388_left

private def box27034_12_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram388_left 0 0 0 6 (72088758595503) false).map Grid.toRows)
private def box27034_12_gram389_left : Option (Grid 12) := box27034_12_gram389_leftRows.map Grid.ofRows
private theorem box27034_12_gram389_left_eq : splitChild? row27034Orientation.signs box27034_12_gram388_left 0 0 0 6 (72088758595503) false = box27034_12_gram389_left := by decide +kernel

private def box27034_12_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram388_left 0 0 0 6 (72088758595503) true).map Grid.toRows)
private def box27034_12_gram389_right : Option (Grid 12) := box27034_12_gram389_rightRows.map Grid.ofRows
private theorem box27034_12_gram389_right_eq : splitChild? row27034Orientation.signs box27034_12_gram388_left 0 0 0 6 (72088758595503) true = box27034_12_gram389_right := by decide +kernel

private theorem box27034_12_gram390_run : box27034_12_gram389_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram389_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram389_left

private def box27034_12_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram389_left 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram390_left : Option (Grid 12) := box27034_12_gram390_leftRows.map Grid.ofRows
private theorem box27034_12_gram390_left_eq : splitChild? row27034Orientation.signs box27034_12_gram389_left 0 0 4 6 (-163089952817595) false = box27034_12_gram390_left := by decide +kernel

private def box27034_12_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram389_left 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram390_right : Option (Grid 12) := box27034_12_gram390_rightRows.map Grid.ofRows
private theorem box27034_12_gram390_right_eq : splitChild? row27034Orientation.signs box27034_12_gram389_left 0 0 4 6 (-163089952817595) true = box27034_12_gram390_right := by decide +kernel

private def box27034_12_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram390_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_12_gram391_run0 : Option (Grid 12) := box27034_12_gram391_run0Rows.map Grid.ofRows
private theorem box27034_12_gram391_run0_eq : (box27034_12_gram390_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_12_gram391_run0 := by decide +kernel

private theorem box27034_12_gram391_run : box27034_12_gram390_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_12_gram391_run0 :=
  box27034_12_gram391_run0_eq

private def box27034_12_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram391_run0 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram391_left : Option (Grid 12) := box27034_12_gram391_leftRows.map Grid.ofRows
private theorem box27034_12_gram391_left_eq : splitChild? row27034Orientation.signs box27034_12_gram391_run0 0 0 0 11 (138573976433589) false = box27034_12_gram391_left := by decide +kernel

private def box27034_12_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram391_run0 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram391_right : Option (Grid 12) := box27034_12_gram391_rightRows.map Grid.ofRows
private theorem box27034_12_gram391_right_eq : splitChild? row27034Orientation.signs box27034_12_gram391_run0 0 0 0 11 (138573976433589) true = box27034_12_gram391_right := by decide +kernel

private def box27034_12_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram391_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_12_gram392_run0 : Option (Grid 12) := box27034_12_gram392_run0Rows.map Grid.ofRows
private theorem box27034_12_gram392_run0_eq : (box27034_12_gram391_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_12_gram392_run0 := by decide +kernel

private theorem box27034_12_gram392_run : box27034_12_gram391_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_12_gram392_run0 :=
  box27034_12_gram392_run0_eq

private def box27034_12_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram392_run0 0 0 0 6 (49338460039980) false).map Grid.toRows)
private def box27034_12_gram392_left : Option (Grid 12) := box27034_12_gram392_leftRows.map Grid.ofRows
private theorem box27034_12_gram392_left_eq : splitChild? row27034Orientation.signs box27034_12_gram392_run0 0 0 0 6 (49338460039980) false = box27034_12_gram392_left := by decide +kernel

private def box27034_12_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram392_run0 0 0 0 6 (49338460039980) true).map Grid.toRows)
private def box27034_12_gram392_right : Option (Grid 12) := box27034_12_gram392_rightRows.map Grid.ofRows
private theorem box27034_12_gram392_right_eq : splitChild? row27034Orientation.signs box27034_12_gram392_run0 0 0 0 6 (49338460039980) true = box27034_12_gram392_right := by decide +kernel

private def box27034_12_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram392_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_12_gram393_run0 : Option (Grid 12) := box27034_12_gram393_run0Rows.map Grid.ofRows
private theorem box27034_12_gram393_run0_eq : (box27034_12_gram392_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_12_gram393_run0 := by decide +kernel

private theorem box27034_12_gram393_run : box27034_12_gram392_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_12_gram393_run0 :=
  box27034_12_gram393_run0_eq

private def box27034_12_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram393_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram393_left : Option (Grid 12) := box27034_12_gram393_leftRows.map Grid.ofRows
private theorem box27034_12_gram393_left_eq : splitChild? row27034Orientation.signs box27034_12_gram393_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram393_left := by decide +kernel

private def box27034_12_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram393_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram393_right : Option (Grid 12) := box27034_12_gram393_rightRows.map Grid.ofRows
private theorem box27034_12_gram393_right_eq : splitChild? row27034Orientation.signs box27034_12_gram393_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram393_right := by decide +kernel

private def box27034_12_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram393_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_12_gram394_run0 : Option (Grid 12) := box27034_12_gram394_run0Rows.map Grid.ofRows
private theorem box27034_12_gram394_run0_eq : (box27034_12_gram393_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_12_gram394_run0 := by decide +kernel

private theorem box27034_12_gram394_run : box27034_12_gram393_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_12_gram394_run0 :=
  box27034_12_gram394_run0_eq

def box27034_12_gram394 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_12_gram394_checked : box27034_12_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram393_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram394_run (by decide +kernel)

private def box27034_12_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram393_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_12_gram395_run0 : Option (Grid 12) := box27034_12_gram395_run0Rows.map Grid.ofRows
private theorem box27034_12_gram395_run0_eq : (box27034_12_gram393_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_12_gram395_run0 := by decide +kernel

private theorem box27034_12_gram395_run : box27034_12_gram393_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_12_gram395_run0 :=
  box27034_12_gram395_run0_eq

def box27034_12_gram395 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_12_gram395_checked : box27034_12_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram393_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram395_run (by decide +kernel)

def box27034_12_gram393 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-185840251373118) box27034_12_gram394 box27034_12_gram395
private theorem box27034_12_gram393_checked : box27034_12_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram392_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram393_run box27034_12_gram393_left_eq box27034_12_gram393_right_eq box27034_12_gram394_checked box27034_12_gram395_checked

private theorem box27034_12_gram396_run : box27034_12_gram392_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram392_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram392_right

private def box27034_12_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram392_right 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram396_left : Option (Grid 12) := box27034_12_gram396_leftRows.map Grid.ofRows
private theorem box27034_12_gram396_left_eq : splitChild? row27034Orientation.signs box27034_12_gram392_right 0 0 4 6 (-185840251373118) false = box27034_12_gram396_left := by decide +kernel

private def box27034_12_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram392_right 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram396_right : Option (Grid 12) := box27034_12_gram396_rightRows.map Grid.ofRows
private theorem box27034_12_gram396_right_eq : splitChild? row27034Orientation.signs box27034_12_gram392_right 0 0 4 6 (-185840251373118) true = box27034_12_gram396_right := by decide +kernel

private def box27034_12_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram396_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_12_gram397_run0 : Option (Grid 12) := box27034_12_gram397_run0Rows.map Grid.ofRows
private theorem box27034_12_gram397_run0_eq : (box27034_12_gram396_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_12_gram397_run0 := by decide +kernel

private theorem box27034_12_gram397_run : box27034_12_gram396_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_12_gram397_run0 :=
  box27034_12_gram397_run0_eq

def box27034_12_gram397 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_12_gram397_checked : box27034_12_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram396_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram397_run (by decide +kernel)

private def box27034_12_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram396_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_12_gram398_run0 : Option (Grid 12) := box27034_12_gram398_run0Rows.map Grid.ofRows
private theorem box27034_12_gram398_run0_eq : (box27034_12_gram396_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_12_gram398_run0 := by decide +kernel

private theorem box27034_12_gram398_run : box27034_12_gram396_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_12_gram398_run0 :=
  box27034_12_gram398_run0_eq

def box27034_12_gram398 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_12_gram398_checked : box27034_12_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram396_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram398_run (by decide +kernel)

def box27034_12_gram396 : Tree 12 := .split 0 0x0 4 6 (-185840251373118) box27034_12_gram397 box27034_12_gram398
private theorem box27034_12_gram396_checked : box27034_12_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram392_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram396_run box27034_12_gram396_left_eq box27034_12_gram396_right_eq box27034_12_gram397_checked box27034_12_gram398_checked

def box27034_12_gram392 : Tree 12 := .split 1 0xb310 0 6 (49338460039980) box27034_12_gram393 box27034_12_gram396
private theorem box27034_12_gram392_checked : box27034_12_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram391_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram392_run box27034_12_gram392_left_eq box27034_12_gram392_right_eq box27034_12_gram393_checked box27034_12_gram396_checked

private def box27034_12_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram391_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_12_gram399_run0 : Option (Grid 12) := box27034_12_gram399_run0Rows.map Grid.ofRows
private theorem box27034_12_gram399_run0_eq : (box27034_12_gram391_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_12_gram399_run0 := by decide +kernel

private theorem box27034_12_gram399_run : box27034_12_gram391_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_12_gram399_run0 :=
  box27034_12_gram399_run0_eq

private def box27034_12_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram399_run0 0 0 0 6 (49338460039980) false).map Grid.toRows)
private def box27034_12_gram399_left : Option (Grid 12) := box27034_12_gram399_leftRows.map Grid.ofRows
private theorem box27034_12_gram399_left_eq : splitChild? row27034Orientation.signs box27034_12_gram399_run0 0 0 0 6 (49338460039980) false = box27034_12_gram399_left := by decide +kernel

private def box27034_12_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram399_run0 0 0 0 6 (49338460039980) true).map Grid.toRows)
private def box27034_12_gram399_right : Option (Grid 12) := box27034_12_gram399_rightRows.map Grid.ofRows
private theorem box27034_12_gram399_right_eq : splitChild? row27034Orientation.signs box27034_12_gram399_run0 0 0 0 6 (49338460039980) true = box27034_12_gram399_right := by decide +kernel

private def box27034_12_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram399_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_12_gram400_run0 : Option (Grid 12) := box27034_12_gram400_run0Rows.map Grid.ofRows
private theorem box27034_12_gram400_run0_eq : (box27034_12_gram399_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_12_gram400_run0 := by decide +kernel

private theorem box27034_12_gram400_run : box27034_12_gram399_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_12_gram400_run0 :=
  box27034_12_gram400_run0_eq

private def box27034_12_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram400_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram400_left : Option (Grid 12) := box27034_12_gram400_leftRows.map Grid.ofRows
private theorem box27034_12_gram400_left_eq : splitChild? row27034Orientation.signs box27034_12_gram400_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram400_left := by decide +kernel

private def box27034_12_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram400_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram400_right : Option (Grid 12) := box27034_12_gram400_rightRows.map Grid.ofRows
private theorem box27034_12_gram400_right_eq : splitChild? row27034Orientation.signs box27034_12_gram400_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram400_right := by decide +kernel

private def box27034_12_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram400_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_12_gram401_run0 : Option (Grid 12) := box27034_12_gram401_run0Rows.map Grid.ofRows
private theorem box27034_12_gram401_run0_eq : (box27034_12_gram400_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_12_gram401_run0 := by decide +kernel

private theorem box27034_12_gram401_run : box27034_12_gram400_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_12_gram401_run0 :=
  box27034_12_gram401_run0_eq

def box27034_12_gram401 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_12_gram401_checked : box27034_12_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram400_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram401_run (by decide +kernel)

private def box27034_12_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram400_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_12_gram402_run0 : Option (Grid 12) := box27034_12_gram402_run0Rows.map Grid.ofRows
private theorem box27034_12_gram402_run0_eq : (box27034_12_gram400_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_12_gram402_run0 := by decide +kernel

private theorem box27034_12_gram402_run : box27034_12_gram400_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_12_gram402_run0 :=
  box27034_12_gram402_run0_eq

def box27034_12_gram402 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_12_gram402_checked : box27034_12_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram400_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram402_run (by decide +kernel)

def box27034_12_gram400 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-185840251373118) box27034_12_gram401 box27034_12_gram402
private theorem box27034_12_gram400_checked : box27034_12_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram399_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram400_run box27034_12_gram400_left_eq box27034_12_gram400_right_eq box27034_12_gram401_checked box27034_12_gram402_checked

private theorem box27034_12_gram403_run : box27034_12_gram399_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram399_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram399_right

private def box27034_12_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram399_right 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram403_left : Option (Grid 12) := box27034_12_gram403_leftRows.map Grid.ofRows
private theorem box27034_12_gram403_left_eq : splitChild? row27034Orientation.signs box27034_12_gram399_right 0 0 4 6 (-185840251373118) false = box27034_12_gram403_left := by decide +kernel

private def box27034_12_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram399_right 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram403_right : Option (Grid 12) := box27034_12_gram403_rightRows.map Grid.ofRows
private theorem box27034_12_gram403_right_eq : splitChild? row27034Orientation.signs box27034_12_gram399_right 0 0 4 6 (-185840251373118) true = box27034_12_gram403_right := by decide +kernel

private def box27034_12_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram403_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_12_gram404_run0 : Option (Grid 12) := box27034_12_gram404_run0Rows.map Grid.ofRows
private theorem box27034_12_gram404_run0_eq : (box27034_12_gram403_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_12_gram404_run0 := by decide +kernel

private theorem box27034_12_gram404_run : box27034_12_gram403_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_12_gram404_run0 :=
  box27034_12_gram404_run0_eq

def box27034_12_gram404 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_12_gram404_checked : box27034_12_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram403_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram404_run (by decide +kernel)

private def box27034_12_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram403_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_12_gram405_run0 : Option (Grid 12) := box27034_12_gram405_run0Rows.map Grid.ofRows
private theorem box27034_12_gram405_run0_eq : (box27034_12_gram403_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_12_gram405_run0 := by decide +kernel

private theorem box27034_12_gram405_run : box27034_12_gram403_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_12_gram405_run0 :=
  box27034_12_gram405_run0_eq

def box27034_12_gram405 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_12_gram405_checked : box27034_12_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram403_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram405_run (by decide +kernel)

def box27034_12_gram403 : Tree 12 := .split 0 0x0 4 6 (-185840251373118) box27034_12_gram404 box27034_12_gram405
private theorem box27034_12_gram403_checked : box27034_12_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram399_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram403_run box27034_12_gram403_left_eq box27034_12_gram403_right_eq box27034_12_gram404_checked box27034_12_gram405_checked

def box27034_12_gram399 : Tree 12 := .split 1 0xb310 0 6 (49338460039980) box27034_12_gram400 box27034_12_gram403
private theorem box27034_12_gram399_checked : box27034_12_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram391_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram399_run box27034_12_gram399_left_eq box27034_12_gram399_right_eq box27034_12_gram400_checked box27034_12_gram403_checked

def box27034_12_gram391 : Tree 12 := .split 2 0xb4966394 0 11 (138573976433589) box27034_12_gram392 box27034_12_gram399
private theorem box27034_12_gram391_checked : box27034_12_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram390_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram391_run box27034_12_gram391_left_eq box27034_12_gram391_right_eq box27034_12_gram392_checked box27034_12_gram399_checked

private def box27034_12_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram390_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_12_gram406_run0 : Option (Grid 12) := box27034_12_gram406_run0Rows.map Grid.ofRows
private theorem box27034_12_gram406_run0_eq : (box27034_12_gram390_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_12_gram406_run0 := by decide +kernel

private theorem box27034_12_gram406_run : box27034_12_gram390_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_12_gram406_run0 :=
  box27034_12_gram406_run0_eq

private def box27034_12_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram406_run0 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram406_left : Option (Grid 12) := box27034_12_gram406_leftRows.map Grid.ofRows
private theorem box27034_12_gram406_left_eq : splitChild? row27034Orientation.signs box27034_12_gram406_run0 0 0 0 11 (138573976433589) false = box27034_12_gram406_left := by decide +kernel

private def box27034_12_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram406_run0 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram406_right : Option (Grid 12) := box27034_12_gram406_rightRows.map Grid.ofRows
private theorem box27034_12_gram406_right_eq : splitChild? row27034Orientation.signs box27034_12_gram406_run0 0 0 0 11 (138573976433589) true = box27034_12_gram406_right := by decide +kernel

private def box27034_12_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram406_left.bind (run row27034Orientation.signs 6 0x61b0b260b430b130b410b310))).map Grid.toRows)
private def box27034_12_gram407_run0 : Option (Grid 12) := box27034_12_gram407_run0Rows.map Grid.ofRows
private theorem box27034_12_gram407_run0_eq : (box27034_12_gram406_left.bind (run row27034Orientation.signs 6 0x61b0b260b430b130b410b310)) = box27034_12_gram407_run0 := by decide +kernel

private theorem box27034_12_gram407_run : box27034_12_gram406_left.bind (run row27034Orientation.signs 6 0x61b0b260b430b130b410b310) = box27034_12_gram407_run0 :=
  box27034_12_gram407_run0_eq

private def box27034_12_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram407_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram407_left : Option (Grid 12) := box27034_12_gram407_leftRows.map Grid.ofRows
private theorem box27034_12_gram407_left_eq : splitChild? row27034Orientation.signs box27034_12_gram407_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram407_left := by decide +kernel

private def box27034_12_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram407_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram407_right : Option (Grid 12) := box27034_12_gram407_rightRows.map Grid.ofRows
private theorem box27034_12_gram407_right_eq : splitChild? row27034Orientation.signs box27034_12_gram407_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram407_right := by decide +kernel

private def box27034_12_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram407_left.bind (run row27034Orientation.signs 14 0x3160634061406130631063b4614361b0b460b140b42042b663946340))).map Grid.toRows)
private def box27034_12_gram408_run0 : Option (Grid 12) := box27034_12_gram408_run0Rows.map Grid.ofRows
private theorem box27034_12_gram408_run0_eq : (box27034_12_gram407_left.bind (run row27034Orientation.signs 14 0x3160634061406130631063b4614361b0b460b140b42042b663946340)) = box27034_12_gram408_run0 := by decide +kernel

private theorem box27034_12_gram408_run : box27034_12_gram407_left.bind (run row27034Orientation.signs 14 0x3160634061406130631063b4614361b0b460b140b42042b663946340) = box27034_12_gram408_run0 :=
  box27034_12_gram408_run0_eq

def box27034_12_gram408 : Tree 12 := .close 14 0x3160634061406130631063b4614361b0b460b140b42042b663946340
private theorem box27034_12_gram408_checked : box27034_12_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram407_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram408_run (by decide +kernel)

private def box27034_12_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram407_right.bind (run row27034Orientation.signs 6 0x6430631063b461b4b364b460))).map Grid.toRows)
private def box27034_12_gram409_run0 : Option (Grid 12) := box27034_12_gram409_run0Rows.map Grid.ofRows
private theorem box27034_12_gram409_run0_eq : (box27034_12_gram407_right.bind (run row27034Orientation.signs 6 0x6430631063b461b4b364b460)) = box27034_12_gram409_run0 := by decide +kernel

private theorem box27034_12_gram409_run : box27034_12_gram407_right.bind (run row27034Orientation.signs 6 0x6430631063b461b4b364b460) = box27034_12_gram409_run0 :=
  box27034_12_gram409_run0_eq

def box27034_12_gram409 : Tree 12 := .close 6 0x6430631063b461b4b364b460
private theorem box27034_12_gram409_checked : box27034_12_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram407_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram409_run (by decide +kernel)

def box27034_12_gram407 : Tree 12 := .split 6 0x61b0b260b430b130b410b310 4 6 (-140339654262072) box27034_12_gram408 box27034_12_gram409
private theorem box27034_12_gram407_checked : box27034_12_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram406_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram407_run box27034_12_gram407_left_eq box27034_12_gram407_right_eq box27034_12_gram408_checked box27034_12_gram409_checked

private def box27034_12_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram406_right.bind (run row27034Orientation.signs 25 0x6351634165406140613063b454b36143b46250b1423161b021b0b140321042b663b463b021b0b460b260b430b130b410b310))).map Grid.toRows)
private def box27034_12_gram410_run0 : Option (Grid 12) := box27034_12_gram410_run0Rows.map Grid.ofRows
private theorem box27034_12_gram410_run0_eq : (box27034_12_gram406_right.bind (run row27034Orientation.signs 25 0x6351634165406140613063b454b36143b46250b1423161b021b0b140321042b663b463b021b0b460b260b430b130b410b310)) = box27034_12_gram410_run0 := by decide +kernel

private theorem box27034_12_gram410_run : box27034_12_gram406_right.bind (run row27034Orientation.signs 25 0x6351634165406140613063b454b36143b46250b1423161b021b0b140321042b663b463b021b0b460b260b430b130b410b310) = box27034_12_gram410_run0 :=
  box27034_12_gram410_run0_eq

def box27034_12_gram410 : Tree 12 := .close 25 0x6351634165406140613063b454b36143b46250b1423161b021b0b140321042b663b463b021b0b460b260b430b130b410b310
private theorem box27034_12_gram410_checked : box27034_12_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram406_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram410_run (by decide +kernel)

def box27034_12_gram406 : Tree 12 := .split 1 0x4260 0 11 (138573976433589) box27034_12_gram407 box27034_12_gram410
private theorem box27034_12_gram406_checked : box27034_12_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram390_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram406_run box27034_12_gram406_left_eq box27034_12_gram406_right_eq box27034_12_gram407_checked box27034_12_gram410_checked

def box27034_12_gram390 : Tree 12 := .split 0 0x0 4 6 (-163089952817595) box27034_12_gram391 box27034_12_gram406
private theorem box27034_12_gram390_checked : box27034_12_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram389_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram390_run box27034_12_gram390_left_eq box27034_12_gram390_right_eq box27034_12_gram391_checked box27034_12_gram406_checked

private theorem box27034_12_gram411_run : box27034_12_gram389_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram389_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram389_right

private def box27034_12_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram389_right 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram411_left : Option (Grid 12) := box27034_12_gram411_leftRows.map Grid.ofRows
private theorem box27034_12_gram411_left_eq : splitChild? row27034Orientation.signs box27034_12_gram389_right 0 0 4 6 (-163089952817595) false = box27034_12_gram411_left := by decide +kernel

private def box27034_12_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram389_right 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram411_right : Option (Grid 12) := box27034_12_gram411_rightRows.map Grid.ofRows
private theorem box27034_12_gram411_right_eq : splitChild? row27034Orientation.signs box27034_12_gram389_right 0 0 4 6 (-163089952817595) true = box27034_12_gram411_right := by decide +kernel

private def box27034_12_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram411_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_12_gram412_run0 : Option (Grid 12) := box27034_12_gram412_run0Rows.map Grid.ofRows
private theorem box27034_12_gram412_run0_eq : (box27034_12_gram411_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_12_gram412_run0 := by decide +kernel

private theorem box27034_12_gram412_run : box27034_12_gram411_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_12_gram412_run0 :=
  box27034_12_gram412_run0_eq

private def box27034_12_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram412_run0 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram412_left : Option (Grid 12) := box27034_12_gram412_leftRows.map Grid.ofRows
private theorem box27034_12_gram412_left_eq : splitChild? row27034Orientation.signs box27034_12_gram412_run0 0 0 0 11 (138573976433589) false = box27034_12_gram412_left := by decide +kernel

private def box27034_12_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram412_run0 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram412_right : Option (Grid 12) := box27034_12_gram412_rightRows.map Grid.ofRows
private theorem box27034_12_gram412_right_eq : splitChild? row27034Orientation.signs box27034_12_gram412_run0 0 0 0 11 (138573976433589) true = box27034_12_gram412_right := by decide +kernel

private def box27034_12_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram412_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_12_gram413_run0 : Option (Grid 12) := box27034_12_gram413_run0Rows.map Grid.ofRows
private theorem box27034_12_gram413_run0_eq : (box27034_12_gram412_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_12_gram413_run0 := by decide +kernel

private theorem box27034_12_gram413_run : box27034_12_gram412_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_12_gram413_run0 :=
  box27034_12_gram413_run0_eq

private def box27034_12_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram413_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram413_left : Option (Grid 12) := box27034_12_gram413_leftRows.map Grid.ofRows
private theorem box27034_12_gram413_left_eq : splitChild? row27034Orientation.signs box27034_12_gram413_run0 0 0 0 6 (94839057151026) false = box27034_12_gram413_left := by decide +kernel

private def box27034_12_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram413_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram413_right : Option (Grid 12) := box27034_12_gram413_rightRows.map Grid.ofRows
private theorem box27034_12_gram413_right_eq : splitChild? row27034Orientation.signs box27034_12_gram413_run0 0 0 0 6 (94839057151026) true = box27034_12_gram413_right := by decide +kernel

private theorem box27034_12_gram414_run : box27034_12_gram413_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram413_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram413_left

private def box27034_12_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram413_left 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram414_left : Option (Grid 12) := box27034_12_gram414_leftRows.map Grid.ofRows
private theorem box27034_12_gram414_left_eq : splitChild? row27034Orientation.signs box27034_12_gram413_left 0 0 4 6 (-185840251373118) false = box27034_12_gram414_left := by decide +kernel

private def box27034_12_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram413_left 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram414_right : Option (Grid 12) := box27034_12_gram414_rightRows.map Grid.ofRows
private theorem box27034_12_gram414_right_eq : splitChild? row27034Orientation.signs box27034_12_gram413_left 0 0 4 6 (-185840251373118) true = box27034_12_gram414_right := by decide +kernel

private def box27034_12_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram414_left.bind (run row27034Orientation.signs 21 0x906464b0b490b460b940b41090b690b4b9639043b431b1606140b396b964936461436340b140b4966394))).map Grid.toRows)
private def box27034_12_gram415_run0 : Option (Grid 12) := box27034_12_gram415_run0Rows.map Grid.ofRows
private theorem box27034_12_gram415_run0_eq : (box27034_12_gram414_left.bind (run row27034Orientation.signs 21 0x906464b0b490b460b940b41090b690b4b9639043b431b1606140b396b964936461436340b140b4966394)) = box27034_12_gram415_run0 := by decide +kernel

private theorem box27034_12_gram415_run : box27034_12_gram414_left.bind (run row27034Orientation.signs 21 0x906464b0b490b460b940b41090b690b4b9639043b431b1606140b396b964936461436340b140b4966394) = box27034_12_gram415_run0 :=
  box27034_12_gram415_run0_eq

def box27034_12_gram415 : Tree 12 := .close 21 0x906464b0b490b460b940b41090b690b4b9639043b431b1606140b396b964936461436340b140b4966394
private theorem box27034_12_gram415_checked : box27034_12_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram414_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram415_run (by decide +kernel)

private def box27034_12_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram414_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_12_gram416_run0 : Option (Grid 12) := box27034_12_gram416_run0Rows.map Grid.ofRows
private theorem box27034_12_gram416_run0_eq : (box27034_12_gram414_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_12_gram416_run0 := by decide +kernel

private theorem box27034_12_gram416_run : box27034_12_gram414_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_12_gram416_run0 :=
  box27034_12_gram416_run0_eq

def box27034_12_gram416 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_12_gram416_checked : box27034_12_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram414_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram416_run (by decide +kernel)

def box27034_12_gram414 : Tree 12 := .split 0 0x0 4 6 (-185840251373118) box27034_12_gram415 box27034_12_gram416
private theorem box27034_12_gram414_checked : box27034_12_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram413_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram414_run box27034_12_gram414_left_eq box27034_12_gram414_right_eq box27034_12_gram415_checked box27034_12_gram416_checked

private def box27034_12_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram413_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120))).map Grid.toRows)
private def box27034_12_gram417_run0 : Option (Grid 12) := box27034_12_gram417_run0Rows.map Grid.ofRows
private theorem box27034_12_gram417_run0_eq : (box27034_12_gram413_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120)) = box27034_12_gram417_run0 := by decide +kernel

private theorem box27034_12_gram417_run : box27034_12_gram413_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120) = box27034_12_gram417_run0 :=
  box27034_12_gram417_run0_eq

private def box27034_12_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram417_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram417_left : Option (Grid 12) := box27034_12_gram417_leftRows.map Grid.ofRows
private theorem box27034_12_gram417_left_eq : splitChild? row27034Orientation.signs box27034_12_gram417_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram417_left := by decide +kernel

private def box27034_12_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram417_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram417_right : Option (Grid 12) := box27034_12_gram417_rightRows.map Grid.ofRows
private theorem box27034_12_gram417_right_eq : splitChild? row27034Orientation.signs box27034_12_gram417_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram417_right := by decide +kernel

private def box27034_12_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram417_left.bind (run row27034Orientation.signs 25 0x109490649162906260429231423191b0214090b6429692b3b96390639143423132104296936461b021b0b140b49663946340))).map Grid.toRows)
private def box27034_12_gram418_run0 : Option (Grid 12) := box27034_12_gram418_run0Rows.map Grid.ofRows
private theorem box27034_12_gram418_run0_eq : (box27034_12_gram417_left.bind (run row27034Orientation.signs 25 0x109490649162906260429231423191b0214090b6429692b3b96390639143423132104296936461b021b0b140b49663946340)) = box27034_12_gram418_run0 := by decide +kernel

private theorem box27034_12_gram418_run : box27034_12_gram417_left.bind (run row27034Orientation.signs 25 0x109490649162906260429231423191b0214090b6429692b3b96390639143423132104296936461b021b0b140b49663946340) = box27034_12_gram418_run0 :=
  box27034_12_gram418_run0_eq

def box27034_12_gram418 : Tree 12 := .close 25 0x109490649162906260429231423191b0214090b6429692b3b96390639143423132104296936461b021b0b140b49663946340
private theorem box27034_12_gram418_checked : box27034_12_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram417_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram418_run (by decide +kernel)

private def box27034_12_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram417_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_12_gram419_run0 : Option (Grid 12) := box27034_12_gram419_run0Rows.map Grid.ofRows
private theorem box27034_12_gram419_run0_eq : (box27034_12_gram417_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340)) = box27034_12_gram419_run0 := by decide +kernel

private theorem box27034_12_gram419_run : box27034_12_gram417_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340) = box27034_12_gram419_run0 :=
  box27034_12_gram419_run0_eq

def box27034_12_gram419 : Tree 12 := .close 9 0xb094b9649043b46090b6b9649364b4636340
private theorem box27034_12_gram419_checked : box27034_12_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram417_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram419_run (by decide +kernel)

def box27034_12_gram417 : Tree 12 := .split 4 0xb310b120b2606120 4 6 (-185840251373118) box27034_12_gram418 box27034_12_gram419
private theorem box27034_12_gram417_checked : box27034_12_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram413_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram417_run box27034_12_gram417_left_eq box27034_12_gram417_right_eq box27034_12_gram418_checked box27034_12_gram419_checked

def box27034_12_gram413 : Tree 12 := .split 1 0xb310 0 6 (94839057151026) box27034_12_gram414 box27034_12_gram417
private theorem box27034_12_gram413_checked : box27034_12_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram412_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram413_run box27034_12_gram413_left_eq box27034_12_gram413_right_eq box27034_12_gram414_checked box27034_12_gram417_checked

private def box27034_12_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram412_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_12_gram420_run0 : Option (Grid 12) := box27034_12_gram420_run0Rows.map Grid.ofRows
private theorem box27034_12_gram420_run0_eq : (box27034_12_gram412_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_12_gram420_run0 := by decide +kernel

private theorem box27034_12_gram420_run : box27034_12_gram412_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_12_gram420_run0 :=
  box27034_12_gram420_run0_eq

private def box27034_12_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram420_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram420_left : Option (Grid 12) := box27034_12_gram420_leftRows.map Grid.ofRows
private theorem box27034_12_gram420_left_eq : splitChild? row27034Orientation.signs box27034_12_gram420_run0 0 0 0 6 (94839057151026) false = box27034_12_gram420_left := by decide +kernel

private def box27034_12_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram420_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram420_right : Option (Grid 12) := box27034_12_gram420_rightRows.map Grid.ofRows
private theorem box27034_12_gram420_right_eq : splitChild? row27034Orientation.signs box27034_12_gram420_run0 0 0 0 6 (94839057151026) true = box27034_12_gram420_right := by decide +kernel

private theorem box27034_12_gram421_run : box27034_12_gram420_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram420_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram420_left

private def box27034_12_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram420_left 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram421_left : Option (Grid 12) := box27034_12_gram421_leftRows.map Grid.ofRows
private theorem box27034_12_gram421_left_eq : splitChild? row27034Orientation.signs box27034_12_gram420_left 0 0 4 6 (-185840251373118) false = box27034_12_gram421_left := by decide +kernel

private def box27034_12_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram420_left 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram421_right : Option (Grid 12) := box27034_12_gram421_rightRows.map Grid.ofRows
private theorem box27034_12_gram421_right_eq : splitChild? row27034Orientation.signs box27034_12_gram420_left 0 0 4 6 (-185840251373118) true = box27034_12_gram421_right := by decide +kernel

private def box27034_12_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram421_left.bind (run row27034Orientation.signs 13 0xb431b460b1606140b430b130b396b964936461436340b4966394))).map Grid.toRows)
private def box27034_12_gram422_run0 : Option (Grid 12) := box27034_12_gram422_run0Rows.map Grid.ofRows
private theorem box27034_12_gram422_run0_eq : (box27034_12_gram421_left.bind (run row27034Orientation.signs 13 0xb431b460b1606140b430b130b396b964936461436340b4966394)) = box27034_12_gram422_run0 := by decide +kernel

private theorem box27034_12_gram422_run : box27034_12_gram421_left.bind (run row27034Orientation.signs 13 0xb431b460b1606140b430b130b396b964936461436340b4966394) = box27034_12_gram422_run0 :=
  box27034_12_gram422_run0_eq

def box27034_12_gram422 : Tree 12 := .close 13 0xb431b460b1606140b430b130b396b964936461436340b4966394
private theorem box27034_12_gram422_checked : box27034_12_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram421_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram422_run (by decide +kernel)

private def box27034_12_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram421_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_12_gram423_run0 : Option (Grid 12) := box27034_12_gram423_run0Rows.map Grid.ofRows
private theorem box27034_12_gram423_run0_eq : (box27034_12_gram421_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_12_gram423_run0 := by decide +kernel

private theorem box27034_12_gram423_run : box27034_12_gram421_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_12_gram423_run0 :=
  box27034_12_gram423_run0_eq

def box27034_12_gram423 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_12_gram423_checked : box27034_12_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram421_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram423_run (by decide +kernel)

def box27034_12_gram421 : Tree 12 := .split 0 0x0 4 6 (-185840251373118) box27034_12_gram422 box27034_12_gram423
private theorem box27034_12_gram421_checked : box27034_12_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram420_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram421_run box27034_12_gram421_left_eq box27034_12_gram421_right_eq box27034_12_gram422_checked box27034_12_gram423_checked

private def box27034_12_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram420_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120))).map Grid.toRows)
private def box27034_12_gram424_run0 : Option (Grid 12) := box27034_12_gram424_run0Rows.map Grid.ofRows
private theorem box27034_12_gram424_run0_eq : (box27034_12_gram420_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120)) = box27034_12_gram424_run0 := by decide +kernel

private theorem box27034_12_gram424_run : box27034_12_gram420_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120) = box27034_12_gram424_run0 :=
  box27034_12_gram424_run0_eq

private def box27034_12_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram424_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram424_left : Option (Grid 12) := box27034_12_gram424_leftRows.map Grid.ofRows
private theorem box27034_12_gram424_left_eq : splitChild? row27034Orientation.signs box27034_12_gram424_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram424_left := by decide +kernel

private def box27034_12_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram424_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram424_right : Option (Grid 12) := box27034_12_gram424_rightRows.map Grid.ofRows
private theorem box27034_12_gram424_right_eq : splitChild? row27034Orientation.signs box27034_12_gram424_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram424_right := by decide +kernel

private def box27034_12_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram424_left.bind (run row27034Orientation.signs 22 0x10949064916290626042423190312140429692b3b96390639143423132104296936421b0b165639463406140))).map Grid.toRows)
private def box27034_12_gram425_run0 : Option (Grid 12) := box27034_12_gram425_run0Rows.map Grid.ofRows
private theorem box27034_12_gram425_run0_eq : (box27034_12_gram424_left.bind (run row27034Orientation.signs 22 0x10949064916290626042423190312140429692b3b96390639143423132104296936421b0b165639463406140)) = box27034_12_gram425_run0 := by decide +kernel

private theorem box27034_12_gram425_run : box27034_12_gram424_left.bind (run row27034Orientation.signs 22 0x10949064916290626042423190312140429692b3b96390639143423132104296936421b0b165639463406140) = box27034_12_gram425_run0 :=
  box27034_12_gram425_run0_eq

def box27034_12_gram425 : Tree 12 := .close 22 0x10949064916290626042423190312140429692b3b96390639143423132104296936421b0b165639463406140
private theorem box27034_12_gram425_checked : box27034_12_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram424_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram425_run (by decide +kernel)

private def box27034_12_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram424_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340))).map Grid.toRows)
private def box27034_12_gram426_run0 : Option (Grid 12) := box27034_12_gram426_run0Rows.map Grid.ofRows
private theorem box27034_12_gram426_run0_eq : (box27034_12_gram424_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340)) = box27034_12_gram426_run0 := by decide +kernel

private theorem box27034_12_gram426_run : box27034_12_gram424_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340) = box27034_12_gram426_run0 :=
  box27034_12_gram426_run0_eq

def box27034_12_gram426 : Tree 12 := .close 4 0xb064b460b4636340
private theorem box27034_12_gram426_checked : box27034_12_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram424_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram426_run (by decide +kernel)

def box27034_12_gram424 : Tree 12 := .split 4 0xb310b120b2606120 4 6 (-185840251373118) box27034_12_gram425 box27034_12_gram426
private theorem box27034_12_gram424_checked : box27034_12_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram420_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram424_run box27034_12_gram424_left_eq box27034_12_gram424_right_eq box27034_12_gram425_checked box27034_12_gram426_checked

def box27034_12_gram420 : Tree 12 := .split 1 0xb310 0 6 (94839057151026) box27034_12_gram421 box27034_12_gram424
private theorem box27034_12_gram420_checked : box27034_12_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram412_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram420_run box27034_12_gram420_left_eq box27034_12_gram420_right_eq box27034_12_gram421_checked box27034_12_gram424_checked

def box27034_12_gram412 : Tree 12 := .split 2 0xb4966394 0 11 (138573976433589) box27034_12_gram413 box27034_12_gram420
private theorem box27034_12_gram412_checked : box27034_12_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram411_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram412_run box27034_12_gram412_left_eq box27034_12_gram412_right_eq box27034_12_gram413_checked box27034_12_gram420_checked

private theorem box27034_12_gram427_run : box27034_12_gram411_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram411_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram411_right

private def box27034_12_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram411_right 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram427_left : Option (Grid 12) := box27034_12_gram427_leftRows.map Grid.ofRows
private theorem box27034_12_gram427_left_eq : splitChild? row27034Orientation.signs box27034_12_gram411_right 0 0 0 11 (138573976433589) false = box27034_12_gram427_left := by decide +kernel

private def box27034_12_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram411_right 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram427_right : Option (Grid 12) := box27034_12_gram427_rightRows.map Grid.ofRows
private theorem box27034_12_gram427_right_eq : splitChild? row27034Orientation.signs box27034_12_gram411_right 0 0 0 11 (138573976433589) true = box27034_12_gram427_right := by decide +kernel

private def box27034_12_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram427_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_12_gram428_run0 : Option (Grid 12) := box27034_12_gram428_run0Rows.map Grid.ofRows
private theorem box27034_12_gram428_run0_eq : (box27034_12_gram427_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_12_gram428_run0 := by decide +kernel

private theorem box27034_12_gram428_run : box27034_12_gram427_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_12_gram428_run0 :=
  box27034_12_gram428_run0_eq

private def box27034_12_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram428_run0 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27034_12_gram428_left : Option (Grid 12) := box27034_12_gram428_leftRows.map Grid.ofRows
private theorem box27034_12_gram428_left_eq : splitChild? row27034Orientation.signs box27034_12_gram428_run0 0 0 0 6 (94839057151026) false = box27034_12_gram428_left := by decide +kernel

private def box27034_12_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram428_run0 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27034_12_gram428_right : Option (Grid 12) := box27034_12_gram428_rightRows.map Grid.ofRows
private theorem box27034_12_gram428_right_eq : splitChild? row27034Orientation.signs box27034_12_gram428_run0 0 0 0 6 (94839057151026) true = box27034_12_gram428_right := by decide +kernel

private def box27034_12_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram428_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260))).map Grid.toRows)
private def box27034_12_gram429_run0 : Option (Grid 12) := box27034_12_gram429_run0Rows.map Grid.ofRows
private theorem box27034_12_gram429_run0_eq : (box27034_12_gram428_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260)) = box27034_12_gram429_run0 := by decide +kernel

private theorem box27034_12_gram429_run : box27034_12_gram428_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260) = box27034_12_gram429_run0 :=
  box27034_12_gram429_run0_eq

def box27034_12_gram429 : Tree 12 := .close 9 0xb054b462b4604260b42042b6423121b0b260
private theorem box27034_12_gram429_checked : box27034_12_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram428_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram429_run (by decide +kernel)

private def box27034_12_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram428_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_12_gram430_run0 : Option (Grid 12) := box27034_12_gram430_run0Rows.map Grid.ofRows
private theorem box27034_12_gram430_run0_eq : (box27034_12_gram428_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_12_gram430_run0 := by decide +kernel

private theorem box27034_12_gram430_run : box27034_12_gram428_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_12_gram430_run0 :=
  box27034_12_gram430_run0_eq

private def box27034_12_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram430_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram430_left : Option (Grid 12) := box27034_12_gram430_leftRows.map Grid.ofRows
private theorem box27034_12_gram430_left_eq : splitChild? row27034Orientation.signs box27034_12_gram430_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram430_left := by decide +kernel

private def box27034_12_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram430_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram430_right : Option (Grid 12) := box27034_12_gram430_rightRows.map Grid.ofRows
private theorem box27034_12_gram430_right_eq : splitChild? row27034Orientation.signs box27034_12_gram430_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram430_right := by decide +kernel

private def box27034_12_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram430_left.bind (run row27034Orientation.signs 4 0xb064b46363406394))).map Grid.toRows)
private def box27034_12_gram431_run0 : Option (Grid 12) := box27034_12_gram431_run0Rows.map Grid.ofRows
private theorem box27034_12_gram431_run0_eq : (box27034_12_gram430_left.bind (run row27034Orientation.signs 4 0xb064b46363406394)) = box27034_12_gram431_run0 := by decide +kernel

private theorem box27034_12_gram431_run : box27034_12_gram430_left.bind (run row27034Orientation.signs 4 0xb064b46363406394) = box27034_12_gram431_run0 :=
  box27034_12_gram431_run0_eq

def box27034_12_gram431 : Tree 12 := .close 4 0xb064b46363406394
private theorem box27034_12_gram431_checked : box27034_12_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram430_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram431_run (by decide +kernel)

private def box27034_12_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram430_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_12_gram432_run0 : Option (Grid 12) := box27034_12_gram432_run0Rows.map Grid.ofRows
private theorem box27034_12_gram432_run0_eq : (box27034_12_gram430_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_12_gram432_run0 := by decide +kernel

private theorem box27034_12_gram432_run : box27034_12_gram430_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_12_gram432_run0 :=
  box27034_12_gram432_run0_eq

def box27034_12_gram432 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_12_gram432_checked : box27034_12_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram430_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram432_run (by decide +kernel)

def box27034_12_gram430 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-140339654262072) box27034_12_gram431 box27034_12_gram432
private theorem box27034_12_gram430_checked : box27034_12_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram428_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram430_run box27034_12_gram430_left_eq box27034_12_gram430_right_eq box27034_12_gram431_checked box27034_12_gram432_checked

def box27034_12_gram428 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (94839057151026) box27034_12_gram429 box27034_12_gram430
private theorem box27034_12_gram428_checked : box27034_12_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram427_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram428_run box27034_12_gram428_left_eq box27034_12_gram428_right_eq box27034_12_gram429_checked box27034_12_gram430_checked

private def box27034_12_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram427_right.bind (run row27034Orientation.signs 19 0x40626042423121406420321042b6423121b0b21042103210b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_12_gram433_run0 : Option (Grid 12) := box27034_12_gram433_run0Rows.map Grid.ofRows
private theorem box27034_12_gram433_run0_eq : (box27034_12_gram427_right.bind (run row27034Orientation.signs 19 0x40626042423121406420321042b6423121b0b21042103210b14321b0b460b260b430b130b310)) = box27034_12_gram433_run0 := by decide +kernel

private theorem box27034_12_gram433_run : box27034_12_gram427_right.bind (run row27034Orientation.signs 19 0x40626042423121406420321042b6423121b0b21042103210b14321b0b460b260b430b130b310) = box27034_12_gram433_run0 :=
  box27034_12_gram433_run0_eq

def box27034_12_gram433 : Tree 12 := .close 19 0x40626042423121406420321042b6423121b0b21042103210b14321b0b460b260b430b130b310
private theorem box27034_12_gram433_checked : box27034_12_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram427_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram433_run (by decide +kernel)

def box27034_12_gram427 : Tree 12 := .split 0 0x0 0 11 (138573976433589) box27034_12_gram428 box27034_12_gram433
private theorem box27034_12_gram427_checked : box27034_12_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram411_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram427_run box27034_12_gram427_left_eq box27034_12_gram427_right_eq box27034_12_gram428_checked box27034_12_gram433_checked

def box27034_12_gram411 : Tree 12 := .split 0 0x0 4 6 (-163089952817595) box27034_12_gram412 box27034_12_gram427
private theorem box27034_12_gram411_checked : box27034_12_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram389_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram411_run box27034_12_gram411_left_eq box27034_12_gram411_right_eq box27034_12_gram412_checked box27034_12_gram427_checked

def box27034_12_gram389 : Tree 12 := .split 0 0x0 0 6 (72088758595503) box27034_12_gram390 box27034_12_gram411
private theorem box27034_12_gram389_checked : box27034_12_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram388_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram389_run box27034_12_gram389_left_eq box27034_12_gram389_right_eq box27034_12_gram390_checked box27034_12_gram411_checked

private def box27034_12_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram388_right.bind (run row27034Orientation.signs 8 0xb180541054b380b350b384b0b430b310))).map Grid.toRows)
private def box27034_12_gram434_run0 : Option (Grid 12) := box27034_12_gram434_run0Rows.map Grid.ofRows
private theorem box27034_12_gram434_run0_eq : (box27034_12_gram388_right.bind (run row27034Orientation.signs 8 0xb180541054b380b350b384b0b430b310)) = box27034_12_gram434_run0 := by decide +kernel

private theorem box27034_12_gram434_run : box27034_12_gram388_right.bind (run row27034Orientation.signs 8 0xb180541054b380b350b384b0b430b310) = box27034_12_gram434_run0 :=
  box27034_12_gram434_run0_eq

private def box27034_12_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram434_run0 0 0 0 6 (72088758595503) false).map Grid.toRows)
private def box27034_12_gram434_left : Option (Grid 12) := box27034_12_gram434_leftRows.map Grid.ofRows
private theorem box27034_12_gram434_left_eq : splitChild? row27034Orientation.signs box27034_12_gram434_run0 0 0 0 6 (72088758595503) false = box27034_12_gram434_left := by decide +kernel

private def box27034_12_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram434_run0 0 0 0 6 (72088758595503) true).map Grid.toRows)
private def box27034_12_gram434_right : Option (Grid 12) := box27034_12_gram434_rightRows.map Grid.ofRows
private theorem box27034_12_gram434_right_eq : splitChild? row27034Orientation.signs box27034_12_gram434_run0 0 0 0 6 (72088758595503) true = box27034_12_gram434_right := by decide +kernel

private def box27034_12_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram434_left.bind (run row27034Orientation.signs 12 0x63b44231321042b6b480218082b680b386b063b0b260b310))).map Grid.toRows)
private def box27034_12_gram435_run0 : Option (Grid 12) := box27034_12_gram435_run0Rows.map Grid.ofRows
private theorem box27034_12_gram435_run0_eq : (box27034_12_gram434_left.bind (run row27034Orientation.signs 12 0x63b44231321042b6b480218082b680b386b063b0b260b310)) = box27034_12_gram435_run0 := by decide +kernel

private theorem box27034_12_gram435_run : box27034_12_gram434_left.bind (run row27034Orientation.signs 12 0x63b44231321042b6b480218082b680b386b063b0b260b310) = box27034_12_gram435_run0 :=
  box27034_12_gram435_run0_eq

private def box27034_12_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram435_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram435_left : Option (Grid 12) := box27034_12_gram435_leftRows.map Grid.ofRows
private theorem box27034_12_gram435_left_eq : splitChild? row27034Orientation.signs box27034_12_gram435_run0 0 0 4 6 (-163089952817595) false = box27034_12_gram435_left := by decide +kernel

private def box27034_12_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram435_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram435_right : Option (Grid 12) := box27034_12_gram435_rightRows.map Grid.ofRows
private theorem box27034_12_gram435_right_eq : splitChild? row27034Orientation.signs box27034_12_gram435_run0 0 0 4 6 (-163089952817595) true = box27034_12_gram435_right := by decide +kernel

private def box27034_12_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram435_left.bind (run row27034Orientation.signs 9 0x3120324032414231214032104231214042b6))).map Grid.toRows)
private def box27034_12_gram436_run0 : Option (Grid 12) := box27034_12_gram436_run0Rows.map Grid.ofRows
private theorem box27034_12_gram436_run0_eq : (box27034_12_gram435_left.bind (run row27034Orientation.signs 9 0x3120324032414231214032104231214042b6)) = box27034_12_gram436_run0 := by decide +kernel

private theorem box27034_12_gram436_run : box27034_12_gram435_left.bind (run row27034Orientation.signs 9 0x3120324032414231214032104231214042b6) = box27034_12_gram436_run0 :=
  box27034_12_gram436_run0_eq

def box27034_12_gram436 : Tree 12 := .close 9 0x3120324032414231214032104231214042b6
private theorem box27034_12_gram436_checked : box27034_12_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram435_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram436_run (by decide +kernel)

private def box27034_12_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram435_right.bind (run row27034Orientation.signs 2 0xb4636340))).map Grid.toRows)
private def box27034_12_gram437_run0 : Option (Grid 12) := box27034_12_gram437_run0Rows.map Grid.ofRows
private theorem box27034_12_gram437_run0_eq : (box27034_12_gram435_right.bind (run row27034Orientation.signs 2 0xb4636340)) = box27034_12_gram437_run0 := by decide +kernel

private theorem box27034_12_gram437_run : box27034_12_gram435_right.bind (run row27034Orientation.signs 2 0xb4636340) = box27034_12_gram437_run0 :=
  box27034_12_gram437_run0_eq

def box27034_12_gram437 : Tree 12 := .close 2 0xb4636340
private theorem box27034_12_gram437_checked : box27034_12_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram435_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram437_run (by decide +kernel)

def box27034_12_gram435 : Tree 12 := .split 12 0x63b44231321042b6b480218082b680b386b063b0b260b310 4 6 (-163089952817595) box27034_12_gram436 box27034_12_gram437
private theorem box27034_12_gram435_checked : box27034_12_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram434_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram435_run box27034_12_gram435_left_eq box27034_12_gram435_right_eq box27034_12_gram436_checked box27034_12_gram437_checked

private def box27034_12_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram434_right.bind (run row27034Orientation.signs 3 0xb210b143b310))).map Grid.toRows)
private def box27034_12_gram438_run0 : Option (Grid 12) := box27034_12_gram438_run0Rows.map Grid.ofRows
private theorem box27034_12_gram438_run0_eq : (box27034_12_gram434_right.bind (run row27034Orientation.signs 3 0xb210b143b310)) = box27034_12_gram438_run0 := by decide +kernel

private theorem box27034_12_gram438_run : box27034_12_gram434_right.bind (run row27034Orientation.signs 3 0xb210b143b310) = box27034_12_gram438_run0 :=
  box27034_12_gram438_run0_eq

private def box27034_12_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram438_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram438_left : Option (Grid 12) := box27034_12_gram438_leftRows.map Grid.ofRows
private theorem box27034_12_gram438_left_eq : splitChild? row27034Orientation.signs box27034_12_gram438_run0 0 0 4 6 (-163089952817595) false = box27034_12_gram438_left := by decide +kernel

private def box27034_12_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram438_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram438_right : Option (Grid 12) := box27034_12_gram438_rightRows.map Grid.ofRows
private theorem box27034_12_gram438_right_eq : splitChild? row27034Orientation.signs box27034_12_gram438_run0 0 0 4 6 (-163089952817595) true = box27034_12_gram438_right := by decide +kernel

private def box27034_12_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram438_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_12_gram439_run0 : Option (Grid 12) := box27034_12_gram439_run0Rows.map Grid.ofRows
private theorem box27034_12_gram439_run0_eq : (box27034_12_gram438_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_12_gram439_run0 := by decide +kernel

private theorem box27034_12_gram439_run : box27034_12_gram438_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_12_gram439_run0 :=
  box27034_12_gram439_run0_eq

private def box27034_12_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram439_run0 0 0 0 11 (185251692096956) false).map Grid.toRows)
private def box27034_12_gram439_left : Option (Grid 12) := box27034_12_gram439_leftRows.map Grid.ofRows
private theorem box27034_12_gram439_left_eq : splitChild? row27034Orientation.signs box27034_12_gram439_run0 0 0 0 11 (185251692096956) false = box27034_12_gram439_left := by decide +kernel

private def box27034_12_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram439_run0 0 0 0 11 (185251692096956) true).map Grid.toRows)
private def box27034_12_gram439_right : Option (Grid 12) := box27034_12_gram439_rightRows.map Grid.ofRows
private theorem box27034_12_gram439_right_eq : splitChild? row27034Orientation.signs box27034_12_gram439_run0 0 0 0 11 (185251692096956) true = box27034_12_gram439_right := by decide +kernel

private def box27034_12_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram439_left.bind (run row27034Orientation.signs 32 0xb39663949364b94363424231324021404230321093b663b4b94332414231b4802140b31042b6b964936480b34231b480b180b310321042b663b480b384b021b0b180b430b310))).map Grid.toRows)
private def box27034_12_gram440_run0 : Option (Grid 12) := box27034_12_gram440_run0Rows.map Grid.ofRows
private theorem box27034_12_gram440_run0_eq : (box27034_12_gram439_left.bind (run row27034Orientation.signs 32 0xb39663949364b94363424231324021404230321093b663b4b94332414231b4802140b31042b6b964936480b34231b480b180b310321042b663b480b384b021b0b180b430b310)) = box27034_12_gram440_run0 := by decide +kernel

private def box27034_12_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram440_run0.bind (run row27034Orientation.signs 3 0xb39663949364))).map Grid.toRows)
private def box27034_12_gram440_run32 : Option (Grid 12) := box27034_12_gram440_run32Rows.map Grid.ofRows
private theorem box27034_12_gram440_run32_eq : (box27034_12_gram440_run0.bind (run row27034Orientation.signs 3 0xb39663949364)) = box27034_12_gram440_run32 := by decide +kernel

private theorem box27034_12_gram440_run : box27034_12_gram439_left.bind (run row27034Orientation.signs 35 0xb39663949364b94363424231324021404230321093b663b4b94332414231b4802140b31042b6b964936480b34231b480b180b310321042b663b480b384b021b0b180b430b310) = box27034_12_gram440_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0xb39663949364b94363424231324021404230321093b663b4b94332414231b4802140b31042b6b964936480b34231b480b180b310321042b663b480b384b021b0b180b430b310 box27034_12_gram440_run0_eq (box27034_12_gram440_run32_eq)

def box27034_12_gram440 : Tree 12 := .close 35 0xb39663949364b94363424231324021404230321093b663b4b94332414231b4802140b31042b6b964936480b34231b480b180b310321042b663b480b384b021b0b180b430b310
private theorem box27034_12_gram440_checked : box27034_12_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram439_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram440_run (by decide +kernel)

private def box27034_12_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram439_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_12_gram441_run0 : Option (Grid 12) := box27034_12_gram441_run0Rows.map Grid.ofRows
private theorem box27034_12_gram441_run0_eq : (box27034_12_gram439_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_12_gram441_run0 := by decide +kernel

private theorem box27034_12_gram441_run : box27034_12_gram439_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_12_gram441_run0 :=
  box27034_12_gram441_run0_eq

def box27034_12_gram441 : Tree 12 := .close 1 0xb130
private theorem box27034_12_gram441_checked : box27034_12_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram439_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram441_run (by decide +kernel)

def box27034_12_gram439 : Tree 12 := .split 1 0x6394 0 11 (185251692096956) box27034_12_gram440 box27034_12_gram441
private theorem box27034_12_gram439_checked : box27034_12_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram438_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram439_run box27034_12_gram439_left_eq box27034_12_gram439_right_eq box27034_12_gram440_checked box27034_12_gram441_checked

private def box27034_12_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram438_right.bind (run row27034Orientation.signs 5 0xb160614061b560b56540))).map Grid.toRows)
private def box27034_12_gram442_run0 : Option (Grid 12) := box27034_12_gram442_run0Rows.map Grid.ofRows
private theorem box27034_12_gram442_run0_eq : (box27034_12_gram438_right.bind (run row27034Orientation.signs 5 0xb160614061b560b56540)) = box27034_12_gram442_run0 := by decide +kernel

private theorem box27034_12_gram442_run : box27034_12_gram438_right.bind (run row27034Orientation.signs 5 0xb160614061b560b56540) = box27034_12_gram442_run0 :=
  box27034_12_gram442_run0_eq

def box27034_12_gram442 : Tree 12 := .close 5 0xb160614061b560b56540
private theorem box27034_12_gram442_checked : box27034_12_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram438_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram442_run (by decide +kernel)

def box27034_12_gram438 : Tree 12 := .split 3 0xb210b143b310 4 6 (-163089952817595) box27034_12_gram439 box27034_12_gram442
private theorem box27034_12_gram438_checked : box27034_12_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram434_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram438_run box27034_12_gram438_left_eq box27034_12_gram438_right_eq box27034_12_gram439_checked box27034_12_gram442_checked

def box27034_12_gram434 : Tree 12 := .split 8 0xb180541054b380b350b384b0b430b310 0 6 (72088758595503) box27034_12_gram435 box27034_12_gram438
private theorem box27034_12_gram434_checked : box27034_12_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram388_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram434_run box27034_12_gram434_left_eq box27034_12_gram434_right_eq box27034_12_gram435_checked box27034_12_gram438_checked

def box27034_12_gram388 : Tree 12 := .split 1 0x6394 0 11 (161912834265273) box27034_12_gram389 box27034_12_gram434
private theorem box27034_12_gram388_checked : box27034_12_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram387_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram388_run box27034_12_gram388_left_eq box27034_12_gram388_right_eq box27034_12_gram389_checked box27034_12_gram434_checked

private theorem box27034_12_gram443_run : box27034_12_gram387_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram387_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram387_right

private def box27034_12_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram387_right 0 0 0 11 (161912834265273) false).map Grid.toRows)
private def box27034_12_gram443_left : Option (Grid 12) := box27034_12_gram443_leftRows.map Grid.ofRows
private theorem box27034_12_gram443_left_eq : splitChild? row27034Orientation.signs box27034_12_gram387_right 0 0 0 11 (161912834265273) false = box27034_12_gram443_left := by decide +kernel

private def box27034_12_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram387_right 0 0 0 11 (161912834265273) true).map Grid.toRows)
private def box27034_12_gram443_right : Option (Grid 12) := box27034_12_gram443_rightRows.map Grid.ofRows
private theorem box27034_12_gram443_right_eq : splitChild? row27034Orientation.signs box27034_12_gram387_right 0 0 0 11 (161912834265273) true = box27034_12_gram443_right := by decide +kernel

private def box27034_12_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram443_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_12_gram444_run0 : Option (Grid 12) := box27034_12_gram444_run0Rows.map Grid.ofRows
private theorem box27034_12_gram444_run0_eq : (box27034_12_gram443_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_12_gram444_run0 := by decide +kernel

private theorem box27034_12_gram444_run : box27034_12_gram443_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_12_gram444_run0 :=
  box27034_12_gram444_run0_eq

private def box27034_12_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram444_run0 0 0 0 6 (72088758595503) false).map Grid.toRows)
private def box27034_12_gram444_left : Option (Grid 12) := box27034_12_gram444_leftRows.map Grid.ofRows
private theorem box27034_12_gram444_left_eq : splitChild? row27034Orientation.signs box27034_12_gram444_run0 0 0 0 6 (72088758595503) false = box27034_12_gram444_left := by decide +kernel

private def box27034_12_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram444_run0 0 0 0 6 (72088758595503) true).map Grid.toRows)
private def box27034_12_gram444_right : Option (Grid 12) := box27034_12_gram444_rightRows.map Grid.ofRows
private theorem box27034_12_gram444_right_eq : splitChild? row27034Orientation.signs box27034_12_gram444_run0 0 0 0 6 (72088758595503) true = box27034_12_gram444_right := by decide +kernel

private def box27034_12_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram444_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320))).map Grid.toRows)
private def box27034_12_gram445_run0 : Option (Grid 12) := box27034_12_gram445_run0Rows.map Grid.ofRows
private theorem box27034_12_gram445_run0_eq : (box27034_12_gram444_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320)) = box27034_12_gram445_run0 := by decide +kernel

private theorem box27034_12_gram445_run : box27034_12_gram444_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320) = box27034_12_gram445_run0 :=
  box27034_12_gram445_run0_eq

def box27034_12_gram445 : Tree 12 := .close 10 0xb36464b3b46363406310614361b0b46063406320
private theorem box27034_12_gram445_checked : box27034_12_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram444_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram445_run (by decide +kernel)

private def box27034_12_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram444_right.bind (run row27034Orientation.signs 4 0x632061b0b140b460))).map Grid.toRows)
private def box27034_12_gram446_run0 : Option (Grid 12) := box27034_12_gram446_run0Rows.map Grid.ofRows
private theorem box27034_12_gram446_run0_eq : (box27034_12_gram444_right.bind (run row27034Orientation.signs 4 0x632061b0b140b460)) = box27034_12_gram446_run0 := by decide +kernel

private theorem box27034_12_gram446_run : box27034_12_gram444_right.bind (run row27034Orientation.signs 4 0x632061b0b140b460) = box27034_12_gram446_run0 :=
  box27034_12_gram446_run0_eq

private def box27034_12_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram446_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram446_left : Option (Grid 12) := box27034_12_gram446_leftRows.map Grid.ofRows
private theorem box27034_12_gram446_left_eq : splitChild? row27034Orientation.signs box27034_12_gram446_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram446_left := by decide +kernel

private def box27034_12_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram446_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram446_right : Option (Grid 12) := box27034_12_gram446_rightRows.map Grid.ofRows
private theorem box27034_12_gram446_right_eq : splitChild? row27034Orientation.signs box27034_12_gram446_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram446_right := by decide +kernel

private def box27034_12_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram446_left.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340))).map Grid.toRows)
private def box27034_12_gram447_run0 : Option (Grid 12) := box27034_12_gram447_run0Rows.map Grid.ofRows
private theorem box27034_12_gram447_run0_eq : (box27034_12_gram446_left.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340)) = box27034_12_gram447_run0 := by decide +kernel

private theorem box27034_12_gram447_run : box27034_12_gram446_left.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340) = box27034_12_gram447_run0 :=
  box27034_12_gram447_run0_eq

def box27034_12_gram447 : Tree 12 := .close 8 0x614363b16341614061b0b140b4606340
private theorem box27034_12_gram447_checked : box27034_12_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram446_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram447_run (by decide +kernel)

private def box27034_12_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram446_right.bind (run row27034Orientation.signs 4 0x6043634163406140))).map Grid.toRows)
private def box27034_12_gram448_run0 : Option (Grid 12) := box27034_12_gram448_run0Rows.map Grid.ofRows
private theorem box27034_12_gram448_run0_eq : (box27034_12_gram446_right.bind (run row27034Orientation.signs 4 0x6043634163406140)) = box27034_12_gram448_run0 := by decide +kernel

private theorem box27034_12_gram448_run : box27034_12_gram446_right.bind (run row27034Orientation.signs 4 0x6043634163406140) = box27034_12_gram448_run0 :=
  box27034_12_gram448_run0_eq

def box27034_12_gram448 : Tree 12 := .close 4 0x6043634163406140
private theorem box27034_12_gram448_checked : box27034_12_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram446_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram448_run (by decide +kernel)

def box27034_12_gram446 : Tree 12 := .split 4 0x632061b0b140b460 4 6 (-72088758595504) box27034_12_gram447 box27034_12_gram448
private theorem box27034_12_gram446_checked : box27034_12_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram444_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram446_run box27034_12_gram446_left_eq box27034_12_gram446_right_eq box27034_12_gram447_checked box27034_12_gram448_checked

def box27034_12_gram444 : Tree 12 := .split 2 0xb430b310 0 6 (72088758595503) box27034_12_gram445 box27034_12_gram446
private theorem box27034_12_gram444_checked : box27034_12_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram443_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram444_run box27034_12_gram444_left_eq box27034_12_gram444_right_eq box27034_12_gram445_checked box27034_12_gram446_checked

private def box27034_12_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram443_right.bind (run row27034Orientation.signs 7 0x60b56540541054b350b3b430b310))).map Grid.toRows)
private def box27034_12_gram449_run0 : Option (Grid 12) := box27034_12_gram449_run0Rows.map Grid.ofRows
private theorem box27034_12_gram449_run0_eq : (box27034_12_gram443_right.bind (run row27034Orientation.signs 7 0x60b56540541054b350b3b430b310)) = box27034_12_gram449_run0 := by decide +kernel

private theorem box27034_12_gram449_run : box27034_12_gram443_right.bind (run row27034Orientation.signs 7 0x60b56540541054b350b3b430b310) = box27034_12_gram449_run0 :=
  box27034_12_gram449_run0_eq

def box27034_12_gram449 : Tree 12 := .close 7 0x60b56540541054b350b3b430b310
private theorem box27034_12_gram449_checked : box27034_12_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram443_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram449_run (by decide +kernel)

def box27034_12_gram443 : Tree 12 := .split 0 0x0 0 11 (161912834265273) box27034_12_gram444 box27034_12_gram449
private theorem box27034_12_gram443_checked : box27034_12_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram387_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram443_run box27034_12_gram443_left_eq box27034_12_gram443_right_eq box27034_12_gram444_checked box27034_12_gram449_checked

def box27034_12_gram387 : Tree 12 := .split 0 0x0 4 6 (-117589355706549) box27034_12_gram388 box27034_12_gram443
theorem box27034_12_gram387_checked : box27034_12_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram387_run box27034_12_gram387_left_eq box27034_12_gram387_right_eq box27034_12_gram388_checked box27034_12_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
