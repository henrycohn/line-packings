module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram608_run : box27686_17_gram607_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram607_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram607_left

private def box27686_17_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram607_left 0 0 1 10 (68858685215994) false).map Grid.toRows)
private def box27686_17_gram608_left : Option (Grid 12) := box27686_17_gram608_leftRows.map Grid.ofRows
private theorem box27686_17_gram608_left_eq : splitChild? row27686Orientation.signs box27686_17_gram607_left 0 0 1 10 (68858685215994) false = box27686_17_gram608_left := by decide +kernel

private def box27686_17_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram607_left 0 0 1 10 (68858685215994) true).map Grid.toRows)
private def box27686_17_gram608_right : Option (Grid 12) := box27686_17_gram608_rightRows.map Grid.ofRows
private theorem box27686_17_gram608_right_eq : splitChild? row27686Orientation.signs box27686_17_gram607_left 0 0 1 10 (68858685215994) true = box27686_17_gram608_right := by decide +kernel

private theorem box27686_17_gram609_run : box27686_17_gram608_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram608_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram608_left

private def box27686_17_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram608_left 0 0 3 7 (40188086196931) false).map Grid.toRows)
private def box27686_17_gram609_left : Option (Grid 12) := box27686_17_gram609_leftRows.map Grid.ofRows
private theorem box27686_17_gram609_left_eq : splitChild? row27686Orientation.signs box27686_17_gram608_left 0 0 3 7 (40188086196931) false = box27686_17_gram609_left := by decide +kernel

private def box27686_17_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram608_left 0 0 3 7 (40188086196931) true).map Grid.toRows)
private def box27686_17_gram609_right : Option (Grid 12) := box27686_17_gram609_rightRows.map Grid.ofRows
private theorem box27686_17_gram609_right_eq : splitChild? row27686Orientation.signs box27686_17_gram608_left 0 0 3 7 (40188086196931) true = box27686_17_gram609_right := by decide +kernel

private theorem box27686_17_gram610_run : box27686_17_gram609_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram609_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram609_left

private def box27686_17_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram609_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram610_left : Option (Grid 12) := box27686_17_gram610_leftRows.map Grid.ofRows
private theorem box27686_17_gram610_left_eq : splitChild? row27686Orientation.signs box27686_17_gram609_left 0 0 1 7 (-91901038730147) false = box27686_17_gram610_left := by decide +kernel

private def box27686_17_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram609_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram610_right : Option (Grid 12) := box27686_17_gram610_rightRows.map Grid.ofRows
private theorem box27686_17_gram610_right_eq : splitChild? row27686Orientation.signs box27686_17_gram609_left 0 0 1 7 (-91901038730147) true = box27686_17_gram610_right := by decide +kernel

private def box27686_17_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram610_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_17_gram611_run0 : Option (Grid 12) := box27686_17_gram611_run0Rows.map Grid.ofRows
private theorem box27686_17_gram611_run0_eq : (box27686_17_gram610_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_17_gram611_run0 := by decide +kernel

private theorem box27686_17_gram611_run : box27686_17_gram610_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_17_gram611_run0 :=
  box27686_17_gram611_run0_eq

private def box27686_17_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram611_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram611_left : Option (Grid 12) := box27686_17_gram611_leftRows.map Grid.ofRows
private theorem box27686_17_gram611_left_eq : splitChild? row27686Orientation.signs box27686_17_gram611_run0 0 0 1 10 (45816331701842) false = box27686_17_gram611_left := by decide +kernel

private def box27686_17_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram611_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram611_right : Option (Grid 12) := box27686_17_gram611_rightRows.map Grid.ofRows
private theorem box27686_17_gram611_right_eq : splitChild? row27686Orientation.signs box27686_17_gram611_run0 0 0 1 10 (45816331701842) true = box27686_17_gram611_right := by decide +kernel

private def box27686_17_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram611_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_17_gram612_run0 : Option (Grid 12) := box27686_17_gram612_run0Rows.map Grid.ofRows
private theorem box27686_17_gram612_run0_eq : (box27686_17_gram611_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram612_run0 := by decide +kernel

private theorem box27686_17_gram612_run : box27686_17_gram611_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram612_run0 :=
  box27686_17_gram612_run0_eq

private def box27686_17_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram612_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram612_left : Option (Grid 12) := box27686_17_gram612_leftRows.map Grid.ofRows
private theorem box27686_17_gram612_left_eq : splitChild? row27686Orientation.signs box27686_17_gram612_run0 0 0 3 7 (28264891903790) false = box27686_17_gram612_left := by decide +kernel

private def box27686_17_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram612_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram612_right : Option (Grid 12) := box27686_17_gram612_rightRows.map Grid.ofRows
private theorem box27686_17_gram612_right_eq : splitChild? row27686Orientation.signs box27686_17_gram612_run0 0 0 3 7 (28264891903790) true = box27686_17_gram612_right := by decide +kernel

private def box27686_17_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram612_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_17_gram613_run0 : Option (Grid 12) := box27686_17_gram613_run0Rows.map Grid.ofRows
private theorem box27686_17_gram613_run0_eq : (box27686_17_gram612_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_17_gram613_run0 := by decide +kernel

private theorem box27686_17_gram613_run : box27686_17_gram612_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_17_gram613_run0 :=
  box27686_17_gram613_run0_eq

def box27686_17_gram613 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_17_gram613_checked : box27686_17_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram612_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram613_run (by decide +kernel)

private def box27686_17_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram612_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_17_gram614_run0 : Option (Grid 12) := box27686_17_gram614_run0Rows.map Grid.ofRows
private theorem box27686_17_gram614_run0_eq : (box27686_17_gram612_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_17_gram614_run0 := by decide +kernel

private theorem box27686_17_gram614_run : box27686_17_gram612_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_17_gram614_run0 :=
  box27686_17_gram614_run0_eq

def box27686_17_gram614 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_17_gram614_checked : box27686_17_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram612_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram614_run (by decide +kernel)

def box27686_17_gram612 : Tree 12 := .split 1 0xa471 3 7 (28264891903790) box27686_17_gram613 box27686_17_gram614
private theorem box27686_17_gram612_checked : box27686_17_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram611_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram612_run box27686_17_gram612_left_eq box27686_17_gram612_right_eq box27686_17_gram613_checked box27686_17_gram614_checked

private def box27686_17_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram611_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_17_gram615_run0 : Option (Grid 12) := box27686_17_gram615_run0Rows.map Grid.ofRows
private theorem box27686_17_gram615_run0_eq : (box27686_17_gram611_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_17_gram615_run0 := by decide +kernel

private theorem box27686_17_gram615_run : box27686_17_gram611_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_17_gram615_run0 :=
  box27686_17_gram615_run0_eq

private def box27686_17_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram615_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram615_left : Option (Grid 12) := box27686_17_gram615_leftRows.map Grid.ofRows
private theorem box27686_17_gram615_left_eq : splitChild? row27686Orientation.signs box27686_17_gram615_run0 0 0 3 7 (28264891903790) false = box27686_17_gram615_left := by decide +kernel

private def box27686_17_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram615_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram615_right : Option (Grid 12) := box27686_17_gram615_rightRows.map Grid.ofRows
private theorem box27686_17_gram615_right_eq : splitChild? row27686Orientation.signs box27686_17_gram615_run0 0 0 3 7 (28264891903790) true = box27686_17_gram615_right := by decide +kernel

private def box27686_17_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram615_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_17_gram616_run0 : Option (Grid 12) := box27686_17_gram616_run0Rows.map Grid.ofRows
private theorem box27686_17_gram616_run0_eq : (box27686_17_gram615_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031)) = box27686_17_gram616_run0 := by decide +kernel

private theorem box27686_17_gram616_run : box27686_17_gram615_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031) = box27686_17_gram616_run0 :=
  box27686_17_gram616_run0_eq

def box27686_17_gram616 : Tree 12 := .close 12 0x87418490984084a78493807387a14371437587a3a3717031
private theorem box27686_17_gram616_checked : box27686_17_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram616_run (by decide +kernel)

private def box27686_17_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram615_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_17_gram617_run0 : Option (Grid 12) := box27686_17_gram617_run0Rows.map Grid.ofRows
private theorem box27686_17_gram617_run0_eq : (box27686_17_gram615_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_17_gram617_run0 := by decide +kernel

private theorem box27686_17_gram617_run : box27686_17_gram615_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_17_gram617_run0 :=
  box27686_17_gram617_run0_eq

def box27686_17_gram617 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_17_gram617_checked : box27686_17_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram615_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram617_run (by decide +kernel)

def box27686_17_gram615 : Tree 12 := .split 3 0x75a154a1a471 3 7 (28264891903790) box27686_17_gram616 box27686_17_gram617
private theorem box27686_17_gram615_checked : box27686_17_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram611_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram615_run box27686_17_gram615_left_eq box27686_17_gram615_right_eq box27686_17_gram616_checked box27686_17_gram617_checked

def box27686_17_gram611 : Tree 12 := .split 1 0x8471 1 10 (45816331701842) box27686_17_gram612 box27686_17_gram615
private theorem box27686_17_gram611_checked : box27686_17_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram610_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram611_run box27686_17_gram611_left_eq box27686_17_gram611_right_eq box27686_17_gram612_checked box27686_17_gram615_checked

private def box27686_17_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram610_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_17_gram618_run0 : Option (Grid 12) := box27686_17_gram618_run0Rows.map Grid.ofRows
private theorem box27686_17_gram618_run0_eq : (box27686_17_gram610_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_17_gram618_run0 := by decide +kernel

private theorem box27686_17_gram618_run : box27686_17_gram610_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_17_gram618_run0 :=
  box27686_17_gram618_run0_eq

private def box27686_17_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram618_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram618_left : Option (Grid 12) := box27686_17_gram618_leftRows.map Grid.ofRows
private theorem box27686_17_gram618_left_eq : splitChild? row27686Orientation.signs box27686_17_gram618_run0 0 0 1 10 (45816331701842) false = box27686_17_gram618_left := by decide +kernel

private def box27686_17_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram618_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram618_right : Option (Grid 12) := box27686_17_gram618_rightRows.map Grid.ofRows
private theorem box27686_17_gram618_right_eq : splitChild? row27686Orientation.signs box27686_17_gram618_run0 0 0 1 10 (45816331701842) true = box27686_17_gram618_right := by decide +kernel

private def box27686_17_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram618_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_17_gram619_run0 : Option (Grid 12) := box27686_17_gram619_run0Rows.map Grid.ofRows
private theorem box27686_17_gram619_run0_eq : (box27686_17_gram618_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_17_gram619_run0 := by decide +kernel

private theorem box27686_17_gram619_run : box27686_17_gram618_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_17_gram619_run0 :=
  box27686_17_gram619_run0_eq

def box27686_17_gram619 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_17_gram619_checked : box27686_17_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram618_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram619_run (by decide +kernel)

private def box27686_17_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram618_right.bind (run row27686Orientation.signs 11 0x9174978387a197419180984084a78173807387a1a471))).map Grid.toRows)
private def box27686_17_gram620_run0 : Option (Grid 12) := box27686_17_gram620_run0Rows.map Grid.ofRows
private theorem box27686_17_gram620_run0_eq : (box27686_17_gram618_right.bind (run row27686Orientation.signs 11 0x9174978387a197419180984084a78173807387a1a471)) = box27686_17_gram620_run0 := by decide +kernel

private theorem box27686_17_gram620_run : box27686_17_gram618_right.bind (run row27686Orientation.signs 11 0x9174978387a197419180984084a78173807387a1a471) = box27686_17_gram620_run0 :=
  box27686_17_gram620_run0_eq

def box27686_17_gram620 : Tree 12 := .close 11 0x9174978387a197419180984084a78173807387a1a471
private theorem box27686_17_gram620_checked : box27686_17_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram618_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram620_run (by decide +kernel)

def box27686_17_gram618 : Tree 12 := .split 2 0x84717031 1 10 (45816331701842) box27686_17_gram619 box27686_17_gram620
private theorem box27686_17_gram618_checked : box27686_17_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram610_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram618_run box27686_17_gram618_left_eq box27686_17_gram618_right_eq box27686_17_gram619_checked box27686_17_gram620_checked

def box27686_17_gram610 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram611 box27686_17_gram618
private theorem box27686_17_gram610_checked : box27686_17_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram609_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram610_run box27686_17_gram610_left_eq box27686_17_gram610_right_eq box27686_17_gram611_checked box27686_17_gram618_checked

private theorem box27686_17_gram621_run : box27686_17_gram609_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram609_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram609_right

private def box27686_17_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram609_right 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram621_left : Option (Grid 12) := box27686_17_gram621_leftRows.map Grid.ofRows
private theorem box27686_17_gram621_left_eq : splitChild? row27686Orientation.signs box27686_17_gram609_right 0 0 1 7 (-91901038730147) false = box27686_17_gram621_left := by decide +kernel

private def box27686_17_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram609_right 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram621_right : Option (Grid 12) := box27686_17_gram621_rightRows.map Grid.ofRows
private theorem box27686_17_gram621_right_eq : splitChild? row27686Orientation.signs box27686_17_gram609_right 0 0 1 7 (-91901038730147) true = box27686_17_gram621_right := by decide +kernel

private def box27686_17_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram621_left.bind (run row27686Orientation.signs 3 0xa47184714371))).map Grid.toRows)
private def box27686_17_gram622_run0 : Option (Grid 12) := box27686_17_gram622_run0Rows.map Grid.ofRows
private theorem box27686_17_gram622_run0_eq : (box27686_17_gram621_left.bind (run row27686Orientation.signs 3 0xa47184714371)) = box27686_17_gram622_run0 := by decide +kernel

private theorem box27686_17_gram622_run : box27686_17_gram621_left.bind (run row27686Orientation.signs 3 0xa47184714371) = box27686_17_gram622_run0 :=
  box27686_17_gram622_run0_eq

private def box27686_17_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram622_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram622_left : Option (Grid 12) := box27686_17_gram622_leftRows.map Grid.ofRows
private theorem box27686_17_gram622_left_eq : splitChild? row27686Orientation.signs box27686_17_gram622_run0 0 0 1 10 (45816331701842) false = box27686_17_gram622_left := by decide +kernel

private def box27686_17_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram622_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram622_right : Option (Grid 12) := box27686_17_gram622_rightRows.map Grid.ofRows
private theorem box27686_17_gram622_right_eq : splitChild? row27686Orientation.signs box27686_17_gram622_run0 0 0 1 10 (45816331701842) true = box27686_17_gram622_right := by decide +kernel

private def box27686_17_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram622_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_17_gram623_run0 : Option (Grid 12) := box27686_17_gram623_run0Rows.map Grid.ofRows
private theorem box27686_17_gram623_run0_eq : (box27686_17_gram622_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_17_gram623_run0 := by decide +kernel

private theorem box27686_17_gram623_run : box27686_17_gram622_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_17_gram623_run0 :=
  box27686_17_gram623_run0_eq

private def box27686_17_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram623_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram623_left : Option (Grid 12) := box27686_17_gram623_leftRows.map Grid.ofRows
private theorem box27686_17_gram623_left_eq : splitChild? row27686Orientation.signs box27686_17_gram623_run0 0 0 3 7 (52111280490072) false = box27686_17_gram623_left := by decide +kernel

private def box27686_17_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram623_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram623_right : Option (Grid 12) := box27686_17_gram623_rightRows.map Grid.ofRows
private theorem box27686_17_gram623_right_eq : splitChild? row27686Orientation.signs box27686_17_gram623_run0 0 0 3 7 (52111280490072) true = box27686_17_gram623_right := by decide +kernel

private def box27686_17_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram623_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_17_gram624_run0 : Option (Grid 12) := box27686_17_gram624_run0Rows.map Grid.ofRows
private theorem box27686_17_gram624_run0_eq : (box27686_17_gram623_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_17_gram624_run0 := by decide +kernel

private theorem box27686_17_gram624_run : box27686_17_gram623_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_17_gram624_run0 :=
  box27686_17_gram624_run0_eq

def box27686_17_gram624 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_17_gram624_checked : box27686_17_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram624_run (by decide +kernel)

private def box27686_17_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram623_right.bind (run row27686Orientation.signs 8 0x874184909830807387a187a3a3717031))).map Grid.toRows)
private def box27686_17_gram625_run0 : Option (Grid 12) := box27686_17_gram625_run0Rows.map Grid.ofRows
private theorem box27686_17_gram625_run0_eq : (box27686_17_gram623_right.bind (run row27686Orientation.signs 8 0x874184909830807387a187a3a3717031)) = box27686_17_gram625_run0 := by decide +kernel

private theorem box27686_17_gram625_run : box27686_17_gram623_right.bind (run row27686Orientation.signs 8 0x874184909830807387a187a3a3717031) = box27686_17_gram625_run0 :=
  box27686_17_gram625_run0_eq

def box27686_17_gram625 : Tree 12 := .close 8 0x874184909830807387a187a3a3717031
private theorem box27686_17_gram625_checked : box27686_17_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram623_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram625_run (by decide +kernel)

def box27686_17_gram623 : Tree 12 := .split 1 0xa341 3 7 (52111280490072) box27686_17_gram624 box27686_17_gram625
private theorem box27686_17_gram623_checked : box27686_17_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram622_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram623_run box27686_17_gram623_left_eq box27686_17_gram623_right_eq box27686_17_gram624_checked box27686_17_gram625_checked

private def box27686_17_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram622_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_17_gram626_run0 : Option (Grid 12) := box27686_17_gram626_run0Rows.map Grid.ofRows
private theorem box27686_17_gram626_run0_eq : (box27686_17_gram622_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_17_gram626_run0 := by decide +kernel

private theorem box27686_17_gram626_run : box27686_17_gram622_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_17_gram626_run0 :=
  box27686_17_gram626_run0_eq

private def box27686_17_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram626_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram626_left : Option (Grid 12) := box27686_17_gram626_leftRows.map Grid.ofRows
private theorem box27686_17_gram626_left_eq : splitChild? row27686Orientation.signs box27686_17_gram626_run0 0 0 3 7 (52111280490072) false = box27686_17_gram626_left := by decide +kernel

private def box27686_17_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram626_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram626_right : Option (Grid 12) := box27686_17_gram626_rightRows.map Grid.ofRows
private theorem box27686_17_gram626_right_eq : splitChild? row27686Orientation.signs box27686_17_gram626_run0 0 0 3 7 (52111280490072) true = box27686_17_gram626_right := by decide +kernel

private def box27686_17_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram626_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_17_gram627_run0 : Option (Grid 12) := box27686_17_gram627_run0Rows.map Grid.ofRows
private theorem box27686_17_gram627_run0_eq : (box27686_17_gram626_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031)) = box27686_17_gram627_run0 := by decide +kernel

private theorem box27686_17_gram627_run : box27686_17_gram626_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031) = box27686_17_gram627_run0 :=
  box27686_17_gram627_run0_eq

def box27686_17_gram627 : Tree 12 := .close 13 0x84a084909830a083a073807387a1a341403187a3a37143717031
private theorem box27686_17_gram627_checked : box27686_17_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram627_run (by decide +kernel)

private def box27686_17_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram626_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_17_gram628_run0 : Option (Grid 12) := box27686_17_gram628_run0Rows.map Grid.ofRows
private theorem box27686_17_gram628_run0_eq : (box27686_17_gram626_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_17_gram628_run0 := by decide +kernel

private theorem box27686_17_gram628_run : box27686_17_gram626_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_17_gram628_run0 :=
  box27686_17_gram628_run0_eq

private def box27686_17_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram628_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram628_left : Option (Grid 12) := box27686_17_gram628_leftRows.map Grid.ofRows
private theorem box27686_17_gram628_left_eq : splitChild? row27686Orientation.signs box27686_17_gram628_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram628_left := by decide +kernel

private def box27686_17_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram628_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram628_right : Option (Grid 12) := box27686_17_gram628_rightRows.map Grid.ofRows
private theorem box27686_17_gram628_right_eq : splitChild? row27686Orientation.signs box27686_17_gram628_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram628_right := by decide +kernel

private def box27686_17_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram628_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_17_gram629_run0 : Option (Grid 12) := box27686_17_gram629_run0Rows.map Grid.ofRows
private theorem box27686_17_gram629_run0_eq : (box27686_17_gram628_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_17_gram629_run0 := by decide +kernel

private theorem box27686_17_gram629_run : box27686_17_gram628_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_17_gram629_run0 :=
  box27686_17_gram629_run0_eq

def box27686_17_gram629 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_17_gram629_checked : box27686_17_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram628_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram629_run (by decide +kernel)

private def box27686_17_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram628_right.bind (run row27686Orientation.signs 11 0x84a084909810a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_17_gram630_run0 : Option (Grid 12) := box27686_17_gram630_run0Rows.map Grid.ofRows
private theorem box27686_17_gram630_run0_eq : (box27686_17_gram628_right.bind (run row27686Orientation.signs 11 0x84a084909810a0738073914387a1a471a37143717031)) = box27686_17_gram630_run0 := by decide +kernel

private theorem box27686_17_gram630_run : box27686_17_gram628_right.bind (run row27686Orientation.signs 11 0x84a084909810a0738073914387a1a471a37143717031) = box27686_17_gram630_run0 :=
  box27686_17_gram630_run0_eq

def box27686_17_gram630 : Tree 12 := .close 11 0x84a084909810a0738073914387a1a471a37143717031
private theorem box27686_17_gram630_checked : box27686_17_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram628_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram630_run (by decide +kernel)

def box27686_17_gram628 : Tree 12 := .split 2 0x87a3a371 1 7 (-103422215487223) box27686_17_gram629 box27686_17_gram630
private theorem box27686_17_gram628_checked : box27686_17_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram626_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram628_run box27686_17_gram628_left_eq box27686_17_gram628_right_eq box27686_17_gram629_checked box27686_17_gram630_checked

def box27686_17_gram626 : Tree 12 := .split 3 0x435154a1a471 3 7 (52111280490072) box27686_17_gram627 box27686_17_gram628
private theorem box27686_17_gram626_checked : box27686_17_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram622_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram626_run box27686_17_gram626_left_eq box27686_17_gram626_right_eq box27686_17_gram627_checked box27686_17_gram628_checked

def box27686_17_gram622 : Tree 12 := .split 3 0xa47184714371 1 10 (45816331701842) box27686_17_gram623 box27686_17_gram626
private theorem box27686_17_gram622_checked : box27686_17_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram621_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram622_run box27686_17_gram622_left_eq box27686_17_gram622_right_eq box27686_17_gram623_checked box27686_17_gram626_checked

private def box27686_17_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram621_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_17_gram631_run0 : Option (Grid 12) := box27686_17_gram631_run0Rows.map Grid.ofRows
private theorem box27686_17_gram631_run0_eq : (box27686_17_gram621_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_17_gram631_run0 := by decide +kernel

private theorem box27686_17_gram631_run : box27686_17_gram621_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_17_gram631_run0 :=
  box27686_17_gram631_run0_eq

private def box27686_17_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram631_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram631_left : Option (Grid 12) := box27686_17_gram631_leftRows.map Grid.ofRows
private theorem box27686_17_gram631_left_eq : splitChild? row27686Orientation.signs box27686_17_gram631_run0 0 0 1 10 (45816331701842) false = box27686_17_gram631_left := by decide +kernel

private def box27686_17_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram631_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram631_right : Option (Grid 12) := box27686_17_gram631_rightRows.map Grid.ofRows
private theorem box27686_17_gram631_right_eq : splitChild? row27686Orientation.signs box27686_17_gram631_run0 0 0 1 10 (45816331701842) true = box27686_17_gram631_right := by decide +kernel

private def box27686_17_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram631_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_17_gram632_run0 : Option (Grid 12) := box27686_17_gram632_run0Rows.map Grid.ofRows
private theorem box27686_17_gram632_run0_eq : (box27686_17_gram631_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_17_gram632_run0 := by decide +kernel

private theorem box27686_17_gram632_run : box27686_17_gram631_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_17_gram632_run0 :=
  box27686_17_gram632_run0_eq

def box27686_17_gram632 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_17_gram632_checked : box27686_17_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram632_run (by decide +kernel)

private def box27686_17_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram631_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_17_gram633_run0 : Option (Grid 12) := box27686_17_gram633_run0Rows.map Grid.ofRows
private theorem box27686_17_gram633_run0_eq : (box27686_17_gram631_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_17_gram633_run0 := by decide +kernel

private theorem box27686_17_gram633_run : box27686_17_gram631_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_17_gram633_run0 :=
  box27686_17_gram633_run0_eq

def box27686_17_gram633 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_17_gram633_checked : box27686_17_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram633_run (by decide +kernel)

def box27686_17_gram631 : Tree 12 := .split 2 0x84717031 1 10 (45816331701842) box27686_17_gram632 box27686_17_gram633
private theorem box27686_17_gram631_checked : box27686_17_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram621_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram631_run box27686_17_gram631_left_eq box27686_17_gram631_right_eq box27686_17_gram632_checked box27686_17_gram633_checked

def box27686_17_gram621 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram622 box27686_17_gram631
private theorem box27686_17_gram621_checked : box27686_17_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram621_run box27686_17_gram621_left_eq box27686_17_gram621_right_eq box27686_17_gram622_checked box27686_17_gram631_checked

def box27686_17_gram609 : Tree 12 := .split 0 0x0 3 7 (40188086196931) box27686_17_gram610 box27686_17_gram621
private theorem box27686_17_gram609_checked : box27686_17_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram608_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram609_run box27686_17_gram609_left_eq box27686_17_gram609_right_eq box27686_17_gram610_checked box27686_17_gram621_checked

private theorem box27686_17_gram634_run : box27686_17_gram608_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram608_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram608_right

private def box27686_17_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram608_right 0 0 3 7 (40188086196931) false).map Grid.toRows)
private def box27686_17_gram634_left : Option (Grid 12) := box27686_17_gram634_leftRows.map Grid.ofRows
private theorem box27686_17_gram634_left_eq : splitChild? row27686Orientation.signs box27686_17_gram608_right 0 0 3 7 (40188086196931) false = box27686_17_gram634_left := by decide +kernel

private def box27686_17_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram608_right 0 0 3 7 (40188086196931) true).map Grid.toRows)
private def box27686_17_gram634_right : Option (Grid 12) := box27686_17_gram634_rightRows.map Grid.ofRows
private theorem box27686_17_gram634_right_eq : splitChild? row27686Orientation.signs box27686_17_gram608_right 0 0 3 7 (40188086196931) true = box27686_17_gram634_right := by decide +kernel

private theorem box27686_17_gram635_run : box27686_17_gram634_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram634_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram634_left

private def box27686_17_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram634_left 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram635_left : Option (Grid 12) := box27686_17_gram635_leftRows.map Grid.ofRows
private theorem box27686_17_gram635_left_eq : splitChild? row27686Orientation.signs box27686_17_gram634_left 0 0 1 10 (91901038730146) false = box27686_17_gram635_left := by decide +kernel

private def box27686_17_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram634_left 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram635_right : Option (Grid 12) := box27686_17_gram635_rightRows.map Grid.ofRows
private theorem box27686_17_gram635_right_eq : splitChild? row27686Orientation.signs box27686_17_gram634_left 0 0 1 10 (91901038730146) true = box27686_17_gram635_right := by decide +kernel

private theorem box27686_17_gram636_run : box27686_17_gram635_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram635_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram635_left

private def box27686_17_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram635_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram636_left : Option (Grid 12) := box27686_17_gram636_leftRows.map Grid.ofRows
private theorem box27686_17_gram636_left_eq : splitChild? row27686Orientation.signs box27686_17_gram635_left 0 0 1 7 (-91901038730147) false = box27686_17_gram636_left := by decide +kernel

private def box27686_17_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram635_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram636_right : Option (Grid 12) := box27686_17_gram636_rightRows.map Grid.ofRows
private theorem box27686_17_gram636_right_eq : splitChild? row27686Orientation.signs box27686_17_gram635_left 0 0 1 7 (-91901038730147) true = box27686_17_gram636_right := by decide +kernel

private def box27686_17_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram636_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a34184934371437575a154a1a4717031))).map Grid.toRows)
private def box27686_17_gram637_run0 : Option (Grid 12) := box27686_17_gram637_run0Rows.map Grid.ofRows
private theorem box27686_17_gram637_run0_eq : (box27686_17_gram636_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a34184934371437575a154a1a4717031)) = box27686_17_gram637_run0 := by decide +kernel

private theorem box27686_17_gram637_run : box27686_17_gram636_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a34184934371437575a154a1a4717031) = box27686_17_gram637_run0 :=
  box27686_17_gram637_run0_eq

def box27686_17_gram637 : Tree 12 := .close 15 0x81748490984084a7807387a187a3a34184934371437575a154a1a4717031
private theorem box27686_17_gram637_checked : box27686_17_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram637_run (by decide +kernel)

private def box27686_17_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram636_right.bind (run row27686Orientation.signs 32 0xa871874184908190981071949174978390839173807387a180918190981091749783807387a14031984084a784938173807387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_17_gram638_run0 : Option (Grid 12) := box27686_17_gram638_run0Rows.map Grid.ofRows
private theorem box27686_17_gram638_run0_eq : (box27686_17_gram636_right.bind (run row27686Orientation.signs 32 0xa871874184908190981071949174978390839173807387a180918190981091749783807387a14031984084a784938173807387a14371437587a375a154a1a471a3717031)) = box27686_17_gram638_run0 := by decide +kernel

private def box27686_17_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram638_run0.bind (run row27686Orientation.signs 2 0xa8718741))).map Grid.toRows)
private def box27686_17_gram638_run32 : Option (Grid 12) := box27686_17_gram638_run32Rows.map Grid.ofRows
private theorem box27686_17_gram638_run32_eq : (box27686_17_gram638_run0.bind (run row27686Orientation.signs 2 0xa8718741)) = box27686_17_gram638_run32 := by decide +kernel

private theorem box27686_17_gram638_run : box27686_17_gram636_right.bind (run row27686Orientation.signs 34 0xa871874184908190981071949174978390839173807387a180918190981091749783807387a14031984084a784938173807387a14371437587a375a154a1a471a3717031) = box27686_17_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa871874184908190981071949174978390839173807387a180918190981091749783807387a14031984084a784938173807387a14371437587a375a154a1a471a3717031 box27686_17_gram638_run0_eq (box27686_17_gram638_run32_eq)

def box27686_17_gram638 : Tree 12 := .close 34 0xa871874184908190981071949174978390839173807387a180918190981091749783807387a14031984084a784938173807387a14371437587a375a154a1a471a3717031
private theorem box27686_17_gram638_checked : box27686_17_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram638_run (by decide +kernel)

def box27686_17_gram636 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram637 box27686_17_gram638
private theorem box27686_17_gram636_checked : box27686_17_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram635_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram636_run box27686_17_gram636_left_eq box27686_17_gram636_right_eq box27686_17_gram637_checked box27686_17_gram638_checked

private theorem box27686_17_gram639_run : box27686_17_gram635_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram635_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram635_right

private def box27686_17_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram635_right 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram639_left : Option (Grid 12) := box27686_17_gram639_leftRows.map Grid.ofRows
private theorem box27686_17_gram639_left_eq : splitChild? row27686Orientation.signs box27686_17_gram635_right 0 0 1 7 (-91901038730147) false = box27686_17_gram639_left := by decide +kernel

private def box27686_17_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram635_right 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram639_right : Option (Grid 12) := box27686_17_gram639_rightRows.map Grid.ofRows
private theorem box27686_17_gram639_right_eq : splitChild? row27686Orientation.signs box27686_17_gram635_right 0 0 1 7 (-91901038730147) true = box27686_17_gram639_right := by decide +kernel

private def box27686_17_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram639_left.bind (run row27686Orientation.signs 20 0x7193978387a18190917497839810917497839830807387a187a3a3414371437575a154a1a4717031))).map Grid.toRows)
private def box27686_17_gram640_run0 : Option (Grid 12) := box27686_17_gram640_run0Rows.map Grid.ofRows
private theorem box27686_17_gram640_run0_eq : (box27686_17_gram639_left.bind (run row27686Orientation.signs 20 0x7193978387a18190917497839810917497839830807387a187a3a3414371437575a154a1a4717031)) = box27686_17_gram640_run0 := by decide +kernel

private theorem box27686_17_gram640_run : box27686_17_gram639_left.bind (run row27686Orientation.signs 20 0x7193978387a18190917497839810917497839830807387a187a3a3414371437575a154a1a4717031) = box27686_17_gram640_run0 :=
  box27686_17_gram640_run0_eq

def box27686_17_gram640 : Tree 12 := .close 20 0x7193978387a18190917497839810917497839830807387a187a3a3414371437575a154a1a4717031
private theorem box27686_17_gram640_checked : box27686_17_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram639_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram640_run (by decide +kernel)

private def box27686_17_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram639_right.bind (run row27686Orientation.signs 20 0x98408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a3717031))).map Grid.toRows)
private def box27686_17_gram641_run0 : Option (Grid 12) := box27686_17_gram641_run0Rows.map Grid.ofRows
private theorem box27686_17_gram641_run0_eq : (box27686_17_gram639_right.bind (run row27686Orientation.signs 20 0x98408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a3717031)) = box27686_17_gram641_run0 := by decide +kernel

private theorem box27686_17_gram641_run : box27686_17_gram639_right.bind (run row27686Orientation.signs 20 0x98408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a3717031) = box27686_17_gram641_run0 :=
  box27686_17_gram641_run0_eq

private def box27686_17_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram641_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram641_left : Option (Grid 12) := box27686_17_gram641_leftRows.map Grid.ofRows
private theorem box27686_17_gram641_left_eq : splitChild? row27686Orientation.signs box27686_17_gram641_run0 0 0 3 7 (28264891903790) false = box27686_17_gram641_left := by decide +kernel

private def box27686_17_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram641_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram641_right : Option (Grid 12) := box27686_17_gram641_rightRows.map Grid.ofRows
private theorem box27686_17_gram641_right_eq : splitChild? row27686Orientation.signs box27686_17_gram641_run0 0 0 3 7 (28264891903790) true = box27686_17_gram641_right := by decide +kernel

private def box27686_17_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram641_left.bind (run row27686Orientation.signs 32 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a1809197319174819397839873917387a1819397839873917387a1973191749783817387a19810917497838173807387a19840847381734371))).map Grid.toRows)
private def box27686_17_gram642_run0 : Option (Grid 12) := box27686_17_gram642_run0Rows.map Grid.ofRows
private theorem box27686_17_gram642_run0_eq : (box27686_17_gram641_left.bind (run row27686Orientation.signs 32 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a1809197319174819397839873917387a1819397839873917387a1973191749783817387a19810917497838173807387a19840847381734371)) = box27686_17_gram642_run0 := by decide +kernel

private def box27686_17_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram642_run0.bind (run row27686Orientation.signs 16 0x87a187919731819098107194917497839173807387a190317031719491748193))).map Grid.toRows)
private def box27686_17_gram642_run32 : Option (Grid 12) := box27686_17_gram642_run32Rows.map Grid.ofRows
private theorem box27686_17_gram642_run32_eq : (box27686_17_gram642_run0.bind (run row27686Orientation.signs 16 0x87a187919731819098107194917497839173807387a190317031719491748193)) = box27686_17_gram642_run32 := by decide +kernel

private theorem box27686_17_gram642_run : box27686_17_gram641_left.bind (run row27686Orientation.signs 48 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a1809197319174819397839873917387a1819397839873917387a1973191749783817387a19810917497838173807387a19840847381734371) = box27686_17_gram642_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a1809197319174819397839873917387a1819397839873917387a1973191749783817387a19810917497838173807387a19840847381734371 box27686_17_gram642_run0_eq (box27686_17_gram642_run32_eq)

def box27686_17_gram642 : Tree 12 := .close 48 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a1809197319174819397839873917387a1819397839873917387a1973191749783817387a19810917497838173807387a19840847381734371
private theorem box27686_17_gram642_checked : box27686_17_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram641_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram642_run (by decide +kernel)

private def box27686_17_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram641_right.bind (run row27686Orientation.signs 30 0x7193978387a18190981091749783807387a181939873917387a197319031917481939783987391739731981091749783984084938473807343717031))).map Grid.toRows)
private def box27686_17_gram643_run0 : Option (Grid 12) := box27686_17_gram643_run0Rows.map Grid.ofRows
private theorem box27686_17_gram643_run0_eq : (box27686_17_gram641_right.bind (run row27686Orientation.signs 30 0x7193978387a18190981091749783807387a181939873917387a197319031917481939783987391739731981091749783984084938473807343717031)) = box27686_17_gram643_run0 := by decide +kernel

private theorem box27686_17_gram643_run : box27686_17_gram641_right.bind (run row27686Orientation.signs 30 0x7193978387a18190981091749783807387a181939873917387a197319031917481939783987391739731981091749783984084938473807343717031) = box27686_17_gram643_run0 :=
  box27686_17_gram643_run0_eq

def box27686_17_gram643 : Tree 12 := .close 30 0x7193978387a18190981091749783807387a181939873917387a197319031917481939783987391739731981091749783984084938473807343717031
private theorem box27686_17_gram643_checked : box27686_17_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram641_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram643_run (by decide +kernel)

def box27686_17_gram641 : Tree 12 := .split 20 0x98408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a3717031 3 7 (28264891903790) box27686_17_gram642 box27686_17_gram643
private theorem box27686_17_gram641_checked : box27686_17_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram639_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram641_run box27686_17_gram641_left_eq box27686_17_gram641_right_eq box27686_17_gram642_checked box27686_17_gram643_checked

def box27686_17_gram639 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram640 box27686_17_gram641
private theorem box27686_17_gram639_checked : box27686_17_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram639_run box27686_17_gram639_left_eq box27686_17_gram639_right_eq box27686_17_gram640_checked box27686_17_gram641_checked

def box27686_17_gram635 : Tree 12 := .split 0 0x0 1 10 (91901038730146) box27686_17_gram636 box27686_17_gram639
private theorem box27686_17_gram635_checked : box27686_17_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram634_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram635_run box27686_17_gram635_left_eq box27686_17_gram635_right_eq box27686_17_gram636_checked box27686_17_gram639_checked

private theorem box27686_17_gram644_run : box27686_17_gram634_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram634_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram634_right

private def box27686_17_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram634_right 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram644_left : Option (Grid 12) := box27686_17_gram644_leftRows.map Grid.ofRows
private theorem box27686_17_gram644_left_eq : splitChild? row27686Orientation.signs box27686_17_gram634_right 0 0 1 10 (91901038730146) false = box27686_17_gram644_left := by decide +kernel

private def box27686_17_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram634_right 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram644_right : Option (Grid 12) := box27686_17_gram644_rightRows.map Grid.ofRows
private theorem box27686_17_gram644_right_eq : splitChild? row27686Orientation.signs box27686_17_gram634_right 0 0 1 10 (91901038730146) true = box27686_17_gram644_right := by decide +kernel

private theorem box27686_17_gram645_run : box27686_17_gram644_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram644_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram644_left

private def box27686_17_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram644_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram645_left : Option (Grid 12) := box27686_17_gram645_leftRows.map Grid.ofRows
private theorem box27686_17_gram645_left_eq : splitChild? row27686Orientation.signs box27686_17_gram644_left 0 0 1 7 (-91901038730147) false = box27686_17_gram645_left := by decide +kernel

private def box27686_17_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram644_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram645_right : Option (Grid 12) := box27686_17_gram645_rightRows.map Grid.ofRows
private theorem box27686_17_gram645_right_eq : splitChild? row27686Orientation.signs box27686_17_gram644_left 0 0 1 7 (-91901038730147) true = box27686_17_gram645_right := by decide +kernel

private def box27686_17_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram645_left.bind (run row27686Orientation.signs 18 0x874184a08490984084a78493807387a187a3a073a051a34150414371435154a1a4717031))).map Grid.toRows)
private def box27686_17_gram646_run0 : Option (Grid 12) := box27686_17_gram646_run0Rows.map Grid.ofRows
private theorem box27686_17_gram646_run0_eq : (box27686_17_gram645_left.bind (run row27686Orientation.signs 18 0x874184a08490984084a78493807387a187a3a073a051a34150414371435154a1a4717031)) = box27686_17_gram646_run0 := by decide +kernel

private theorem box27686_17_gram646_run : box27686_17_gram645_left.bind (run row27686Orientation.signs 18 0x874184a08490984084a78493807387a187a3a073a051a34150414371435154a1a4717031) = box27686_17_gram646_run0 :=
  box27686_17_gram646_run0_eq

def box27686_17_gram646 : Tree 12 := .close 18 0x874184a08490984084a78493807387a187a3a073a051a34150414371435154a1a4717031
private theorem box27686_17_gram646_checked : box27686_17_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram645_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram646_run (by decide +kernel)

private def box27686_17_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram645_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_17_gram647_run0 : Option (Grid 12) := box27686_17_gram647_run0Rows.map Grid.ofRows
private theorem box27686_17_gram647_run0_eq : (box27686_17_gram645_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_17_gram647_run0 := by decide +kernel

private theorem box27686_17_gram647_run : box27686_17_gram645_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_17_gram647_run0 :=
  box27686_17_gram647_run0_eq

private def box27686_17_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram647_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram647_left : Option (Grid 12) := box27686_17_gram647_leftRows.map Grid.ofRows
private theorem box27686_17_gram647_left_eq : splitChild? row27686Orientation.signs box27686_17_gram647_run0 0 0 3 7 (52111280490072) false = box27686_17_gram647_left := by decide +kernel

private def box27686_17_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram647_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram647_right : Option (Grid 12) := box27686_17_gram647_rightRows.map Grid.ofRows
private theorem box27686_17_gram647_right_eq : splitChild? row27686Orientation.signs box27686_17_gram647_run0 0 0 3 7 (52111280490072) true = box27686_17_gram647_right := by decide +kernel

private def box27686_17_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram647_left.bind (run row27686Orientation.signs 14 0x91749783874184909180984084a7807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_17_gram648_run0 : Option (Grid 12) := box27686_17_gram648_run0Rows.map Grid.ofRows
private theorem box27686_17_gram648_run0_eq : (box27686_17_gram647_left.bind (run row27686Orientation.signs 14 0x91749783874184909180984084a7807387a187a38493a37143717031)) = box27686_17_gram648_run0 := by decide +kernel

private theorem box27686_17_gram648_run : box27686_17_gram647_left.bind (run row27686Orientation.signs 14 0x91749783874184909180984084a7807387a187a38493a37143717031) = box27686_17_gram648_run0 :=
  box27686_17_gram648_run0_eq

def box27686_17_gram648 : Tree 12 := .close 14 0x91749783874184909180984084a7807387a187a38493a37143717031
private theorem box27686_17_gram648_checked : box27686_17_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram647_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram648_run (by decide +kernel)

private def box27686_17_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram647_right.bind (run row27686Orientation.signs 12 0x8174849098408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_17_gram649_run0 : Option (Grid 12) := box27686_17_gram649_run0Rows.map Grid.ofRows
private theorem box27686_17_gram649_run0_eq : (box27686_17_gram647_right.bind (run row27686Orientation.signs 12 0x8174849098408473807387a1403187a38493a37143717031)) = box27686_17_gram649_run0 := by decide +kernel

private theorem box27686_17_gram649_run : box27686_17_gram647_right.bind (run row27686Orientation.signs 12 0x8174849098408473807387a1403187a38493a37143717031) = box27686_17_gram649_run0 :=
  box27686_17_gram649_run0_eq

def box27686_17_gram649 : Tree 12 := .close 12 0x8174849098408473807387a1403187a38493a37143717031
private theorem box27686_17_gram649_checked : box27686_17_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram649_run (by decide +kernel)

def box27686_17_gram647 : Tree 12 := .split 3 0x435154a1a471 3 7 (52111280490072) box27686_17_gram648 box27686_17_gram649
private theorem box27686_17_gram647_checked : box27686_17_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram645_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram647_run box27686_17_gram647_left_eq box27686_17_gram647_right_eq box27686_17_gram648_checked box27686_17_gram649_checked

def box27686_17_gram645 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram646 box27686_17_gram647
private theorem box27686_17_gram645_checked : box27686_17_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram644_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram645_run box27686_17_gram645_left_eq box27686_17_gram645_right_eq box27686_17_gram646_checked box27686_17_gram647_checked

private def box27686_17_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram644_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_17_gram650_run0 : Option (Grid 12) := box27686_17_gram650_run0Rows.map Grid.ofRows
private theorem box27686_17_gram650_run0_eq : (box27686_17_gram644_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_17_gram650_run0 := by decide +kernel

private theorem box27686_17_gram650_run : box27686_17_gram644_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_17_gram650_run0 :=
  box27686_17_gram650_run0_eq

private def box27686_17_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram650_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram650_left : Option (Grid 12) := box27686_17_gram650_leftRows.map Grid.ofRows
private theorem box27686_17_gram650_left_eq : splitChild? row27686Orientation.signs box27686_17_gram650_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram650_left := by decide +kernel

private def box27686_17_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram650_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram650_right : Option (Grid 12) := box27686_17_gram650_rightRows.map Grid.ofRows
private theorem box27686_17_gram650_right_eq : splitChild? row27686Orientation.signs box27686_17_gram650_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram650_right := by decide +kernel

private def box27686_17_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram650_left.bind (run row27686Orientation.signs 16 0xa9839830807387a3a341403143714351a05197419173507375a154a1a4717031))).map Grid.toRows)
private def box27686_17_gram651_run0 : Option (Grid 12) := box27686_17_gram651_run0Rows.map Grid.ofRows
private theorem box27686_17_gram651_run0_eq : (box27686_17_gram650_left.bind (run row27686Orientation.signs 16 0xa9839830807387a3a341403143714351a05197419173507375a154a1a4717031)) = box27686_17_gram651_run0 := by decide +kernel

private theorem box27686_17_gram651_run : box27686_17_gram650_left.bind (run row27686Orientation.signs 16 0xa9839830807387a3a341403143714351a05197419173507375a154a1a4717031) = box27686_17_gram651_run0 :=
  box27686_17_gram651_run0_eq

private def box27686_17_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram651_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram651_left : Option (Grid 12) := box27686_17_gram651_leftRows.map Grid.ofRows
private theorem box27686_17_gram651_left_eq : splitChild? row27686Orientation.signs box27686_17_gram651_run0 0 0 3 7 (52111280490072) false = box27686_17_gram651_left := by decide +kernel

private def box27686_17_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram651_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram651_right : Option (Grid 12) := box27686_17_gram651_rightRows.map Grid.ofRows
private theorem box27686_17_gram651_right_eq : splitChild? row27686Orientation.signs box27686_17_gram651_run0 0 0 3 7 (52111280490072) true = box27686_17_gram651_right := by decide +kernel

private def box27686_17_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram651_left.bind (run row27686Orientation.signs 16 0xa0949074a983978387a198a09870a940974087a3a0738073a341403143717031))).map Grid.toRows)
private def box27686_17_gram652_run0 : Option (Grid 12) := box27686_17_gram652_run0Rows.map Grid.ofRows
private theorem box27686_17_gram652_run0_eq : (box27686_17_gram651_left.bind (run row27686Orientation.signs 16 0xa0949074a983978387a198a09870a940974087a3a0738073a341403143717031)) = box27686_17_gram652_run0 := by decide +kernel

private theorem box27686_17_gram652_run : box27686_17_gram651_left.bind (run row27686Orientation.signs 16 0xa0949074a983978387a198a09870a940974087a3a0738073a341403143717031) = box27686_17_gram652_run0 :=
  box27686_17_gram652_run0_eq

def box27686_17_gram652 : Tree 12 := .close 16 0xa0949074a983978387a198a09870a940974087a3a0738073a341403143717031
private theorem box27686_17_gram652_checked : box27686_17_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram651_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram652_run (by decide +kernel)

private def box27686_17_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram651_right.bind (run row27686Orientation.signs 21 0x93a8a39898a3a983a34198a0a490a940a0848493a983403198a084a0a940983084a7a073807343717031))).map Grid.toRows)
private def box27686_17_gram653_run0 : Option (Grid 12) := box27686_17_gram653_run0Rows.map Grid.ofRows
private theorem box27686_17_gram653_run0_eq : (box27686_17_gram651_right.bind (run row27686Orientation.signs 21 0x93a8a39898a3a983a34198a0a490a940a0848493a983403198a084a0a940983084a7a073807343717031)) = box27686_17_gram653_run0 := by decide +kernel

private theorem box27686_17_gram653_run : box27686_17_gram651_right.bind (run row27686Orientation.signs 21 0x93a8a39898a3a983a34198a0a490a940a0848493a983403198a084a0a940983084a7a073807343717031) = box27686_17_gram653_run0 :=
  box27686_17_gram653_run0_eq

def box27686_17_gram653 : Tree 12 := .close 21 0x93a8a39898a3a983a34198a0a490a940a0848493a983403198a084a0a940983084a7a073807343717031
private theorem box27686_17_gram653_checked : box27686_17_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram653_run (by decide +kernel)

def box27686_17_gram651 : Tree 12 := .split 16 0xa9839830807387a3a341403143714351a05197419173507375a154a1a4717031 3 7 (52111280490072) box27686_17_gram652 box27686_17_gram653
private theorem box27686_17_gram651_checked : box27686_17_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram650_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram651_run box27686_17_gram651_left_eq box27686_17_gram651_right_eq box27686_17_gram652_checked box27686_17_gram653_checked

private def box27686_17_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram650_right.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471))).map Grid.toRows)
private def box27686_17_gram654_run0 : Option (Grid 12) := box27686_17_gram654_run0Rows.map Grid.ofRows
private theorem box27686_17_gram654_run0_eq : (box27686_17_gram650_right.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471)) = box27686_17_gram654_run0 := by decide +kernel

private theorem box27686_17_gram654_run : box27686_17_gram650_right.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471) = box27686_17_gram654_run0 :=
  box27686_17_gram654_run0_eq

private def box27686_17_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram654_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram654_left : Option (Grid 12) := box27686_17_gram654_leftRows.map Grid.ofRows
private theorem box27686_17_gram654_left_eq : splitChild? row27686Orientation.signs box27686_17_gram654_run0 0 0 3 7 (52111280490072) false = box27686_17_gram654_left := by decide +kernel

private def box27686_17_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram654_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram654_right : Option (Grid 12) := box27686_17_gram654_rightRows.map Grid.ofRows
private theorem box27686_17_gram654_right_eq : splitChild? row27686Orientation.signs box27686_17_gram654_run0 0 0 3 7 (52111280490072) true = box27686_17_gram654_right := by decide +kernel

private def box27686_17_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram654_left.bind (run row27686Orientation.signs 32 0x91749783917387a1874181939783917387a198109174849381939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031))).map Grid.toRows)
private def box27686_17_gram655_run0 : Option (Grid 12) := box27686_17_gram655_run0Rows.map Grid.ofRows
private theorem box27686_17_gram655_run0_eq : (box27686_17_gram654_left.bind (run row27686Orientation.signs 32 0x91749783917387a1874181939783917387a198109174849381939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031)) = box27686_17_gram655_run0 := by decide +kernel

private def box27686_17_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram655_run0.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_17_gram655_run32 : Option (Grid 12) := box27686_17_gram655_run32Rows.map Grid.ofRows
private theorem box27686_17_gram655_run32_eq : (box27686_17_gram655_run0.bind (run row27686Orientation.signs 1 0x9174)) = box27686_17_gram655_run32 := by decide +kernel

private theorem box27686_17_gram655_run : box27686_17_gram654_left.bind (run row27686Orientation.signs 33 0x91749783917387a1874181939783917387a198109174849381939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031) = box27686_17_gram655_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x91749783917387a1874181939783917387a198109174849381939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031 box27686_17_gram655_run0_eq (box27686_17_gram655_run32_eq)

def box27686_17_gram655 : Tree 12 := .close 33 0x91749783917387a1874181939783917387a198109174849381939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031
private theorem box27686_17_gram655_checked : box27686_17_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram654_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram655_run (by decide +kernel)

private def box27686_17_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram654_right.bind (run row27686Orientation.signs 32 0x87a18741849084a7719487938193978398739173807387a1809197319031819091749783874198a084a084909180a94098408473807387a1a051403187a38493a983a0735073a37143717031))).map Grid.toRows)
private def box27686_17_gram656_run0 : Option (Grid 12) := box27686_17_gram656_run0Rows.map Grid.ofRows
private theorem box27686_17_gram656_run0_eq : (box27686_17_gram654_right.bind (run row27686Orientation.signs 32 0x87a18741849084a7719487938193978398739173807387a1809197319031819091749783874198a084a084909180a94098408473807387a1a051403187a38493a983a0735073a37143717031)) = box27686_17_gram656_run0 := by decide +kernel

private def box27686_17_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram656_run0.bind (run row27686Orientation.signs 6 0x87a18741849084a771948793))).map Grid.toRows)
private def box27686_17_gram656_run32 : Option (Grid 12) := box27686_17_gram656_run32Rows.map Grid.ofRows
private theorem box27686_17_gram656_run32_eq : (box27686_17_gram656_run0.bind (run row27686Orientation.signs 6 0x87a18741849084a771948793)) = box27686_17_gram656_run32 := by decide +kernel

private theorem box27686_17_gram656_run : box27686_17_gram654_right.bind (run row27686Orientation.signs 38 0x87a18741849084a7719487938193978398739173807387a1809197319031819091749783874198a084a084909180a94098408473807387a1a051403187a38493a983a0735073a37143717031) = box27686_17_gram656_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x87a18741849084a7719487938193978398739173807387a1809197319031819091749783874198a084a084909180a94098408473807387a1a051403187a38493a983a0735073a37143717031 box27686_17_gram656_run0_eq (box27686_17_gram656_run32_eq)

def box27686_17_gram656 : Tree 12 := .close 38 0x87a18741849084a7719487938193978398739173807387a1809197319031819091749783874198a084a084909180a94098408473807387a1a051403187a38493a983a0735073a37143717031
private theorem box27686_17_gram656_checked : box27686_17_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram654_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram656_run (by decide +kernel)

def box27686_17_gram654 : Tree 12 := .split 6 0xa3414371435175a154a1a471 3 7 (52111280490072) box27686_17_gram655 box27686_17_gram656
private theorem box27686_17_gram654_checked : box27686_17_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram654_run box27686_17_gram654_left_eq box27686_17_gram654_right_eq box27686_17_gram655_checked box27686_17_gram656_checked

def box27686_17_gram650 : Tree 12 := .split 2 0xa941a471 1 7 (-91901038730147) box27686_17_gram651 box27686_17_gram654
private theorem box27686_17_gram650_checked : box27686_17_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram644_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram650_run box27686_17_gram650_left_eq box27686_17_gram650_right_eq box27686_17_gram651_checked box27686_17_gram654_checked

def box27686_17_gram644 : Tree 12 := .split 0 0x0 1 10 (91901038730146) box27686_17_gram645 box27686_17_gram650
private theorem box27686_17_gram644_checked : box27686_17_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram634_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram644_run box27686_17_gram644_left_eq box27686_17_gram644_right_eq box27686_17_gram645_checked box27686_17_gram650_checked

def box27686_17_gram634 : Tree 12 := .split 0 0x0 3 7 (40188086196931) box27686_17_gram635 box27686_17_gram644
private theorem box27686_17_gram634_checked : box27686_17_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram634_run box27686_17_gram634_left_eq box27686_17_gram634_right_eq box27686_17_gram635_checked box27686_17_gram644_checked

def box27686_17_gram608 : Tree 12 := .split 0 0x0 1 10 (68858685215994) box27686_17_gram609 box27686_17_gram634
theorem box27686_17_gram608_checked : box27686_17_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram608_run box27686_17_gram608_left_eq box27686_17_gram608_right_eq box27686_17_gram609_checked box27686_17_gram634_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
