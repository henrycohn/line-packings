module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds

/-! # Gram checks for row 12077 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram19_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_8_gram45_run0 : Option (Grid 12) := box12077_8_gram45_run0Rows.map Grid.ofRows
private theorem box12077_8_gram45_run0_eq : (box12077_8_gram19_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_8_gram45_run0 := by decide +kernel

private theorem box12077_8_gram45_run : box12077_8_gram19_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_8_gram45_run0 :=
  box12077_8_gram45_run0_eq

private def box12077_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram45_run0 0 0 10 11 (-160892363325204) false).map Grid.toRows)
private def box12077_8_gram45_left : Option (Grid 12) := box12077_8_gram45_leftRows.map Grid.ofRows
private theorem box12077_8_gram45_left_eq : splitChild? row12077Orientation.signs box12077_8_gram45_run0 0 0 10 11 (-160892363325204) false = box12077_8_gram45_left := by decide +kernel

private def box12077_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram45_run0 0 0 10 11 (-160892363325204) true).map Grid.toRows)
private def box12077_8_gram45_right : Option (Grid 12) := box12077_8_gram45_rightRows.map Grid.ofRows
private theorem box12077_8_gram45_right_eq : splitChild? row12077Orientation.signs box12077_8_gram45_run0 0 0 10 11 (-160892363325204) true = box12077_8_gram45_right := by decide +kernel

private def box12077_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram45_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7))).map Grid.toRows)
private def box12077_8_gram46_run0 : Option (Grid 12) := box12077_8_gram46_run0Rows.map Grid.ofRows
private theorem box12077_8_gram46_run0_eq : (box12077_8_gram45_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7)) = box12077_8_gram46_run0 := by decide +kernel

private theorem box12077_8_gram46_run : box12077_8_gram45_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7) = box12077_8_gram46_run0 :=
  box12077_8_gram46_run0_eq

private def box12077_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram46_run0 0 0 8 10 (-45341255885944) false).map Grid.toRows)
private def box12077_8_gram46_left : Option (Grid 12) := box12077_8_gram46_leftRows.map Grid.ofRows
private theorem box12077_8_gram46_left_eq : splitChild? row12077Orientation.signs box12077_8_gram46_run0 0 0 8 10 (-45341255885944) false = box12077_8_gram46_left := by decide +kernel

private def box12077_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram46_run0 0 0 8 10 (-45341255885944) true).map Grid.toRows)
private def box12077_8_gram46_right : Option (Grid 12) := box12077_8_gram46_rightRows.map Grid.ofRows
private theorem box12077_8_gram46_right_eq : splitChild? row12077Orientation.signs box12077_8_gram46_run0 0 0 8 10 (-45341255885944) true = box12077_8_gram46_right := by decide +kernel

private theorem box12077_8_gram47_run : box12077_8_gram46_left.bind (run row12077Orientation.signs 0 0x0) = box12077_8_gram46_left :=
  run_from_zero row12077Orientation.signs 0 box12077_8_gram46_left

private def box12077_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram46_left 0 0 10 11 (-184002584813056) false).map Grid.toRows)
private def box12077_8_gram47_left : Option (Grid 12) := box12077_8_gram47_leftRows.map Grid.ofRows
private theorem box12077_8_gram47_left_eq : splitChild? row12077Orientation.signs box12077_8_gram46_left 0 0 10 11 (-184002584813056) false = box12077_8_gram47_left := by decide +kernel

private def box12077_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram46_left 0 0 10 11 (-184002584813056) true).map Grid.toRows)
private def box12077_8_gram47_right : Option (Grid 12) := box12077_8_gram47_rightRows.map Grid.ofRows
private theorem box12077_8_gram47_right_eq : splitChild? row12077Orientation.signs box12077_8_gram46_left 0 0 10 11 (-184002584813056) true = box12077_8_gram47_right := by decide +kernel

private def box12077_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_8_gram48_run0 : Option (Grid 12) := box12077_8_gram48_run0Rows.map Grid.ofRows
private theorem box12077_8_gram48_run0_eq : (box12077_8_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_8_gram48_run0 := by decide +kernel

private theorem box12077_8_gram48_run : box12077_8_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_8_gram48_run0 :=
  box12077_8_gram48_run0_eq

private def box12077_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram48_run0 0 0 8 10 (-56896366629870) false).map Grid.toRows)
private def box12077_8_gram48_left : Option (Grid 12) := box12077_8_gram48_leftRows.map Grid.ofRows
private theorem box12077_8_gram48_left_eq : splitChild? row12077Orientation.signs box12077_8_gram48_run0 0 0 8 10 (-56896366629870) false = box12077_8_gram48_left := by decide +kernel

private def box12077_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram48_run0 0 0 8 10 (-56896366629870) true).map Grid.toRows)
private def box12077_8_gram48_right : Option (Grid 12) := box12077_8_gram48_rightRows.map Grid.ofRows
private theorem box12077_8_gram48_right_eq : splitChild? row12077Orientation.signs box12077_8_gram48_run0 0 0 8 10 (-56896366629870) true = box12077_8_gram48_right := by decide +kernel

private def box12077_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram48_left.bind (run row12077Orientation.signs 8 0x76a8a6b8729597ba87baa6b9a9b875a8))).map Grid.toRows)
private def box12077_8_gram49_run0 : Option (Grid 12) := box12077_8_gram49_run0Rows.map Grid.ofRows
private theorem box12077_8_gram49_run0_eq : (box12077_8_gram48_left.bind (run row12077Orientation.signs 8 0x76a8a6b8729597ba87baa6b9a9b875a8)) = box12077_8_gram49_run0 := by decide +kernel

private theorem box12077_8_gram49_run : box12077_8_gram48_left.bind (run row12077Orientation.signs 8 0x76a8a6b8729597ba87baa6b9a9b875a8) = box12077_8_gram49_run0 :=
  box12077_8_gram49_run0_eq

private def box12077_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram49_run0 0 0 10 11 (-195557695556982) false).map Grid.toRows)
private def box12077_8_gram49_left : Option (Grid 12) := box12077_8_gram49_leftRows.map Grid.ofRows
private theorem box12077_8_gram49_left_eq : splitChild? row12077Orientation.signs box12077_8_gram49_run0 0 0 10 11 (-195557695556982) false = box12077_8_gram49_left := by decide +kernel

private def box12077_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram49_run0 0 0 10 11 (-195557695556982) true).map Grid.toRows)
private def box12077_8_gram49_right : Option (Grid 12) := box12077_8_gram49_rightRows.map Grid.ofRows
private theorem box12077_8_gram49_right_eq : splitChild? row12077Orientation.signs box12077_8_gram49_run0 0 0 10 11 (-195557695556982) true = box12077_8_gram49_right := by decide +kernel

private def box12077_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram49_left.bind (run row12077Orientation.signs 13 0x71a6a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_8_gram50_run0 : Option (Grid 12) := box12077_8_gram50_run0Rows.map Grid.ofRows
private theorem box12077_8_gram50_run0_eq : (box12077_8_gram49_left.bind (run row12077Orientation.signs 13 0x71a6a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8)) = box12077_8_gram50_run0 := by decide +kernel

private theorem box12077_8_gram50_run : box12077_8_gram49_left.bind (run row12077Orientation.signs 13 0x71a6a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8) = box12077_8_gram50_run0 :=
  box12077_8_gram50_run0_eq

def box12077_8_gram50 : Tree 12 := .close 13 0x71a6a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8
private theorem box12077_8_gram50_checked : box12077_8_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram50_run (by decide +kernel)

private def box12077_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram49_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_8_gram51_run0 : Option (Grid 12) := box12077_8_gram51_run0Rows.map Grid.ofRows
private theorem box12077_8_gram51_run0_eq : (box12077_8_gram49_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8)) = box12077_8_gram51_run0 := by decide +kernel

private theorem box12077_8_gram51_run : box12077_8_gram49_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8) = box12077_8_gram51_run0 :=
  box12077_8_gram51_run0_eq

def box12077_8_gram51 : Tree 12 := .close 9 0x719661a4a1946194917497ba74bab4a9a9b8
private theorem box12077_8_gram51_checked : box12077_8_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram51_run (by decide +kernel)

def box12077_8_gram49 : Tree 12 := .split 8 0x76a8a6b8729597ba87baa6b9a9b875a8 10 11 (-195557695556982) box12077_8_gram50 box12077_8_gram51
private theorem box12077_8_gram49_checked : box12077_8_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram49_run box12077_8_gram49_left_eq box12077_8_gram49_right_eq box12077_8_gram50_checked box12077_8_gram51_checked

private def box12077_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram48_right.bind (run row12077Orientation.signs 6 0x729576b8b5a7a6b875a887a3))).map Grid.toRows)
private def box12077_8_gram52_run0 : Option (Grid 12) := box12077_8_gram52_run0Rows.map Grid.ofRows
private theorem box12077_8_gram52_run0_eq : (box12077_8_gram48_right.bind (run row12077Orientation.signs 6 0x729576b8b5a7a6b875a887a3)) = box12077_8_gram52_run0 := by decide +kernel

private theorem box12077_8_gram52_run : box12077_8_gram48_right.bind (run row12077Orientation.signs 6 0x729576b8b5a7a6b875a887a3) = box12077_8_gram52_run0 :=
  box12077_8_gram52_run0_eq

private def box12077_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram52_run0 0 0 10 11 (-195557695556982) false).map Grid.toRows)
private def box12077_8_gram52_left : Option (Grid 12) := box12077_8_gram52_leftRows.map Grid.ofRows
private theorem box12077_8_gram52_left_eq : splitChild? row12077Orientation.signs box12077_8_gram52_run0 0 0 10 11 (-195557695556982) false = box12077_8_gram52_left := by decide +kernel

private def box12077_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram52_run0 0 0 10 11 (-195557695556982) true).map Grid.toRows)
private def box12077_8_gram52_right : Option (Grid 12) := box12077_8_gram52_rightRows.map Grid.ofRows
private theorem box12077_8_gram52_right_eq : splitChild? row12077Orientation.signs box12077_8_gram52_run0 0 0 10 11 (-195557695556982) true = box12077_8_gram52_right := by decide +kernel

private def box12077_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram52_left.bind (run row12077Orientation.signs 10 0x21977295917497ba74bab4a9a9b895b8b5a8a9b7))).map Grid.toRows)
private def box12077_8_gram53_run0 : Option (Grid 12) := box12077_8_gram53_run0Rows.map Grid.ofRows
private theorem box12077_8_gram53_run0_eq : (box12077_8_gram52_left.bind (run row12077Orientation.signs 10 0x21977295917497ba74bab4a9a9b895b8b5a8a9b7)) = box12077_8_gram53_run0 := by decide +kernel

private theorem box12077_8_gram53_run : box12077_8_gram52_left.bind (run row12077Orientation.signs 10 0x21977295917497ba74bab4a9a9b895b8b5a8a9b7) = box12077_8_gram53_run0 :=
  box12077_8_gram53_run0_eq

def box12077_8_gram53 : Tree 12 := .close 10 0x21977295917497ba74bab4a9a9b895b8b5a8a9b7
private theorem box12077_8_gram53_checked : box12077_8_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram53_run (by decide +kernel)

private def box12077_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram52_right.bind (run row12077Orientation.signs 13 0x719676b461a4a19461949174917297ba74baa6b964b9b4a9a9b8))).map Grid.toRows)
private def box12077_8_gram54_run0 : Option (Grid 12) := box12077_8_gram54_run0Rows.map Grid.ofRows
private theorem box12077_8_gram54_run0_eq : (box12077_8_gram52_right.bind (run row12077Orientation.signs 13 0x719676b461a4a19461949174917297ba74baa6b964b9b4a9a9b8)) = box12077_8_gram54_run0 := by decide +kernel

private theorem box12077_8_gram54_run : box12077_8_gram52_right.bind (run row12077Orientation.signs 13 0x719676b461a4a19461949174917297ba74baa6b964b9b4a9a9b8) = box12077_8_gram54_run0 :=
  box12077_8_gram54_run0_eq

def box12077_8_gram54 : Tree 12 := .close 13 0x719676b461a4a19461949174917297ba74baa6b964b9b4a9a9b8
private theorem box12077_8_gram54_checked : box12077_8_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram54_run (by decide +kernel)

def box12077_8_gram52 : Tree 12 := .split 6 0x729576b8b5a7a6b875a887a3 10 11 (-195557695556982) box12077_8_gram53 box12077_8_gram54
private theorem box12077_8_gram52_checked : box12077_8_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram52_run box12077_8_gram52_left_eq box12077_8_gram52_right_eq box12077_8_gram53_checked box12077_8_gram54_checked

def box12077_8_gram48 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-56896366629870) box12077_8_gram49 box12077_8_gram52
private theorem box12077_8_gram48_checked : box12077_8_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram48_run box12077_8_gram48_left_eq box12077_8_gram48_right_eq box12077_8_gram49_checked box12077_8_gram52_checked

private def box12077_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram47_right.bind (run row12077Orientation.signs 9 0x65b976a8b5a8b5a7a6b875a887baa6b9a9b8))).map Grid.toRows)
private def box12077_8_gram55_run0 : Option (Grid 12) := box12077_8_gram55_run0Rows.map Grid.ofRows
private theorem box12077_8_gram55_run0_eq : (box12077_8_gram47_right.bind (run row12077Orientation.signs 9 0x65b976a8b5a8b5a7a6b875a887baa6b9a9b8)) = box12077_8_gram55_run0 := by decide +kernel

private theorem box12077_8_gram55_run : box12077_8_gram47_right.bind (run row12077Orientation.signs 9 0x65b976a8b5a8b5a7a6b875a887baa6b9a9b8) = box12077_8_gram55_run0 :=
  box12077_8_gram55_run0_eq

private def box12077_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram55_run0 0 0 8 10 (-56896366629870) false).map Grid.toRows)
private def box12077_8_gram55_left : Option (Grid 12) := box12077_8_gram55_leftRows.map Grid.ofRows
private theorem box12077_8_gram55_left_eq : splitChild? row12077Orientation.signs box12077_8_gram55_run0 0 0 8 10 (-56896366629870) false = box12077_8_gram55_left := by decide +kernel

private def box12077_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram55_run0 0 0 8 10 (-56896366629870) true).map Grid.toRows)
private def box12077_8_gram55_right : Option (Grid 12) := box12077_8_gram55_rightRows.map Grid.ofRows
private theorem box12077_8_gram55_right_eq : splitChild? row12077Orientation.signs box12077_8_gram55_run0 0 0 8 10 (-56896366629870) true = box12077_8_gram55_right := by decide +kernel

private def box12077_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram55_left.bind (run row12077Orientation.signs 32 0xa64161a86198a1b7b1a781a7b1a6b1a4a194617481639172613076a863a872a8a38792b682b687a6b286b2958295a285826591a4726397ba87ba74bab4a9a9b8a6b895b865b8b5a863a8a38787a6))).map Grid.toRows)
private def box12077_8_gram56_run0 : Option (Grid 12) := box12077_8_gram56_run0Rows.map Grid.ofRows
private theorem box12077_8_gram56_run0_eq : (box12077_8_gram55_left.bind (run row12077Orientation.signs 32 0xa64161a86198a1b7b1a781a7b1a6b1a4a194617481639172613076a863a872a8a38792b682b687a6b286b2958295a285826591a4726397ba87ba74bab4a9a9b8a6b895b865b8b5a863a8a38787a6)) = box12077_8_gram56_run0 := by decide +kernel

private def box12077_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram56_run0.bind (run row12077Orientation.signs 7 0xa64161a86198a1b7b1a781a7b1a6))).map Grid.toRows)
private def box12077_8_gram56_run32 : Option (Grid 12) := box12077_8_gram56_run32Rows.map Grid.ofRows
private theorem box12077_8_gram56_run32_eq : (box12077_8_gram56_run0.bind (run row12077Orientation.signs 7 0xa64161a86198a1b7b1a781a7b1a6)) = box12077_8_gram56_run32 := by decide +kernel

private theorem box12077_8_gram56_run : box12077_8_gram55_left.bind (run row12077Orientation.signs 39 0xa64161a86198a1b7b1a781a7b1a6b1a4a194617481639172613076a863a872a8a38792b682b687a6b286b2958295a285826591a4726397ba87ba74bab4a9a9b8a6b895b865b8b5a863a8a38787a6) = box12077_8_gram56_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0xa64161a86198a1b7b1a781a7b1a6b1a4a194617481639172613076a863a872a8a38792b682b687a6b286b2958295a285826591a4726397ba87ba74bab4a9a9b8a6b895b865b8b5a863a8a38787a6 box12077_8_gram56_run0_eq (box12077_8_gram56_run32_eq)

def box12077_8_gram56 : Tree 12 := .close 39 0xa64161a86198a1b7b1a781a7b1a6b1a4a194617481639172613076a863a872a8a38792b682b687a6b286b2958295a285826591a4726397ba87ba74bab4a9a9b8a6b895b865b8b5a863a8a38787a6
private theorem box12077_8_gram56_checked : box12077_8_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram56_run (by decide +kernel)

private def box12077_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram55_right.bind (run row12077Orientation.signs 29 0xb195b16591a461a4b194a1949164a18351838163516363a853a8a3b76174613074bab4a9a9b8a6b865b876a8b5a8b3a863a860a8a38787a6a083))).map Grid.toRows)
private def box12077_8_gram57_run0 : Option (Grid 12) := box12077_8_gram57_run0Rows.map Grid.ofRows
private theorem box12077_8_gram57_run0_eq : (box12077_8_gram55_right.bind (run row12077Orientation.signs 29 0xb195b16591a461a4b194a1949164a18351838163516363a853a8a3b76174613074bab4a9a9b8a6b865b876a8b5a8b3a863a860a8a38787a6a083)) = box12077_8_gram57_run0 := by decide +kernel

private theorem box12077_8_gram57_run : box12077_8_gram55_right.bind (run row12077Orientation.signs 29 0xb195b16591a461a4b194a1949164a18351838163516363a853a8a3b76174613074bab4a9a9b8a6b865b876a8b5a8b3a863a860a8a38787a6a083) = box12077_8_gram57_run0 :=
  box12077_8_gram57_run0_eq

def box12077_8_gram57 : Tree 12 := .close 29 0xb195b16591a461a4b194a1949164a18351838163516363a853a8a3b76174613074bab4a9a9b8a6b865b876a8b5a8b3a863a860a8a38787a6a083
private theorem box12077_8_gram57_checked : box12077_8_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram57_run (by decide +kernel)

def box12077_8_gram55 : Tree 12 := .split 9 0x65b976a8b5a8b5a7a6b875a887baa6b9a9b8 8 10 (-56896366629870) box12077_8_gram56 box12077_8_gram57
private theorem box12077_8_gram55_checked : box12077_8_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram55_run box12077_8_gram55_left_eq box12077_8_gram55_right_eq box12077_8_gram56_checked box12077_8_gram57_checked

def box12077_8_gram47 : Tree 12 := .split 0 0x0 10 11 (-184002584813056) box12077_8_gram48 box12077_8_gram55
private theorem box12077_8_gram47_checked : box12077_8_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram47_run box12077_8_gram47_left_eq box12077_8_gram47_right_eq box12077_8_gram48_checked box12077_8_gram55_checked

private def box12077_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram46_right.bind (run row12077Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12077_8_gram58_run0 : Option (Grid 12) := box12077_8_gram58_run0Rows.map Grid.ofRows
private theorem box12077_8_gram58_run0_eq : (box12077_8_gram46_right.bind (run row12077Orientation.signs 1 0xa083)) = box12077_8_gram58_run0 := by decide +kernel

private theorem box12077_8_gram58_run : box12077_8_gram46_right.bind (run row12077Orientation.signs 1 0xa083) = box12077_8_gram58_run0 :=
  box12077_8_gram58_run0_eq

private def box12077_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram58_run0 0 0 10 11 (-184002584813056) false).map Grid.toRows)
private def box12077_8_gram58_left : Option (Grid 12) := box12077_8_gram58_leftRows.map Grid.ofRows
private theorem box12077_8_gram58_left_eq : splitChild? row12077Orientation.signs box12077_8_gram58_run0 0 0 10 11 (-184002584813056) false = box12077_8_gram58_left := by decide +kernel

private def box12077_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram58_run0 0 0 10 11 (-184002584813056) true).map Grid.toRows)
private def box12077_8_gram58_right : Option (Grid 12) := box12077_8_gram58_rightRows.map Grid.ofRows
private theorem box12077_8_gram58_right_eq : splitChild? row12077Orientation.signs box12077_8_gram58_run0 0 0 10 11 (-184002584813056) true = box12077_8_gram58_right := by decide +kernel

private def box12077_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram58_left.bind (run row12077Orientation.signs 4 0xb5a787a375a887ba))).map Grid.toRows)
private def box12077_8_gram59_run0 : Option (Grid 12) := box12077_8_gram59_run0Rows.map Grid.ofRows
private theorem box12077_8_gram59_run0_eq : (box12077_8_gram58_left.bind (run row12077Orientation.signs 4 0xb5a787a375a887ba)) = box12077_8_gram59_run0 := by decide +kernel

private theorem box12077_8_gram59_run : box12077_8_gram58_left.bind (run row12077Orientation.signs 4 0xb5a787a375a887ba) = box12077_8_gram59_run0 :=
  box12077_8_gram59_run0_eq

private def box12077_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram59_run0 0 0 8 10 (-33786145142018) false).map Grid.toRows)
private def box12077_8_gram59_left : Option (Grid 12) := box12077_8_gram59_leftRows.map Grid.ofRows
private theorem box12077_8_gram59_left_eq : splitChild? row12077Orientation.signs box12077_8_gram59_run0 0 0 8 10 (-33786145142018) false = box12077_8_gram59_left := by decide +kernel

private def box12077_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram59_run0 0 0 8 10 (-33786145142018) true).map Grid.toRows)
private def box12077_8_gram59_right : Option (Grid 12) := box12077_8_gram59_rightRows.map Grid.ofRows
private theorem box12077_8_gram59_right_eq : splitChild? row12077Orientation.signs box12077_8_gram59_run0 0 0 8 10 (-33786145142018) true = box12077_8_gram59_right := by decide +kernel

private def box12077_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram59_left.bind (run row12077Orientation.signs 29 0x97b875a8b3a8a3b787a3b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a8a3b7b3a8a3b7b3a7b3a8a38787a3a38787ba))).map Grid.toRows)
private def box12077_8_gram60_run0 : Option (Grid 12) := box12077_8_gram60_run0Rows.map Grid.ofRows
private theorem box12077_8_gram60_run0_eq : (box12077_8_gram59_left.bind (run row12077Orientation.signs 29 0x97b875a8b3a8a3b787a3b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a8a3b7b3a8a3b7b3a7b3a8a38787a3a38787ba)) = box12077_8_gram60_run0 := by decide +kernel

private theorem box12077_8_gram60_run : box12077_8_gram59_left.bind (run row12077Orientation.signs 29 0x97b875a8b3a8a3b787a3b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a8a3b7b3a8a3b7b3a7b3a8a38787a3a38787ba) = box12077_8_gram60_run0 :=
  box12077_8_gram60_run0_eq

private def box12077_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram60_run0 0 0 10 11 (-195557695556982) false).map Grid.toRows)
private def box12077_8_gram60_left : Option (Grid 12) := box12077_8_gram60_leftRows.map Grid.ofRows
private theorem box12077_8_gram60_left_eq : splitChild? row12077Orientation.signs box12077_8_gram60_run0 0 0 10 11 (-195557695556982) false = box12077_8_gram60_left := by decide +kernel

private def box12077_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram60_run0 0 0 10 11 (-195557695556982) true).map Grid.toRows)
private def box12077_8_gram60_right : Option (Grid 12) := box12077_8_gram60_rightRows.map Grid.ofRows
private theorem box12077_8_gram60_right_eq : splitChild? row12077Orientation.signs box12077_8_gram60_run0 0 0 10 11 (-195557695556982) true = box12077_8_gram60_right := by decide +kernel

private def box12077_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram60_left.bind (run row12077Orientation.signs 12 0x81b7b1a781a7b1a4a194917297ba87bab4a9a9b8a9b77295))).map Grid.toRows)
private def box12077_8_gram61_run0 : Option (Grid 12) := box12077_8_gram61_run0Rows.map Grid.ofRows
private theorem box12077_8_gram61_run0_eq : (box12077_8_gram60_left.bind (run row12077Orientation.signs 12 0x81b7b1a781a7b1a4a194917297ba87bab4a9a9b8a9b77295)) = box12077_8_gram61_run0 := by decide +kernel

private theorem box12077_8_gram61_run : box12077_8_gram60_left.bind (run row12077Orientation.signs 12 0x81b7b1a781a7b1a4a194917297ba87bab4a9a9b8a9b77295) = box12077_8_gram61_run0 :=
  box12077_8_gram61_run0_eq

def box12077_8_gram61 : Tree 12 := .close 12 0x81b7b1a781a7b1a4a194917297ba87bab4a9a9b8a9b77295
private theorem box12077_8_gram61_checked : box12077_8_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram61_run (by decide +kernel)

private def box12077_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram60_right.bind (run row12077Orientation.signs 14 0xb1a7b1a4a1947194b173917297ba74bab4a9a9b8b3a8a9b7a3b77295))).map Grid.toRows)
private def box12077_8_gram62_run0 : Option (Grid 12) := box12077_8_gram62_run0Rows.map Grid.ofRows
private theorem box12077_8_gram62_run0_eq : (box12077_8_gram60_right.bind (run row12077Orientation.signs 14 0xb1a7b1a4a1947194b173917297ba74bab4a9a9b8b3a8a9b7a3b77295)) = box12077_8_gram62_run0 := by decide +kernel

private theorem box12077_8_gram62_run : box12077_8_gram60_right.bind (run row12077Orientation.signs 14 0xb1a7b1a4a1947194b173917297ba74bab4a9a9b8b3a8a9b7a3b77295) = box12077_8_gram62_run0 :=
  box12077_8_gram62_run0_eq

def box12077_8_gram62 : Tree 12 := .close 14 0xb1a7b1a4a1947194b173917297ba74bab4a9a9b8b3a8a9b7a3b77295
private theorem box12077_8_gram62_checked : box12077_8_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram62_run (by decide +kernel)

def box12077_8_gram60 : Tree 12 := .split 29 0x97b875a8b3a8a3b787a3b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a8a3b7b3a8a3b7b3a7b3a8a38787a3a38787ba 10 11 (-195557695556982) box12077_8_gram61 box12077_8_gram62
private theorem box12077_8_gram60_checked : box12077_8_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram59_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram60_run box12077_8_gram60_left_eq box12077_8_gram60_right_eq box12077_8_gram61_checked box12077_8_gram62_checked

private def box12077_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram59_right.bind (run row12077Orientation.signs 27 0x619891b781b7b1a781a761a7b1a4a1949172213097bab4a9a9b8a6b876b83295a985728587baa6b9a9b895b8b5a875a853a887a5a985))).map Grid.toRows)
private def box12077_8_gram63_run0 : Option (Grid 12) := box12077_8_gram63_run0Rows.map Grid.ofRows
private theorem box12077_8_gram63_run0_eq : (box12077_8_gram59_right.bind (run row12077Orientation.signs 27 0x619891b781b7b1a781a761a7b1a4a1949172213097bab4a9a9b8a6b876b83295a985728587baa6b9a9b895b8b5a875a853a887a5a985)) = box12077_8_gram63_run0 := by decide +kernel

private theorem box12077_8_gram63_run : box12077_8_gram59_right.bind (run row12077Orientation.signs 27 0x619891b781b7b1a781a761a7b1a4a1949172213097bab4a9a9b8a6b876b83295a985728587baa6b9a9b895b8b5a875a853a887a5a985) = box12077_8_gram63_run0 :=
  box12077_8_gram63_run0_eq

def box12077_8_gram63 : Tree 12 := .close 27 0x619891b781b7b1a781a761a7b1a4a1949172213097bab4a9a9b8a6b876b83295a985728587baa6b9a9b895b8b5a875a853a887a5a985
private theorem box12077_8_gram63_checked : box12077_8_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram63_run (by decide +kernel)

def box12077_8_gram59 : Tree 12 := .split 4 0xb5a787a375a887ba 8 10 (-33786145142018) box12077_8_gram60 box12077_8_gram63
private theorem box12077_8_gram59_checked : box12077_8_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram59_run box12077_8_gram59_left_eq box12077_8_gram59_right_eq box12077_8_gram60_checked box12077_8_gram63_checked

private def box12077_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram58_right.bind (run row12077Orientation.signs 30 0x21972196729591a461a4a1946174a1838163613097ba74bab4a9a9b876a875a863a860a8a3b7b3a7a986a6b8b3a8a3b787baa6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_8_gram64_run0 : Option (Grid 12) := box12077_8_gram64_run0Rows.map Grid.ofRows
private theorem box12077_8_gram64_run0_eq : (box12077_8_gram58_right.bind (run row12077Orientation.signs 30 0x21972196729591a461a4a1946174a1838163613097ba74bab4a9a9b876a875a863a860a8a3b7b3a7a986a6b8b3a8a3b787baa6b9a9b8b3a8a3b7b3a7)) = box12077_8_gram64_run0 := by decide +kernel

private theorem box12077_8_gram64_run : box12077_8_gram58_right.bind (run row12077Orientation.signs 30 0x21972196729591a461a4a1946174a1838163613097ba74bab4a9a9b876a875a863a860a8a3b7b3a7a986a6b8b3a8a3b787baa6b9a9b8b3a8a3b7b3a7) = box12077_8_gram64_run0 :=
  box12077_8_gram64_run0_eq

def box12077_8_gram64 : Tree 12 := .close 30 0x21972196729591a461a4a1946174a1838163613097ba74bab4a9a9b876a875a863a860a8a3b7b3a7a986a6b8b3a8a3b787baa6b9a9b8b3a8a3b7b3a7
private theorem box12077_8_gram64_checked : box12077_8_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram64_run (by decide +kernel)

def box12077_8_gram58 : Tree 12 := .split 1 0xa083 10 11 (-184002584813056) box12077_8_gram59 box12077_8_gram64
private theorem box12077_8_gram58_checked : box12077_8_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram58_run box12077_8_gram58_left_eq box12077_8_gram58_right_eq box12077_8_gram59_checked box12077_8_gram64_checked

def box12077_8_gram46 : Tree 12 := .split 3 0xa3b7b3a7a3b7 8 10 (-45341255885944) box12077_8_gram47 box12077_8_gram58
private theorem box12077_8_gram46_checked : box12077_8_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram46_run box12077_8_gram46_left_eq box12077_8_gram46_right_eq box12077_8_gram47_checked box12077_8_gram58_checked

private def box12077_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram45_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_8_gram65_run0 : Option (Grid 12) := box12077_8_gram65_run0Rows.map Grid.ofRows
private theorem box12077_8_gram65_run0_eq : (box12077_8_gram45_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_8_gram65_run0 := by decide +kernel

private theorem box12077_8_gram65_run : box12077_8_gram45_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_8_gram65_run0 :=
  box12077_8_gram65_run0_eq

private def box12077_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram65_run0 0 0 8 10 (-45341255885944) false).map Grid.toRows)
private def box12077_8_gram65_left : Option (Grid 12) := box12077_8_gram65_leftRows.map Grid.ofRows
private theorem box12077_8_gram65_left_eq : splitChild? row12077Orientation.signs box12077_8_gram65_run0 0 0 8 10 (-45341255885944) false = box12077_8_gram65_left := by decide +kernel

private def box12077_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram65_run0 0 0 8 10 (-45341255885944) true).map Grid.toRows)
private def box12077_8_gram65_right : Option (Grid 12) := box12077_8_gram65_rightRows.map Grid.ofRows
private theorem box12077_8_gram65_right_eq : splitChild? row12077Orientation.signs box12077_8_gram65_run0 0 0 8 10 (-45341255885944) true = box12077_8_gram65_right := by decide +kernel

private def box12077_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram65_left.bind (run row12077Orientation.signs 10 0x213065b9b5a7326075a860a8a083a37687baa6b8))).map Grid.toRows)
private def box12077_8_gram66_run0 : Option (Grid 12) := box12077_8_gram66_run0Rows.map Grid.ofRows
private theorem box12077_8_gram66_run0_eq : (box12077_8_gram65_left.bind (run row12077Orientation.signs 10 0x213065b9b5a7326075a860a8a083a37687baa6b8)) = box12077_8_gram66_run0 := by decide +kernel

private theorem box12077_8_gram66_run : box12077_8_gram65_left.bind (run row12077Orientation.signs 10 0x213065b9b5a7326075a860a8a083a37687baa6b8) = box12077_8_gram66_run0 :=
  box12077_8_gram66_run0_eq

private def box12077_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram66_run0 0 0 10 11 (-137782141837352) false).map Grid.toRows)
private def box12077_8_gram66_left : Option (Grid 12) := box12077_8_gram66_leftRows.map Grid.ofRows
private theorem box12077_8_gram66_left_eq : splitChild? row12077Orientation.signs box12077_8_gram66_run0 0 0 10 11 (-137782141837352) false = box12077_8_gram66_left := by decide +kernel

private def box12077_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram66_run0 0 0 10 11 (-137782141837352) true).map Grid.toRows)
private def box12077_8_gram66_right : Option (Grid 12) := box12077_8_gram66_rightRows.map Grid.ofRows
private theorem box12077_8_gram66_right_eq : splitChild? row12077Orientation.signs box12077_8_gram66_run0 0 0 10 11 (-137782141837352) true = box12077_8_gram66_right := by decide +kernel

private def box12077_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram66_left.bind (run row12077Orientation.signs 32 0x93212130321093b8b3a8a3b7219792b6b29591a4a1837263816391726130b3a863a872a8a3b7b3a8a38792b682b6b286b2958295a285826597ba87baa9b8a6b895b865b8b5a8))).map Grid.toRows)
private def box12077_8_gram67_run0 : Option (Grid 12) := box12077_8_gram67_run0Rows.map Grid.ofRows
private theorem box12077_8_gram67_run0_eq : (box12077_8_gram66_left.bind (run row12077Orientation.signs 32 0x93212130321093b8b3a8a3b7219792b6b29591a4a1837263816391726130b3a863a872a8a3b7b3a8a38792b682b6b286b2958295a285826597ba87baa9b8a6b895b865b8b5a8)) = box12077_8_gram67_run0 := by decide +kernel

private def box12077_8_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram67_run0.bind (run row12077Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box12077_8_gram67_run32 : Option (Grid 12) := box12077_8_gram67_run32Rows.map Grid.ofRows
private theorem box12077_8_gram67_run32_eq : (box12077_8_gram67_run0.bind (run row12077Orientation.signs 3 0x932121303210)) = box12077_8_gram67_run32 := by decide +kernel

private theorem box12077_8_gram67_run : box12077_8_gram66_left.bind (run row12077Orientation.signs 35 0x93212130321093b8b3a8a3b7219792b6b29591a4a1837263816391726130b3a863a872a8a3b7b3a8a38792b682b6b286b2958295a285826597ba87baa9b8a6b895b865b8b5a8) = box12077_8_gram67_run32 :=
  run_from_eq row12077Orientation.signs 32 3 0x93212130321093b8b3a8a3b7219792b6b29591a4a1837263816391726130b3a863a872a8a3b7b3a8a38792b682b6b286b2958295a285826597ba87baa9b8a6b895b865b8b5a8 box12077_8_gram67_run0_eq (box12077_8_gram67_run32_eq)

def box12077_8_gram67 : Tree 12 := .close 35 0x93212130321093b8b3a8a3b7219792b6b29591a4a1837263816391726130b3a863a872a8a3b7b3a8a38792b682b6b286b2958295a285826597ba87baa9b8a6b895b865b8b5a8
private theorem box12077_8_gram67_checked : box12077_8_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram67_run (by decide +kernel)

private def box12077_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram66_right.bind (run row12077Orientation.signs 32 0x51ba51b951b8b1a8b1a781a7b1a6b1a491a4a19461749172613097ba76a863a872a860a8a38792b682b672b6a986b586b286a286b2958295a68587ba74bab4a9a9b8a6b895b865b8b5a8b5a7))).map Grid.toRows)
private def box12077_8_gram68_run0 : Option (Grid 12) := box12077_8_gram68_run0Rows.map Grid.ofRows
private theorem box12077_8_gram68_run0_eq : (box12077_8_gram66_right.bind (run row12077Orientation.signs 32 0x51ba51b951b8b1a8b1a781a7b1a6b1a491a4a19461749172613097ba76a863a872a860a8a38792b682b672b6a986b586b286a286b2958295a68587ba74bab4a9a9b8a6b895b865b8b5a8b5a7)) = box12077_8_gram68_run0 := by decide +kernel

private def box12077_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram68_run0.bind (run row12077Orientation.signs 6 0x51ba51b951b8b1a8b1a781a7))).map Grid.toRows)
private def box12077_8_gram68_run32 : Option (Grid 12) := box12077_8_gram68_run32Rows.map Grid.ofRows
private theorem box12077_8_gram68_run32_eq : (box12077_8_gram68_run0.bind (run row12077Orientation.signs 6 0x51ba51b951b8b1a8b1a781a7)) = box12077_8_gram68_run32 := by decide +kernel

private theorem box12077_8_gram68_run : box12077_8_gram66_right.bind (run row12077Orientation.signs 38 0x51ba51b951b8b1a8b1a781a7b1a6b1a491a4a19461749172613097ba76a863a872a860a8a38792b682b672b6a986b586b286a286b2958295a68587ba74bab4a9a9b8a6b895b865b8b5a8b5a7) = box12077_8_gram68_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0x51ba51b951b8b1a8b1a781a7b1a6b1a491a4a19461749172613097ba76a863a872a860a8a38792b682b672b6a986b586b286a286b2958295a68587ba74bab4a9a9b8a6b895b865b8b5a8b5a7 box12077_8_gram68_run0_eq (box12077_8_gram68_run32_eq)

def box12077_8_gram68 : Tree 12 := .close 38 0x51ba51b951b8b1a8b1a781a7b1a6b1a491a4a19461749172613097ba76a863a872a860a8a38792b682b672b6a986b586b286a286b2958295a68587ba74bab4a9a9b8a6b895b865b8b5a8b5a7
private theorem box12077_8_gram68_checked : box12077_8_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram68_run (by decide +kernel)

def box12077_8_gram66 : Tree 12 := .split 10 0x213065b9b5a7326075a860a8a083a37687baa6b8 10 11 (-137782141837352) box12077_8_gram67 box12077_8_gram68
private theorem box12077_8_gram66_checked : box12077_8_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram66_run box12077_8_gram66_left_eq box12077_8_gram66_right_eq box12077_8_gram67_checked box12077_8_gram68_checked

private def box12077_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram65_right.bind (run row12077Orientation.signs 32 0x40a640a560a4a094a0635092603240313260431063a8a3b790b643a6b09590a44031b3a863a8a3b790b643a6b0855062b3a8a3b765b8b3a8a3b7b5a765b975a854a8b3a860a8b5a7a38787a684a687baa9b8a6b8a0b875a8a085a083))).map Grid.toRows)
private def box12077_8_gram69_run0 : Option (Grid 12) := box12077_8_gram69_run0Rows.map Grid.ofRows
private theorem box12077_8_gram69_run0_eq : (box12077_8_gram65_right.bind (run row12077Orientation.signs 32 0x40a640a560a4a094a0635092603240313260431063a8a3b790b643a6b09590a44031b3a863a8a3b790b643a6b0855062b3a8a3b765b8b3a8a3b7b5a765b975a854a8b3a860a8b5a7a38787a684a687baa9b8a6b8a0b875a8a085a083)) = box12077_8_gram69_run0 := by decide +kernel

private def box12077_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram69_run0.bind (run row12077Orientation.signs 14 0x40a640a560a4a094a0635092603240313260431063a8a3b790b643a6))).map Grid.toRows)
private def box12077_8_gram69_run32 : Option (Grid 12) := box12077_8_gram69_run32Rows.map Grid.ofRows
private theorem box12077_8_gram69_run32_eq : (box12077_8_gram69_run0.bind (run row12077Orientation.signs 14 0x40a640a560a4a094a0635092603240313260431063a8a3b790b643a6)) = box12077_8_gram69_run32 := by decide +kernel

private theorem box12077_8_gram69_run : box12077_8_gram65_right.bind (run row12077Orientation.signs 46 0x40a640a560a4a094a0635092603240313260431063a8a3b790b643a6b09590a44031b3a863a8a3b790b643a6b0855062b3a8a3b765b8b3a8a3b7b5a765b975a854a8b3a860a8b5a7a38787a684a687baa9b8a6b8a0b875a8a085a083) = box12077_8_gram69_run32 :=
  run_from_eq row12077Orientation.signs 32 14 0x40a640a560a4a094a0635092603240313260431063a8a3b790b643a6b09590a44031b3a863a8a3b790b643a6b0855062b3a8a3b765b8b3a8a3b7b5a765b975a854a8b3a860a8b5a7a38787a684a687baa9b8a6b8a0b875a8a085a083 box12077_8_gram69_run0_eq (box12077_8_gram69_run32_eq)

def box12077_8_gram69 : Tree 12 := .close 46 0x40a640a560a4a094a0635092603240313260431063a8a3b790b643a6b09590a44031b3a863a8a3b790b643a6b0855062b3a8a3b765b8b3a8a3b7b5a765b975a854a8b3a860a8b5a7a38787a684a687baa9b8a6b8a0b875a8a085a083
private theorem box12077_8_gram69_checked : box12077_8_gram69.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram69_run (by decide +kernel)

def box12077_8_gram65 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-45341255885944) box12077_8_gram66 box12077_8_gram69
private theorem box12077_8_gram65_checked : box12077_8_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram65_run box12077_8_gram65_left_eq box12077_8_gram65_right_eq box12077_8_gram66_checked box12077_8_gram69_checked

def box12077_8_gram45 : Tree 12 := .split 1 0xa085 10 11 (-160892363325204) box12077_8_gram46 box12077_8_gram65
theorem box12077_8_gram45_checked : box12077_8_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram45_run box12077_8_gram45_left_eq box12077_8_gram45_right_eq box12077_8_gram46_checked box12077_8_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
