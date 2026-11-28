module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_14_gram392_run : box36653_14_gram391_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram391_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram391_left

private def box36653_14_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram391_left 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram392_left : Option (Grid 11) := box36653_14_gram392_leftRows.map Grid.ofRows
private theorem box36653_14_gram392_left_eq : splitChild? row36653Orientation.signs box36653_14_gram391_left 0 0 5 8 (-52726045636846) false = box36653_14_gram392_left := by decide +kernel

private def box36653_14_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram391_left 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram392_right : Option (Grid 11) := box36653_14_gram392_rightRows.map Grid.ofRows
private theorem box36653_14_gram392_right_eq : splitChild? row36653Orientation.signs box36653_14_gram391_left 0 0 5 8 (-52726045636846) true = box36653_14_gram392_right := by decide +kernel

private theorem box36653_14_gram393_run : box36653_14_gram392_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram392_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram392_left

private def box36653_14_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram392_left 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram393_left : Option (Grid 11) := box36653_14_gram393_leftRows.map Grid.ofRows
private theorem box36653_14_gram393_left_eq : splitChild? row36653Orientation.signs box36653_14_gram392_left 0 0 0 5 (176009099206376) false = box36653_14_gram393_left := by decide +kernel

private def box36653_14_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram392_left 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram393_right : Option (Grid 11) := box36653_14_gram393_rightRows.map Grid.ofRows
private theorem box36653_14_gram393_right_eq : splitChild? row36653Orientation.signs box36653_14_gram392_left 0 0 0 5 (176009099206376) true = box36653_14_gram393_right := by decide +kernel

private def box36653_14_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram393_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150))).map Grid.toRows)
private def box36653_14_gram394_run0 : Option (Grid 11) := box36653_14_gram394_run0Rows.map Grid.ofRows
private theorem box36653_14_gram394_run0_eq : (box36653_14_gram393_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150)) = box36653_14_gram394_run0 := by decide +kernel

private theorem box36653_14_gram394_run : box36653_14_gram393_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150) = box36653_14_gram394_run0 :=
  box36653_14_gram394_run0_eq

private def box36653_14_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram394_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram394_left : Option (Grid 11) := box36653_14_gram394_leftRows.map Grid.ofRows
private theorem box36653_14_gram394_left_eq : splitChild? row36653Orientation.signs box36653_14_gram394_run0 0 0 0 8 (28069434922940) false = box36653_14_gram394_left := by decide +kernel

private def box36653_14_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram394_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram394_right : Option (Grid 11) := box36653_14_gram394_rightRows.map Grid.ofRows
private theorem box36653_14_gram394_right_eq : splitChild? row36653Orientation.signs box36653_14_gram394_run0 0 0 0 8 (28069434922940) true = box36653_14_gram394_right := by decide +kernel

private def box36653_14_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram394_left.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a0a6805480a685653260324051548053103210a085405154803180))).map Grid.toRows)
private def box36653_14_gram395_run0 : Option (Grid 11) := box36653_14_gram395_run0Rows.map Grid.ofRows
private theorem box36653_14_gram395_run0_eq : (box36653_14_gram394_left.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a0a6805480a685653260324051548053103210a085405154803180)) = box36653_14_gram395_run0 := by decide +kernel

private def box36653_14_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram395_run0.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a0a6805480a68565326032))).map Grid.toRows)
private def box36653_14_gram395_run8 : Option (Grid 11) := box36653_14_gram395_run8Rows.map Grid.ofRows
private theorem box36653_14_gram395_run8_eq : (box36653_14_gram395_run0.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a0a6805480a68565326032)) = box36653_14_gram395_run8 := by decide +kernel

private def box36653_14_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram395_run8.bind (run row36653Orientation.signs 4 0x5041542042864086))).map Grid.toRows)
private def box36653_14_gram395_run16 : Option (Grid 11) := box36653_14_gram395_run16Rows.map Grid.ofRows
private theorem box36653_14_gram395_run16_eq : (box36653_14_gram395_run8.bind (run row36653Orientation.signs 4 0x5041542042864086)) = box36653_14_gram395_run16 := by decide +kernel

private theorem box36653_14_gram395_run : box36653_14_gram394_left.bind (run row36653Orientation.signs 20 0x50415420428640866084405164a0a6805480a685653260324051548053103210a085405154803180) = box36653_14_gram395_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x50415420428640866084405164a0a6805480a685653260324051548053103210a085405154803180 box36653_14_gram395_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x50415420428640866084405164a0a6805480a68565326032 box36653_14_gram395_run8_eq (box36653_14_gram395_run16_eq))

def box36653_14_gram395 : Tree 11 := .close 20 0x50415420428640866084405164a0a6805480a685653260324051548053103210a085405154803180
private theorem box36653_14_gram395_checked : box36653_14_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram394_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram395_run (by decide +kernel)

private def box36653_14_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram394_right.bind (run row36653Orientation.signs 4 0x6032321031808150))).map Grid.toRows)
private def box36653_14_gram396_run0 : Option (Grid 11) := box36653_14_gram396_run0Rows.map Grid.ofRows
private theorem box36653_14_gram396_run0_eq : (box36653_14_gram394_right.bind (run row36653Orientation.signs 4 0x6032321031808150)) = box36653_14_gram396_run0 := by decide +kernel

private theorem box36653_14_gram396_run : box36653_14_gram394_right.bind (run row36653Orientation.signs 4 0x6032321031808150) = box36653_14_gram396_run0 :=
  box36653_14_gram396_run0_eq

private def box36653_14_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram396_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram396_left : Option (Grid 11) := box36653_14_gram396_leftRows.map Grid.ofRows
private theorem box36653_14_gram396_left_eq : splitChild? row36653Orientation.signs box36653_14_gram396_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram396_left := by decide +kernel

private def box36653_14_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram396_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram396_right : Option (Grid 11) := box36653_14_gram396_rightRows.map Grid.ofRows
private theorem box36653_14_gram396_right_eq : splitChild? row36653Orientation.signs box36653_14_gram396_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram396_right := by decide +kernel

private def box36653_14_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram396_left.bind (run row36653Orientation.signs 8 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a3656532612053a8a365653253a86085a365653253a8a365a680a685a0856582538082508150))).map Grid.toRows)
private def box36653_14_gram397_run0 : Option (Grid 11) := box36653_14_gram397_run0Rows.map Grid.ofRows
private theorem box36653_14_gram397_run0_eq : (box36653_14_gram396_left.bind (run row36653Orientation.signs 8 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a3656532612053a8a365653253a86085a365653253a8a365a680a685a0856582538082508150)) = box36653_14_gram397_run0 := by decide +kernel

private def box36653_14_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram397_run0.bind (run row36653Orientation.signs 8 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a3656532612053a8a365653253a86085a365653253a8))).map Grid.toRows)
private def box36653_14_gram397_run8 : Option (Grid 11) := box36653_14_gram397_run8Rows.map Grid.ofRows
private theorem box36653_14_gram397_run8_eq : (box36653_14_gram397_run0.bind (run row36653Orientation.signs 8 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a3656532612053a8a365653253a86085a365653253a8)) = box36653_14_gram397_run8 := by decide +kernel

private def box36653_14_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram397_run8.bind (run row36653Orientation.signs 8 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a36565326120))).map Grid.toRows)
private def box36653_14_gram397_run16 : Option (Grid 11) := box36653_14_gram397_run16Rows.map Grid.ofRows
private theorem box36653_14_gram397_run16_eq : (box36653_14_gram397_run8.bind (run row36653Orientation.signs 8 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a36565326120)) = box36653_14_gram397_run16 := by decide +kernel

private def box36653_14_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram397_run16.bind (run row36653Orientation.signs 8 0x618464a0a685a083653253a8a385a365653253a8))).map Grid.toRows)
private def box36653_14_gram397_run24 : Option (Grid 11) := box36653_14_gram397_run24Rows.map Grid.ofRows
private theorem box36653_14_gram397_run24_eq : (box36653_14_gram397_run16.bind (run row36653Orientation.signs 8 0x618464a0a685a083653253a8a385a365653253a8)) = box36653_14_gram397_run24 := by decide +kernel

private def box36653_14_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram397_run24.bind (run row36653Orientation.signs 2 0x618464a0))).map Grid.toRows)
private def box36653_14_gram397_run32 : Option (Grid 11) := box36653_14_gram397_run32Rows.map Grid.ofRows
private theorem box36653_14_gram397_run32_eq : (box36653_14_gram397_run24.bind (run row36653Orientation.signs 2 0x618464a0)) = box36653_14_gram397_run32 := by decide +kernel

private theorem box36653_14_gram397_run : box36653_14_gram396_left.bind (run row36653Orientation.signs 34 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a3656532612053a8a365653253a86085a365653253a8a365a680a685a0856582538082508150) = box36653_14_gram397_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a3656532612053a8a365653253a86085a365653253a8a365a680a685a0856582538082508150 box36653_14_gram397_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a3656532612053a8a365653253a86085a365653253a8 box36653_14_gram397_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a36565326120 box36653_14_gram397_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x618464a0a685a083653253a8a385a365653253a8 box36653_14_gram397_run24_eq (box36653_14_gram397_run32_eq))))

private def box36653_14_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram397_run32 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram397_left : Option (Grid 11) := box36653_14_gram397_leftRows.map Grid.ofRows
private theorem box36653_14_gram397_left_eq : splitChild? row36653Orientation.signs box36653_14_gram397_run32 0 0 0 5 (163680793849423) false = box36653_14_gram397_left := by decide +kernel

private def box36653_14_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram397_run32 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram397_right : Option (Grid 11) := box36653_14_gram397_rightRows.map Grid.ofRows
private theorem box36653_14_gram397_right_eq : splitChild? row36653Orientation.signs box36653_14_gram397_run32 0 0 0 5 (163680793849423) true = box36653_14_gram397_right := by decide +kernel

private def box36653_14_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram397_left.bind (run row36653Orientation.signs 8 0x504254614251405164a0541054a640a64286a68561846532613240813250815031502150))).map Grid.toRows)
private def box36653_14_gram398_run0 : Option (Grid 11) := box36653_14_gram398_run0Rows.map Grid.ofRows
private theorem box36653_14_gram398_run0_eq : (box36653_14_gram397_left.bind (run row36653Orientation.signs 8 0x504254614251405164a0541054a640a64286a68561846532613240813250815031502150)) = box36653_14_gram398_run0 := by decide +kernel

private def box36653_14_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram398_run0.bind (run row36653Orientation.signs 8 0x504254614251405164a0541054a640a64286a685))).map Grid.toRows)
private def box36653_14_gram398_run8 : Option (Grid 11) := box36653_14_gram398_run8Rows.map Grid.ofRows
private theorem box36653_14_gram398_run8_eq : (box36653_14_gram398_run0.bind (run row36653Orientation.signs 8 0x504254614251405164a0541054a640a64286a685)) = box36653_14_gram398_run8 := by decide +kernel

private def box36653_14_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram398_run8.bind (run row36653Orientation.signs 2 0x50425461))).map Grid.toRows)
private def box36653_14_gram398_run16 : Option (Grid 11) := box36653_14_gram398_run16Rows.map Grid.ofRows
private theorem box36653_14_gram398_run16_eq : (box36653_14_gram398_run8.bind (run row36653Orientation.signs 2 0x50425461)) = box36653_14_gram398_run16 := by decide +kernel

private theorem box36653_14_gram398_run : box36653_14_gram397_left.bind (run row36653Orientation.signs 18 0x504254614251405164a0541054a640a64286a68561846532613240813250815031502150) = box36653_14_gram398_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x504254614251405164a0541054a640a64286a68561846532613240813250815031502150 box36653_14_gram398_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x504254614251405164a0541054a640a64286a685 box36653_14_gram398_run8_eq (box36653_14_gram398_run16_eq))

def box36653_14_gram398 : Tree 11 := .close 18 0x504254614251405164a0541054a640a64286a68561846532613240813250815031502150
private theorem box36653_14_gram398_checked : box36653_14_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram397_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram398_run (by decide +kernel)

private def box36653_14_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram397_right.bind (run row36653Orientation.signs 8 0x618481626152653232616120321060a4618431626052408181502150))).map Grid.toRows)
private def box36653_14_gram399_run0 : Option (Grid 11) := box36653_14_gram399_run0Rows.map Grid.ofRows
private theorem box36653_14_gram399_run0_eq : (box36653_14_gram397_right.bind (run row36653Orientation.signs 8 0x618481626152653232616120321060a4618431626052408181502150)) = box36653_14_gram399_run0 := by decide +kernel

private def box36653_14_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram399_run0.bind (run row36653Orientation.signs 6 0x618481626152653232616120))).map Grid.toRows)
private def box36653_14_gram399_run8 : Option (Grid 11) := box36653_14_gram399_run8Rows.map Grid.ofRows
private theorem box36653_14_gram399_run8_eq : (box36653_14_gram399_run0.bind (run row36653Orientation.signs 6 0x618481626152653232616120)) = box36653_14_gram399_run8 := by decide +kernel

private theorem box36653_14_gram399_run : box36653_14_gram397_right.bind (run row36653Orientation.signs 14 0x618481626152653232616120321060a4618431626052408181502150) = box36653_14_gram399_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x618481626152653232616120321060a4618431626052408181502150 box36653_14_gram399_run0_eq (box36653_14_gram399_run8_eq)

def box36653_14_gram399 : Tree 11 := .close 14 0x618481626152653232616120321060a4618431626052408181502150
private theorem box36653_14_gram399_checked : box36653_14_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram397_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram399_run (by decide +kernel)

def box36653_14_gram397 : Tree 11 := .split 34 0x618464a0a685a083653253a8a385a365653253a8a685a365653253a8a685a3656532612053a8a365653253a86085a365653253a8a365a680a685a0856582538082508150 0 5 (163680793849423) box36653_14_gram398 box36653_14_gram399
private theorem box36653_14_gram397_checked : box36653_14_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram396_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram397_run box36653_14_gram397_left_eq box36653_14_gram397_right_eq box36653_14_gram398_checked box36653_14_gram399_checked

private def box36653_14_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram396_right.bind (run row36653Orientation.signs 8 0x4210428640866084605240516480652064205420421042866084405164a05480a685a0856582405154808250))).map Grid.toRows)
private def box36653_14_gram400_run0 : Option (Grid 11) := box36653_14_gram400_run0Rows.map Grid.ofRows
private theorem box36653_14_gram400_run0_eq : (box36653_14_gram396_right.bind (run row36653Orientation.signs 8 0x4210428640866084605240516480652064205420421042866084405164a05480a685a0856582405154808250)) = box36653_14_gram400_run0 := by decide +kernel

private def box36653_14_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram400_run0.bind (run row36653Orientation.signs 8 0x42104286408660846052405164806520642054204210428660844051))).map Grid.toRows)
private def box36653_14_gram400_run8 : Option (Grid 11) := box36653_14_gram400_run8Rows.map Grid.ofRows
private theorem box36653_14_gram400_run8_eq : (box36653_14_gram400_run0.bind (run row36653Orientation.signs 8 0x42104286408660846052405164806520642054204210428660844051)) = box36653_14_gram400_run8 := by decide +kernel

private def box36653_14_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram400_run8.bind (run row36653Orientation.signs 6 0x421042864086608460524051))).map Grid.toRows)
private def box36653_14_gram400_run16 : Option (Grid 11) := box36653_14_gram400_run16Rows.map Grid.ofRows
private theorem box36653_14_gram400_run16_eq : (box36653_14_gram400_run8.bind (run row36653Orientation.signs 6 0x421042864086608460524051)) = box36653_14_gram400_run16 := by decide +kernel

private theorem box36653_14_gram400_run : box36653_14_gram396_right.bind (run row36653Orientation.signs 22 0x4210428640866084605240516480652064205420421042866084405164a05480a685a0856582405154808250) = box36653_14_gram400_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4210428640866084605240516480652064205420421042866084405164a05480a685a0856582405154808250 box36653_14_gram400_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x42104286408660846052405164806520642054204210428660844051 box36653_14_gram400_run8_eq (box36653_14_gram400_run16_eq))

def box36653_14_gram400 : Tree 11 := .close 22 0x4210428640866084605240516480652064205420421042866084405164a05480a685a0856582405154808250
private theorem box36653_14_gram400_checked : box36653_14_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram396_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram400_run (by decide +kernel)

def box36653_14_gram396 : Tree 11 := .split 4 0x6032321031808150 5 8 (-77382656350752) box36653_14_gram397 box36653_14_gram400
private theorem box36653_14_gram396_checked : box36653_14_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram394_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram396_run box36653_14_gram396_left_eq box36653_14_gram396_right_eq box36653_14_gram397_checked box36653_14_gram400_checked

def box36653_14_gram394 : Tree 11 := .split 7 0xa0525310a2853180825081502150 0 8 (28069434922940) box36653_14_gram395 box36653_14_gram396
private theorem box36653_14_gram394_checked : box36653_14_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram393_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram394_run box36653_14_gram394_left_eq box36653_14_gram394_right_eq box36653_14_gram395_checked box36653_14_gram396_checked

private def box36653_14_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram393_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram401_run0 : Option (Grid 11) := box36653_14_gram401_run0Rows.map Grid.ofRows
private theorem box36653_14_gram401_run0_eq : (box36653_14_gram393_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram401_run0 := by decide +kernel

private theorem box36653_14_gram401_run : box36653_14_gram393_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram401_run0 :=
  box36653_14_gram401_run0_eq

private def box36653_14_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram401_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram401_left : Option (Grid 11) := box36653_14_gram401_leftRows.map Grid.ofRows
private theorem box36653_14_gram401_left_eq : splitChild? row36653Orientation.signs box36653_14_gram401_run0 0 0 0 8 (28069434922940) false = box36653_14_gram401_left := by decide +kernel

private def box36653_14_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram401_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram401_right : Option (Grid 11) := box36653_14_gram401_rightRows.map Grid.ofRows
private theorem box36653_14_gram401_right_eq : splitChild? row36653Orientation.signs box36653_14_gram401_run0 0 0 0 8 (28069434922940) true = box36653_14_gram401_right := by decide +kernel

private def box36653_14_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram401_left.bind (run row36653Orientation.signs 7 0x60526520a0526120a28560838250))).map Grid.toRows)
private def box36653_14_gram402_run0 : Option (Grid 11) := box36653_14_gram402_run0Rows.map Grid.ofRows
private theorem box36653_14_gram402_run0_eq : (box36653_14_gram401_left.bind (run row36653Orientation.signs 7 0x60526520a0526120a28560838250)) = box36653_14_gram402_run0 := by decide +kernel

private theorem box36653_14_gram402_run : box36653_14_gram401_left.bind (run row36653Orientation.signs 7 0x60526520a0526120a28560838250) = box36653_14_gram402_run0 :=
  box36653_14_gram402_run0_eq

private def box36653_14_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram402_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram402_left : Option (Grid 11) := box36653_14_gram402_leftRows.map Grid.ofRows
private theorem box36653_14_gram402_left_eq : splitChild? row36653Orientation.signs box36653_14_gram402_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram402_left := by decide +kernel

private def box36653_14_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram402_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram402_right : Option (Grid 11) := box36653_14_gram402_rightRows.map Grid.ofRows
private theorem box36653_14_gram402_right_eq : splitChild? row36653Orientation.signs box36653_14_gram402_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram402_right := by decide +kernel

private def box36653_14_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram402_left.bind (run row36653Orientation.signs 4 0x64a0a680a685a085))).map Grid.toRows)
private def box36653_14_gram403_run0 : Option (Grid 11) := box36653_14_gram403_run0Rows.map Grid.ofRows
private theorem box36653_14_gram403_run0_eq : (box36653_14_gram402_left.bind (run row36653Orientation.signs 4 0x64a0a680a685a085)) = box36653_14_gram403_run0 := by decide +kernel

private theorem box36653_14_gram403_run : box36653_14_gram402_left.bind (run row36653Orientation.signs 4 0x64a0a680a685a085) = box36653_14_gram403_run0 :=
  box36653_14_gram403_run0_eq

private def box36653_14_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram403_run0 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram403_left : Option (Grid 11) := box36653_14_gram403_leftRows.map Grid.ofRows
private theorem box36653_14_gram403_left_eq : splitChild? row36653Orientation.signs box36653_14_gram403_run0 0 0 0 5 (188337404563329) false = box36653_14_gram403_left := by decide +kernel

private def box36653_14_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram403_run0 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram403_right : Option (Grid 11) := box36653_14_gram403_rightRows.map Grid.ofRows
private theorem box36653_14_gram403_right_eq : splitChild? row36653Orientation.signs box36653_14_gram403_run0 0 0 0 5 (188337404563329) true = box36653_14_gram403_right := by decide +kernel

private def box36653_14_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram403_left.bind (run row36653Orientation.signs 8 0x6321321061846132328031808250815061502150))).map Grid.toRows)
private def box36653_14_gram404_run0 : Option (Grid 11) := box36653_14_gram404_run0Rows.map Grid.ofRows
private theorem box36653_14_gram404_run0_eq : (box36653_14_gram403_left.bind (run row36653Orientation.signs 8 0x6321321061846132328031808250815061502150)) = box36653_14_gram404_run0 := by decide +kernel

private def box36653_14_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram404_run0.bind (run row36653Orientation.signs 2 0x63213210))).map Grid.toRows)
private def box36653_14_gram404_run8 : Option (Grid 11) := box36653_14_gram404_run8Rows.map Grid.ofRows
private theorem box36653_14_gram404_run8_eq : (box36653_14_gram404_run0.bind (run row36653Orientation.signs 2 0x63213210)) = box36653_14_gram404_run8 := by decide +kernel

private theorem box36653_14_gram404_run : box36653_14_gram403_left.bind (run row36653Orientation.signs 10 0x6321321061846132328031808250815061502150) = box36653_14_gram404_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6321321061846132328031808250815061502150 box36653_14_gram404_run0_eq (box36653_14_gram404_run8_eq)

def box36653_14_gram404 : Tree 11 := .close 10 0x6321321061846132328031808250815061502150
private theorem box36653_14_gram404_checked : box36653_14_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram403_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram404_run (by decide +kernel)

private def box36653_14_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram403_right.bind (run row36653Orientation.signs 8 0x603232616051652061203210618460523180815021506520))).map Grid.toRows)
private def box36653_14_gram405_run0 : Option (Grid 11) := box36653_14_gram405_run0Rows.map Grid.ofRows
private theorem box36653_14_gram405_run0_eq : (box36653_14_gram403_right.bind (run row36653Orientation.signs 8 0x603232616051652061203210618460523180815021506520)) = box36653_14_gram405_run0 := by decide +kernel

private def box36653_14_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram405_run0.bind (run row36653Orientation.signs 4 0x6032326160516520))).map Grid.toRows)
private def box36653_14_gram405_run8 : Option (Grid 11) := box36653_14_gram405_run8Rows.map Grid.ofRows
private theorem box36653_14_gram405_run8_eq : (box36653_14_gram405_run0.bind (run row36653Orientation.signs 4 0x6032326160516520)) = box36653_14_gram405_run8 := by decide +kernel

private theorem box36653_14_gram405_run : box36653_14_gram403_right.bind (run row36653Orientation.signs 12 0x603232616051652061203210618460523180815021506520) = box36653_14_gram405_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x603232616051652061203210618460523180815021506520 box36653_14_gram405_run0_eq (box36653_14_gram405_run8_eq)

def box36653_14_gram405 : Tree 11 := .close 12 0x603232616051652061203210618460523180815021506520
private theorem box36653_14_gram405_checked : box36653_14_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram403_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram405_run (by decide +kernel)

def box36653_14_gram403 : Tree 11 := .split 4 0x64a0a680a685a085 0 5 (188337404563329) box36653_14_gram404 box36653_14_gram405
private theorem box36653_14_gram403_checked : box36653_14_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram402_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram403_run box36653_14_gram403_left_eq box36653_14_gram403_right_eq box36653_14_gram404_checked box36653_14_gram405_checked

private def box36653_14_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram402_right.bind (run row36653Orientation.signs 8 0x5410408660846052405164a054806520a685a0856085405165805480))).map Grid.toRows)
private def box36653_14_gram406_run0 : Option (Grid 11) := box36653_14_gram406_run0Rows.map Grid.ofRows
private theorem box36653_14_gram406_run0_eq : (box36653_14_gram402_right.bind (run row36653Orientation.signs 8 0x5410408660846052405164a054806520a685a0856085405165805480)) = box36653_14_gram406_run0 := by decide +kernel

private def box36653_14_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram406_run0.bind (run row36653Orientation.signs 6 0x5410408660846052405164a0))).map Grid.toRows)
private def box36653_14_gram406_run8 : Option (Grid 11) := box36653_14_gram406_run8Rows.map Grid.ofRows
private theorem box36653_14_gram406_run8_eq : (box36653_14_gram406_run0.bind (run row36653Orientation.signs 6 0x5410408660846052405164a0)) = box36653_14_gram406_run8 := by decide +kernel

private theorem box36653_14_gram406_run : box36653_14_gram402_right.bind (run row36653Orientation.signs 14 0x5410408660846052405164a054806520a685a0856085405165805480) = box36653_14_gram406_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x5410408660846052405164a054806520a685a0856085405165805480 box36653_14_gram406_run0_eq (box36653_14_gram406_run8_eq)

def box36653_14_gram406 : Tree 11 := .close 14 0x5410408660846052405164a054806520a685a0856085405165805480
private theorem box36653_14_gram406_checked : box36653_14_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram402_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram406_run (by decide +kernel)

def box36653_14_gram402 : Tree 11 := .split 7 0x60526520a0526120a28560838250 5 8 (-77382656350752) box36653_14_gram403 box36653_14_gram406
private theorem box36653_14_gram402_checked : box36653_14_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram401_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram402_run box36653_14_gram402_left_eq box36653_14_gram402_right_eq box36653_14_gram403_checked box36653_14_gram406_checked

private def box36653_14_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram401_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_14_gram407_run0 : Option (Grid 11) := box36653_14_gram407_run0Rows.map Grid.ofRows
private theorem box36653_14_gram407_run0_eq : (box36653_14_gram401_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_14_gram407_run0 := by decide +kernel

private theorem box36653_14_gram407_run : box36653_14_gram401_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_14_gram407_run0 :=
  box36653_14_gram407_run0_eq

private def box36653_14_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram407_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram407_left : Option (Grid 11) := box36653_14_gram407_leftRows.map Grid.ofRows
private theorem box36653_14_gram407_left_eq : splitChild? row36653Orientation.signs box36653_14_gram407_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram407_left := by decide +kernel

private def box36653_14_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram407_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram407_right : Option (Grid 11) := box36653_14_gram407_rightRows.map Grid.ofRows
private theorem box36653_14_gram407_right_eq : splitChild? row36653Orientation.signs box36653_14_gram407_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram407_right := by decide +kernel

private def box36653_14_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram407_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_14_gram408_run0 : Option (Grid 11) := box36653_14_gram408_run0Rows.map Grid.ofRows
private theorem box36653_14_gram408_run0_eq : (box36653_14_gram407_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_14_gram408_run0 := by decide +kernel

private theorem box36653_14_gram408_run : box36653_14_gram407_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_14_gram408_run0 :=
  box36653_14_gram408_run0_eq

private def box36653_14_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram408_run0 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram408_left : Option (Grid 11) := box36653_14_gram408_leftRows.map Grid.ofRows
private theorem box36653_14_gram408_left_eq : splitChild? row36653Orientation.signs box36653_14_gram408_run0 0 0 0 5 (188337404563329) false = box36653_14_gram408_left := by decide +kernel

private def box36653_14_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram408_run0 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram408_right : Option (Grid 11) := box36653_14_gram408_rightRows.map Grid.ofRows
private theorem box36653_14_gram408_right_eq : splitChild? row36653Orientation.signs box36653_14_gram408_run0 0 0 0 5 (188337404563329) true = box36653_14_gram408_right := by decide +kernel

private def box36653_14_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram408_left.bind (run row36653Orientation.signs 8 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a461846052653264a053103210a685a085658260324081538031808250815021505310))).map Grid.toRows)
private def box36653_14_gram409_run0 : Option (Grid 11) := box36653_14_gram409_run0Rows.map Grid.ofRows
private theorem box36653_14_gram409_run0_eq : (box36653_14_gram408_left.bind (run row36653Orientation.signs 8 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a461846052653264a053103210a685a085658260324081538031808250815021505310)) = box36653_14_gram409_run0 := by decide +kernel

private def box36653_14_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram409_run0.bind (run row36653Orientation.signs 8 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a461846052653264a053103210a685a0856582))).map Grid.toRows)
private def box36653_14_gram409_run8 : Option (Grid 11) := box36653_14_gram409_run8Rows.map Grid.ofRows
private theorem box36653_14_gram409_run8_eq : (box36653_14_gram409_run0.bind (run row36653Orientation.signs 8 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a461846052653264a053103210a685a0856582)) = box36653_14_gram409_run8 := by decide +kernel

private def box36653_14_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram409_run8.bind (run row36653Orientation.signs 8 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a46184))).map Grid.toRows)
private def box36653_14_gram409_run16 : Option (Grid 11) := box36653_14_gram409_run16Rows.map Grid.ofRows
private theorem box36653_14_gram409_run16_eq : (box36653_14_gram409_run8.bind (run row36653Orientation.signs 8 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a46184)) = box36653_14_gram409_run16 := by decide +kernel

private def box36653_14_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram409_run16.bind (run row36653Orientation.signs 8 0x605265326032326163216120321061843162615260526532))).map Grid.toRows)
private def box36653_14_gram409_run24 : Option (Grid 11) := box36653_14_gram409_run24Rows.map Grid.ofRows
private theorem box36653_14_gram409_run24_eq : (box36653_14_gram409_run16.bind (run row36653Orientation.signs 8 0x605265326032326163216120321061843162615260526532)) = box36653_14_gram409_run24 := by decide +kernel

private def box36653_14_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram409_run24.bind (run row36653Orientation.signs 4 0x6052653260323261))).map Grid.toRows)
private def box36653_14_gram409_run32 : Option (Grid 11) := box36653_14_gram409_run32Rows.map Grid.ofRows
private theorem box36653_14_gram409_run32_eq : (box36653_14_gram409_run24.bind (run row36653Orientation.signs 4 0x6052653260323261)) = box36653_14_gram409_run32 := by decide +kernel

private theorem box36653_14_gram409_run : box36653_14_gram408_left.bind (run row36653Orientation.signs 36 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a461846052653264a053103210a685a085658260324081538031808250815021505310) = box36653_14_gram409_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a461846052653264a053103210a685a085658260324081538031808250815021505310 box36653_14_gram409_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a461846052653264a053103210a685a0856582 box36653_14_gram409_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a46184 box36653_14_gram409_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x605265326032326163216120321061843162615260526532 box36653_14_gram409_run24_eq (box36653_14_gram409_run32_eq))))

def box36653_14_gram409 : Tree 11 := .close 36 0x605265326032326163216120321061843162615260526532605164a0612053a8a685a36560a461846052653264a053103210a685a085658260324081538031808250815021505310
private theorem box36653_14_gram409_checked : box36653_14_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram408_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram409_run (by decide +kernel)

private def box36653_14_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram408_right.bind (run row36653Orientation.signs 8 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184316264a061846152605264a03210a685a0856582603240513180825081502150))).map Grid.toRows)
private def box36653_14_gram410_run0 : Option (Grid 11) := box36653_14_gram410_run0Rows.map Grid.ofRows
private theorem box36653_14_gram410_run0_eq : (box36653_14_gram408_right.bind (run row36653Orientation.signs 8 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184316264a061846152605264a03210a685a0856582603240513180825081502150)) = box36653_14_gram410_run0 := by decide +kernel

private def box36653_14_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram410_run0.bind (run row36653Orientation.signs 8 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184316264a061846152605264a03210a685))).map Grid.toRows)
private def box36653_14_gram410_run8 : Option (Grid 11) := box36653_14_gram410_run8Rows.map Grid.ofRows
private theorem box36653_14_gram410_run8_eq : (box36653_14_gram410_run0.bind (run row36653Orientation.signs 8 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184316264a061846152605264a03210a685)) = box36653_14_gram410_run8 := by decide +kernel

private def box36653_14_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram410_run8.bind (run row36653Orientation.signs 8 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184))).map Grid.toRows)
private def box36653_14_gram410_run16 : Option (Grid 11) := box36653_14_gram410_run16Rows.map Grid.ofRows
private theorem box36653_14_gram410_run16_eq : (box36653_14_gram410_run8.bind (run row36653Orientation.signs 8 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184)) = box36653_14_gram410_run16 := by decide +kernel

private def box36653_14_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram410_run16.bind (run row36653Orientation.signs 8 0x63213210618481623162613264a03210a685316261526052653253103210))).map Grid.toRows)
private def box36653_14_gram410_run24 : Option (Grid 11) := box36653_14_gram410_run24Rows.map Grid.ofRows
private theorem box36653_14_gram410_run24_eq : (box36653_14_gram410_run16.bind (run row36653Orientation.signs 8 0x63213210618481623162613264a03210a685316261526052653253103210)) = box36653_14_gram410_run24 := by decide +kernel

private def box36653_14_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram410_run24.bind (run row36653Orientation.signs 7 0x63213210618481623162613264a0))).map Grid.toRows)
private def box36653_14_gram410_run32 : Option (Grid 11) := box36653_14_gram410_run32Rows.map Grid.ofRows
private theorem box36653_14_gram410_run32_eq : (box36653_14_gram410_run24.bind (run row36653Orientation.signs 7 0x63213210618481623162613264a0)) = box36653_14_gram410_run32 := by decide +kernel

private theorem box36653_14_gram410_run : box36653_14_gram408_right.bind (run row36653Orientation.signs 39 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184316264a061846152605264a03210a685a0856582603240513180825081502150) = box36653_14_gram410_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184316264a061846152605264a03210a685a0856582603240513180825081502150 box36653_14_gram410_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184316264a061846152605264a03210a685 box36653_14_gram410_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184 box36653_14_gram410_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x63213210618481623162613264a03210a685316261526052653253103210 box36653_14_gram410_run24_eq (box36653_14_gram410_run32_eq))))

def box36653_14_gram410 : Tree 11 := .close 39 0x63213210618481623162613264a03210a68531626152605265325310321031626152653253103210316232106184316264a061846152605264a03210a685a0856582603240513180825081502150
private theorem box36653_14_gram410_checked : box36653_14_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram408_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram410_run (by decide +kernel)

def box36653_14_gram408 : Tree 11 := .split 3 0xa052a2858250 0 5 (188337404563329) box36653_14_gram409 box36653_14_gram410
private theorem box36653_14_gram408_checked : box36653_14_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram407_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram408_run box36653_14_gram408_left_eq box36653_14_gram408_right_eq box36653_14_gram409_checked box36653_14_gram410_checked

private def box36653_14_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram407_right.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_14_gram411_run0 : Option (Grid 11) := box36653_14_gram411_run0Rows.map Grid.ofRows
private theorem box36653_14_gram411_run0_eq : (box36653_14_gram407_right.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_14_gram411_run0 := by decide +kernel

private theorem box36653_14_gram411_run : box36653_14_gram407_right.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_14_gram411_run0 :=
  box36653_14_gram411_run0_eq

private def box36653_14_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram411_run0 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram411_left : Option (Grid 11) := box36653_14_gram411_leftRows.map Grid.ofRows
private theorem box36653_14_gram411_left_eq : splitChild? row36653Orientation.signs box36653_14_gram411_run0 0 0 0 5 (188337404563329) false = box36653_14_gram411_left := by decide +kernel

private def box36653_14_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram411_run0 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram411_right : Option (Grid 11) := box36653_14_gram411_rightRows.map Grid.ofRows
private theorem box36653_14_gram411_right_eq : splitChild? row36653Orientation.signs box36653_14_gram411_run0 0 0 0 5 (188337404563329) true = box36653_14_gram411_right := by decide +kernel

private def box36653_14_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram411_left.bind (run row36653Orientation.signs 8 0x605265415420612042866184608460526532405164a054803210a685a085658240515480538031808250815021505310))).map Grid.toRows)
private def box36653_14_gram412_run0 : Option (Grid 11) := box36653_14_gram412_run0Rows.map Grid.ofRows
private theorem box36653_14_gram412_run0_eq : (box36653_14_gram411_left.bind (run row36653Orientation.signs 8 0x605265415420612042866184608460526532405164a054803210a685a085658240515480538031808250815021505310)) = box36653_14_gram412_run0 := by decide +kernel

private def box36653_14_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram412_run0.bind (run row36653Orientation.signs 8 0x605265415420612042866184608460526532405164a054803210a685a0856582))).map Grid.toRows)
private def box36653_14_gram412_run8 : Option (Grid 11) := box36653_14_gram412_run8Rows.map Grid.ofRows
private theorem box36653_14_gram412_run8_eq : (box36653_14_gram412_run0.bind (run row36653Orientation.signs 8 0x605265415420612042866184608460526532405164a054803210a685a0856582)) = box36653_14_gram412_run8 := by decide +kernel

private def box36653_14_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram412_run8.bind (run row36653Orientation.signs 8 0x60526541542061204286618460846052))).map Grid.toRows)
private def box36653_14_gram412_run16 : Option (Grid 11) := box36653_14_gram412_run16Rows.map Grid.ofRows
private theorem box36653_14_gram412_run16_eq : (box36653_14_gram412_run8.bind (run row36653Orientation.signs 8 0x60526541542061204286618460846052)) = box36653_14_gram412_run16 := by decide +kernel

private theorem box36653_14_gram412_run : box36653_14_gram411_left.bind (run row36653Orientation.signs 24 0x605265415420612042866184608460526532405164a054803210a685a085658240515480538031808250815021505310) = box36653_14_gram412_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x605265415420612042866184608460526532405164a054803210a685a085658240515480538031808250815021505310 box36653_14_gram412_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x605265415420612042866184608460526532405164a054803210a685a0856582 box36653_14_gram412_run8_eq (box36653_14_gram412_run16_eq))

def box36653_14_gram412 : Tree 11 := .close 24 0x605265415420612042866184608460526532405164a054803210a685a085658240515480538031808250815021505310
private theorem box36653_14_gram412_checked : box36653_14_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram411_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram412_run (by decide +kernel)

private def box36653_14_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram411_right.bind (run row36653Orientation.signs 8 0x42104286408660844051648054204286405164a05480605265324051548053103210a685a085658240813180825081502150))).map Grid.toRows)
private def box36653_14_gram413_run0 : Option (Grid 11) := box36653_14_gram413_run0Rows.map Grid.ofRows
private theorem box36653_14_gram413_run0_eq : (box36653_14_gram411_right.bind (run row36653Orientation.signs 8 0x42104286408660844051648054204286405164a05480605265324051548053103210a685a085658240813180825081502150)) = box36653_14_gram413_run0 := by decide +kernel

private def box36653_14_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram413_run0.bind (run row36653Orientation.signs 8 0x42104286408660844051648054204286405164a05480605265324051548053103210))).map Grid.toRows)
private def box36653_14_gram413_run8 : Option (Grid 11) := box36653_14_gram413_run8Rows.map Grid.ofRows
private theorem box36653_14_gram413_run8_eq : (box36653_14_gram413_run0.bind (run row36653Orientation.signs 8 0x42104286408660844051648054204286405164a05480605265324051548053103210)) = box36653_14_gram413_run8 := by decide +kernel

private def box36653_14_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram413_run8.bind (run row36653Orientation.signs 8 0x421042864086608440516480542042864051))).map Grid.toRows)
private def box36653_14_gram413_run16 : Option (Grid 11) := box36653_14_gram413_run16Rows.map Grid.ofRows
private theorem box36653_14_gram413_run16_eq : (box36653_14_gram413_run8.bind (run row36653Orientation.signs 8 0x421042864086608440516480542042864051)) = box36653_14_gram413_run16 := by decide +kernel

private def box36653_14_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram413_run16.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_14_gram413_run24 : Option (Grid 11) := box36653_14_gram413_run24Rows.map Grid.ofRows
private theorem box36653_14_gram413_run24_eq : (box36653_14_gram413_run16.bind (run row36653Orientation.signs 1 0x4210)) = box36653_14_gram413_run24 := by decide +kernel

private theorem box36653_14_gram413_run : box36653_14_gram411_right.bind (run row36653Orientation.signs 25 0x42104286408660844051648054204286405164a05480605265324051548053103210a685a085658240813180825081502150) = box36653_14_gram413_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x42104286408660844051648054204286405164a05480605265324051548053103210a685a085658240813180825081502150 box36653_14_gram413_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x42104286408660844051648054204286405164a05480605265324051548053103210 box36653_14_gram413_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x421042864086608440516480542042864051 box36653_14_gram413_run16_eq (box36653_14_gram413_run24_eq)))

def box36653_14_gram413 : Tree 11 := .close 25 0x42104286408660844051648054204286405164a05480605265324051548053103210a685a085658240813180825081502150
private theorem box36653_14_gram413_checked : box36653_14_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram411_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram413_run (by decide +kernel)

def box36653_14_gram411 : Tree 11 := .split 3 0xa052a2858250 0 5 (188337404563329) box36653_14_gram412 box36653_14_gram413
private theorem box36653_14_gram411_checked : box36653_14_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram407_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram411_run box36653_14_gram411_left_eq box36653_14_gram411_right_eq box36653_14_gram412_checked box36653_14_gram413_checked

def box36653_14_gram407 : Tree 11 := .split 2 0x31808150 5 8 (-77382656350752) box36653_14_gram408 box36653_14_gram411
private theorem box36653_14_gram407_checked : box36653_14_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram401_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram407_run box36653_14_gram407_left_eq box36653_14_gram407_right_eq box36653_14_gram408_checked box36653_14_gram411_checked

def box36653_14_gram401 : Tree 11 := .split 1 0x2150 0 8 (28069434922940) box36653_14_gram402 box36653_14_gram407
private theorem box36653_14_gram401_checked : box36653_14_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram393_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram401_run box36653_14_gram401_left_eq box36653_14_gram401_right_eq box36653_14_gram402_checked box36653_14_gram407_checked

def box36653_14_gram393 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram394 box36653_14_gram401
private theorem box36653_14_gram393_checked : box36653_14_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram392_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram393_run box36653_14_gram393_left_eq box36653_14_gram393_right_eq box36653_14_gram394_checked box36653_14_gram401_checked

private theorem box36653_14_gram414_run : box36653_14_gram392_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram392_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram392_right

private def box36653_14_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram392_right 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram414_left : Option (Grid 11) := box36653_14_gram414_leftRows.map Grid.ofRows
private theorem box36653_14_gram414_left_eq : splitChild? row36653Orientation.signs box36653_14_gram392_right 0 0 0 5 (176009099206376) false = box36653_14_gram414_left := by decide +kernel

private def box36653_14_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram392_right 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram414_right : Option (Grid 11) := box36653_14_gram414_rightRows.map Grid.ofRows
private theorem box36653_14_gram414_right_eq : splitChild? row36653Orientation.signs box36653_14_gram392_right 0 0 0 5 (176009099206376) true = box36653_14_gram414_right := by decide +kernel

private def box36653_14_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram414_left.bind (run row36653Orientation.signs 8 0x60526051654065206420428661846084405154806450814065206085425140515480652061206085658240515480825081502150))).map Grid.toRows)
private def box36653_14_gram415_run0 : Option (Grid 11) := box36653_14_gram415_run0Rows.map Grid.ofRows
private theorem box36653_14_gram415_run0_eq : (box36653_14_gram414_left.bind (run row36653Orientation.signs 8 0x60526051654065206420428661846084405154806450814065206085425140515480652061206085658240515480825081502150)) = box36653_14_gram415_run0 := by decide +kernel

private def box36653_14_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram415_run0.bind (run row36653Orientation.signs 8 0x605260516540652064204286618460844051548064508140652060854251405154806520))).map Grid.toRows)
private def box36653_14_gram415_run8 : Option (Grid 11) := box36653_14_gram415_run8Rows.map Grid.ofRows
private theorem box36653_14_gram415_run8_eq : (box36653_14_gram415_run0.bind (run row36653Orientation.signs 8 0x605260516540652064204286618460844051548064508140652060854251405154806520)) = box36653_14_gram415_run8 := by decide +kernel

private def box36653_14_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram415_run8.bind (run row36653Orientation.signs 8 0x6052605165406520642042866184608440515480))).map Grid.toRows)
private def box36653_14_gram415_run16 : Option (Grid 11) := box36653_14_gram415_run16Rows.map Grid.ofRows
private theorem box36653_14_gram415_run16_eq : (box36653_14_gram415_run8.bind (run row36653Orientation.signs 8 0x6052605165406520642042866184608440515480)) = box36653_14_gram415_run16 := by decide +kernel

private def box36653_14_gram415_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram415_run16.bind (run row36653Orientation.signs 2 0x60526051))).map Grid.toRows)
private def box36653_14_gram415_run24 : Option (Grid 11) := box36653_14_gram415_run24Rows.map Grid.ofRows
private theorem box36653_14_gram415_run24_eq : (box36653_14_gram415_run16.bind (run row36653Orientation.signs 2 0x60526051)) = box36653_14_gram415_run24 := by decide +kernel

private theorem box36653_14_gram415_run : box36653_14_gram414_left.bind (run row36653Orientation.signs 26 0x60526051654065206420428661846084405154806450814065206085425140515480652061206085658240515480825081502150) = box36653_14_gram415_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x60526051654065206420428661846084405154806450814065206085425140515480652061206085658240515480825081502150 box36653_14_gram415_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x605260516540652064204286618460844051548064508140652060854251405154806520 box36653_14_gram415_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6052605165406520642042866184608440515480 box36653_14_gram415_run16_eq (box36653_14_gram415_run24_eq)))

def box36653_14_gram415 : Tree 11 := .close 26 0x60526051654065206420428661846084405154806450814065206085425140515480652061206085658240515480825081502150
private theorem box36653_14_gram415_checked : box36653_14_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram414_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram415_run (by decide +kernel)

private def box36653_14_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram414_right.bind (run row36653Orientation.signs 8 0xa0525310a28565823180825081502150))).map Grid.toRows)
private def box36653_14_gram416_run0 : Option (Grid 11) := box36653_14_gram416_run0Rows.map Grid.ofRows
private theorem box36653_14_gram416_run0_eq : (box36653_14_gram414_right.bind (run row36653Orientation.signs 8 0xa0525310a28565823180825081502150)) = box36653_14_gram416_run0 := by decide +kernel

private theorem box36653_14_gram416_run : box36653_14_gram414_right.bind (run row36653Orientation.signs 8 0xa0525310a28565823180825081502150) = box36653_14_gram416_run0 :=
  box36653_14_gram416_run0_eq

private def box36653_14_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram416_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram416_left : Option (Grid 11) := box36653_14_gram416_leftRows.map Grid.ofRows
private theorem box36653_14_gram416_left_eq : splitChild? row36653Orientation.signs box36653_14_gram416_run0 0 0 0 8 (28069434922940) false = box36653_14_gram416_left := by decide +kernel

private def box36653_14_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram416_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram416_right : Option (Grid 11) := box36653_14_gram416_rightRows.map Grid.ofRows
private theorem box36653_14_gram416_right_eq : splitChild? row36653Orientation.signs box36653_14_gram416_run0 0 0 0 8 (28069434922940) true = box36653_14_gram416_right := by decide +kernel

private def box36653_14_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram416_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a085608560836032408181508130))).map Grid.toRows)
private def box36653_14_gram417_run0 : Option (Grid 11) := box36653_14_gram417_run0Rows.map Grid.ofRows
private theorem box36653_14_gram417_run0_eq : (box36653_14_gram416_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a085608560836032408181508130)) = box36653_14_gram417_run0 := by decide +kernel

private def box36653_14_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram417_run0.bind (run row36653Orientation.signs 7 0x408660846052405164a0a6805480))).map Grid.toRows)
private def box36653_14_gram417_run8 : Option (Grid 11) := box36653_14_gram417_run8Rows.map Grid.ofRows
private theorem box36653_14_gram417_run8_eq : (box36653_14_gram417_run0.bind (run row36653Orientation.signs 7 0x408660846052405164a0a6805480)) = box36653_14_gram417_run8 := by decide +kernel

private theorem box36653_14_gram417_run : box36653_14_gram416_left.bind (run row36653Orientation.signs 15 0x408660846052405164a0a68054806520a085608560836032408181508130) = box36653_14_gram417_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x408660846052405164a0a68054806520a085608560836032408181508130 box36653_14_gram417_run0_eq (box36653_14_gram417_run8_eq)

def box36653_14_gram417 : Tree 11 := .close 15 0x408660846052405164a0a68054806520a085608560836032408181508130
private theorem box36653_14_gram417_checked : box36653_14_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram416_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram417_run (by decide +kernel)

private def box36653_14_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram416_right.bind (run row36653Orientation.signs 8 0x4210428640866485826560842163645360526532324061204210428661846084645354a14051548043808140405154805380a180))).map Grid.toRows)
private def box36653_14_gram418_run0 : Option (Grid 11) := box36653_14_gram418_run0Rows.map Grid.ofRows
private theorem box36653_14_gram418_run0_eq : (box36653_14_gram416_right.bind (run row36653Orientation.signs 8 0x4210428640866485826560842163645360526532324061204210428661846084645354a14051548043808140405154805380a180)) = box36653_14_gram418_run0 := by decide +kernel

private def box36653_14_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram418_run0.bind (run row36653Orientation.signs 8 0x4210428640866485826560842163645360526532324061204210428661846084645354a1))).map Grid.toRows)
private def box36653_14_gram418_run8 : Option (Grid 11) := box36653_14_gram418_run8Rows.map Grid.ofRows
private theorem box36653_14_gram418_run8_eq : (box36653_14_gram418_run0.bind (run row36653Orientation.signs 8 0x4210428640866485826560842163645360526532324061204210428661846084645354a1)) = box36653_14_gram418_run8 := by decide +kernel

private def box36653_14_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram418_run8.bind (run row36653Orientation.signs 8 0x4210428640866485826560842163645360526532))).map Grid.toRows)
private def box36653_14_gram418_run16 : Option (Grid 11) := box36653_14_gram418_run16Rows.map Grid.ofRows
private theorem box36653_14_gram418_run16_eq : (box36653_14_gram418_run8.bind (run row36653Orientation.signs 8 0x4210428640866485826560842163645360526532)) = box36653_14_gram418_run16 := by decide +kernel

private def box36653_14_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram418_run16.bind (run row36653Orientation.signs 2 0x42104286))).map Grid.toRows)
private def box36653_14_gram418_run24 : Option (Grid 11) := box36653_14_gram418_run24Rows.map Grid.ofRows
private theorem box36653_14_gram418_run24_eq : (box36653_14_gram418_run16.bind (run row36653Orientation.signs 2 0x42104286)) = box36653_14_gram418_run24 := by decide +kernel

private theorem box36653_14_gram418_run : box36653_14_gram416_right.bind (run row36653Orientation.signs 26 0x4210428640866485826560842163645360526532324061204210428661846084645354a14051548043808140405154805380a180) = box36653_14_gram418_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x4210428640866485826560842163645360526532324061204210428661846084645354a14051548043808140405154805380a180 box36653_14_gram418_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x4210428640866485826560842163645360526532324061204210428661846084645354a1 box36653_14_gram418_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4210428640866485826560842163645360526532 box36653_14_gram418_run16_eq (box36653_14_gram418_run24_eq)))

def box36653_14_gram418 : Tree 11 := .close 26 0x4210428640866485826560842163645360526532324061204210428661846084645354a14051548043808140405154805380a180
private theorem box36653_14_gram418_checked : box36653_14_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram416_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram418_run (by decide +kernel)

def box36653_14_gram416 : Tree 11 := .split 8 0xa0525310a28565823180825081502150 0 8 (28069434922940) box36653_14_gram417 box36653_14_gram418
private theorem box36653_14_gram416_checked : box36653_14_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram414_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram416_run box36653_14_gram416_left_eq box36653_14_gram416_right_eq box36653_14_gram417_checked box36653_14_gram418_checked

def box36653_14_gram414 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram415 box36653_14_gram416
private theorem box36653_14_gram414_checked : box36653_14_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram392_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram414_run box36653_14_gram414_left_eq box36653_14_gram414_right_eq box36653_14_gram415_checked box36653_14_gram416_checked

def box36653_14_gram392 : Tree 11 := .split 0 0x0 5 8 (-52726045636846) box36653_14_gram393 box36653_14_gram414
theorem box36653_14_gram392_checked : box36653_14_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram391_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram392_run box36653_14_gram392_left_eq box36653_14_gram392_right_eq box36653_14_gram393_checked box36653_14_gram414_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
