module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram314_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7))).map Grid.toRows)
private def box30328_13_gram386_run0 : Option (Grid 12) := box30328_13_gram386_run0Rows.map Grid.ofRows
private theorem box30328_13_gram386_run0_eq : (box30328_13_gram314_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7)) = box30328_13_gram386_run0 := by decide +kernel

private theorem box30328_13_gram386_run : box30328_13_gram314_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7) = box30328_13_gram386_run0 :=
  box30328_13_gram386_run0_eq

private def box30328_13_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram386_run0 0 0 0 5 (159931728949547) false).map Grid.toRows)
private def box30328_13_gram386_left : Option (Grid 12) := box30328_13_gram386_leftRows.map Grid.ofRows
private theorem box30328_13_gram386_left_eq : splitChild? row30328Orientation.signs box30328_13_gram386_run0 0 0 0 5 (159931728949547) false = box30328_13_gram386_left := by decide +kernel

private def box30328_13_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram386_run0 0 0 0 5 (159931728949547) true).map Grid.toRows)
private def box30328_13_gram386_right : Option (Grid 12) := box30328_13_gram386_rightRows.map Grid.ofRows
private theorem box30328_13_gram386_right_eq : splitChild? row30328Orientation.signs box30328_13_gram386_run0 0 0 0 5 (159931728949547) true = box30328_13_gram386_right := by decide +kernel

private theorem box30328_13_gram387_run : box30328_13_gram386_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram386_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram386_left

private def box30328_13_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram386_left 0 0 0 7 (159931728949547) false).map Grid.toRows)
private def box30328_13_gram387_left : Option (Grid 12) := box30328_13_gram387_leftRows.map Grid.ofRows
private theorem box30328_13_gram387_left_eq : splitChild? row30328Orientation.signs box30328_13_gram386_left 0 0 0 7 (159931728949547) false = box30328_13_gram387_left := by decide +kernel

private def box30328_13_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram386_left 0 0 0 7 (159931728949547) true).map Grid.toRows)
private def box30328_13_gram387_right : Option (Grid 12) := box30328_13_gram387_rightRows.map Grid.ofRows
private theorem box30328_13_gram387_right_eq : splitChild? row30328Orientation.signs box30328_13_gram386_left 0 0 0 7 (159931728949547) true = box30328_13_gram387_right := by decide +kernel

private theorem box30328_13_gram388_run : box30328_13_gram387_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram387_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram387_left

private def box30328_13_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram387_left 0 0 5 7 (-78497427463298) false).map Grid.toRows)
private def box30328_13_gram388_left : Option (Grid 12) := box30328_13_gram388_leftRows.map Grid.ofRows
private theorem box30328_13_gram388_left_eq : splitChild? row30328Orientation.signs box30328_13_gram387_left 0 0 5 7 (-78497427463298) false = box30328_13_gram388_left := by decide +kernel

private def box30328_13_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram387_left 0 0 5 7 (-78497427463298) true).map Grid.toRows)
private def box30328_13_gram388_right : Option (Grid 12) := box30328_13_gram388_rightRows.map Grid.ofRows
private theorem box30328_13_gram388_right_eq : splitChild? row30328Orientation.signs box30328_13_gram387_left 0 0 5 7 (-78497427463298) true = box30328_13_gram388_right := by decide +kernel

private def box30328_13_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram388_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_13_gram389_run0 : Option (Grid 12) := box30328_13_gram389_run0Rows.map Grid.ofRows
private theorem box30328_13_gram389_run0_eq : (box30328_13_gram388_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75)) = box30328_13_gram389_run0 := by decide +kernel

private theorem box30328_13_gram389_run : box30328_13_gram388_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75) = box30328_13_gram389_run0 :=
  box30328_13_gram389_run0_eq

private def box30328_13_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram389_run0 0 0 0 5 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram389_left : Option (Grid 12) := box30328_13_gram389_leftRows.map Grid.ofRows
private theorem box30328_13_gram389_left_eq : splitChild? row30328Orientation.signs box30328_13_gram389_run0 0 0 0 5 (136710626180799) false = box30328_13_gram389_left := by decide +kernel

private def box30328_13_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram389_run0 0 0 0 5 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram389_right : Option (Grid 12) := box30328_13_gram389_rightRows.map Grid.ofRows
private theorem box30328_13_gram389_right_eq : splitChild? row30328Orientation.signs box30328_13_gram389_run0 0 0 0 5 (136710626180799) true = box30328_13_gram389_right := by decide +kernel

private def box30328_13_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram389_left.bind (run row30328Orientation.signs 17 0x763063b8b38787308052825082108052821080528230321082b63180865081502150))).map Grid.toRows)
private def box30328_13_gram390_run0 : Option (Grid 12) := box30328_13_gram390_run0Rows.map Grid.ofRows
private theorem box30328_13_gram390_run0_eq : (box30328_13_gram389_left.bind (run row30328Orientation.signs 17 0x763063b8b38787308052825082108052821080528230321082b63180865081502150)) = box30328_13_gram390_run0 := by decide +kernel

private theorem box30328_13_gram390_run : box30328_13_gram389_left.bind (run row30328Orientation.signs 17 0x763063b8b38787308052825082108052821080528230321082b63180865081502150) = box30328_13_gram390_run0 :=
  box30328_13_gram390_run0_eq

def box30328_13_gram390 : Tree 12 := .close 17 0x763063b8b38787308052825082108052821080528230321082b63180865081502150
private theorem box30328_13_gram390_checked : box30328_13_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram389_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram390_run (by decide +kernel)

private def box30328_13_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram389_right.bind (run row30328Orientation.signs 16 0xb87387608730708380528250821082b680528650821082b66052865081502150))).map Grid.toRows)
private def box30328_13_gram391_run0 : Option (Grid 12) := box30328_13_gram391_run0Rows.map Grid.ofRows
private theorem box30328_13_gram391_run0_eq : (box30328_13_gram389_right.bind (run row30328Orientation.signs 16 0xb87387608730708380528250821082b680528650821082b66052865081502150)) = box30328_13_gram391_run0 := by decide +kernel

private theorem box30328_13_gram391_run : box30328_13_gram389_right.bind (run row30328Orientation.signs 16 0xb87387608730708380528250821082b680528650821082b66052865081502150) = box30328_13_gram391_run0 :=
  box30328_13_gram391_run0_eq

def box30328_13_gram391 : Tree 12 := .close 16 0xb87387608730708380528250821082b680528650821082b66052865081502150
private theorem box30328_13_gram391_checked : box30328_13_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram389_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram391_run (by decide +kernel)

def box30328_13_gram389 : Tree 12 := .split 8 0xb2a680736052a6b765b7b3a787b5ba75 0 5 (136710626180799) box30328_13_gram390 box30328_13_gram391
private theorem box30328_13_gram389_checked : box30328_13_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram388_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram389_run box30328_13_gram389_left_eq box30328_13_gram389_right_eq box30328_13_gram390_checked box30328_13_gram391_checked

private def box30328_13_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram388_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_13_gram392_run0 : Option (Grid 12) := box30328_13_gram392_run0Rows.map Grid.ofRows
private theorem box30328_13_gram392_run0_eq : (box30328_13_gram388_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_13_gram392_run0 := by decide +kernel

private theorem box30328_13_gram392_run : box30328_13_gram388_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_13_gram392_run0 :=
  box30328_13_gram392_run0_eq

def box30328_13_gram392 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_13_gram392_checked : box30328_13_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram388_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram392_run (by decide +kernel)

def box30328_13_gram388 : Tree 12 := .split 0 0x0 5 7 (-78497427463298) box30328_13_gram389 box30328_13_gram392
private theorem box30328_13_gram388_checked : box30328_13_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram387_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram388_run box30328_13_gram388_left_eq box30328_13_gram388_right_eq box30328_13_gram389_checked box30328_13_gram392_checked

private def box30328_13_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram387_right.bind (run row30328Orientation.signs 12 0x723032a772a6a672a372a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_13_gram393_run0 : Option (Grid 12) := box30328_13_gram393_run0Rows.map Grid.ofRows
private theorem box30328_13_gram393_run0_eq : (box30328_13_gram387_right.bind (run row30328Orientation.signs 12 0x723032a772a6a672a372a32072a6a073a672a37232707230)) = box30328_13_gram393_run0 := by decide +kernel

private theorem box30328_13_gram393_run : box30328_13_gram387_right.bind (run row30328Orientation.signs 12 0x723032a772a6a672a372a32072a6a073a672a37232707230) = box30328_13_gram393_run0 :=
  box30328_13_gram393_run0_eq

def box30328_13_gram393 : Tree 12 := .close 12 0x723032a772a6a672a372a32072a6a073a672a37232707230
private theorem box30328_13_gram393_checked : box30328_13_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram387_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram393_run (by decide +kernel)

def box30328_13_gram387 : Tree 12 := .split 0 0x0 0 7 (159931728949547) box30328_13_gram388 box30328_13_gram393
private theorem box30328_13_gram387_checked : box30328_13_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram386_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram387_run box30328_13_gram387_left_eq box30328_13_gram387_right_eq box30328_13_gram388_checked box30328_13_gram393_checked

private def box30328_13_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram386_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_13_gram394_run0 : Option (Grid 12) := box30328_13_gram394_run0Rows.map Grid.ofRows
private theorem box30328_13_gram394_run0_eq : (box30328_13_gram386_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_13_gram394_run0 := by decide +kernel

private theorem box30328_13_gram394_run : box30328_13_gram386_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_13_gram394_run0 :=
  box30328_13_gram394_run0_eq

private def box30328_13_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram394_run0 0 0 0 7 (159931728949547) false).map Grid.toRows)
private def box30328_13_gram394_left : Option (Grid 12) := box30328_13_gram394_leftRows.map Grid.ofRows
private theorem box30328_13_gram394_left_eq : splitChild? row30328Orientation.signs box30328_13_gram394_run0 0 0 0 7 (159931728949547) false = box30328_13_gram394_left := by decide +kernel

private def box30328_13_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram394_run0 0 0 0 7 (159931728949547) true).map Grid.toRows)
private def box30328_13_gram394_right : Option (Grid 12) := box30328_13_gram394_rightRows.map Grid.ofRows
private theorem box30328_13_gram394_right_eq : splitChild? row30328Orientation.signs box30328_13_gram394_run0 0 0 0 7 (159931728949547) true = box30328_13_gram394_right := by decide +kernel

private theorem box30328_13_gram395_run : box30328_13_gram394_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram394_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram394_left

private def box30328_13_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram394_left 0 0 5 7 (-78497427463298) false).map Grid.toRows)
private def box30328_13_gram395_left : Option (Grid 12) := box30328_13_gram395_leftRows.map Grid.ofRows
private theorem box30328_13_gram395_left_eq : splitChild? row30328Orientation.signs box30328_13_gram394_left 0 0 5 7 (-78497427463298) false = box30328_13_gram395_left := by decide +kernel

private def box30328_13_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram394_left 0 0 5 7 (-78497427463298) true).map Grid.toRows)
private def box30328_13_gram395_right : Option (Grid 12) := box30328_13_gram395_rightRows.map Grid.ofRows
private theorem box30328_13_gram395_right_eq : splitChild? row30328Orientation.signs box30328_13_gram394_left 0 0 5 7 (-78497427463298) true = box30328_13_gram395_right := by decide +kernel

private def box30328_13_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram395_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_13_gram396_run0 : Option (Grid 12) := box30328_13_gram396_run0Rows.map Grid.ofRows
private theorem box30328_13_gram396_run0_eq : (box30328_13_gram395_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a6b765b7b3a787b5ba75)) = box30328_13_gram396_run0 := by decide +kernel

private theorem box30328_13_gram396_run : box30328_13_gram395_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a6b765b7b3a787b5ba75) = box30328_13_gram396_run0 :=
  box30328_13_gram396_run0_eq

private def box30328_13_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram396_run0 0 0 0 5 (183152831718295) false).map Grid.toRows)
private def box30328_13_gram396_left : Option (Grid 12) := box30328_13_gram396_leftRows.map Grid.ofRows
private theorem box30328_13_gram396_left_eq : splitChild? row30328Orientation.signs box30328_13_gram396_run0 0 0 0 5 (183152831718295) false = box30328_13_gram396_left := by decide +kernel

private def box30328_13_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram396_run0 0 0 0 5 (183152831718295) true).map Grid.toRows)
private def box30328_13_gram396_right : Option (Grid 12) := box30328_13_gram396_rightRows.map Grid.ofRows
private theorem box30328_13_gram396_right_eq : splitChild? row30328Orientation.signs box30328_13_gram396_run0 0 0 0 5 (183152831718295) true = box30328_13_gram396_right := by decide +kernel

private def box30328_13_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram396_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_13_gram397_run0 : Option (Grid 12) := box30328_13_gram397_run0Rows.map Grid.ofRows
private theorem box30328_13_gram397_run0_eq : (box30328_13_gram396_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_13_gram397_run0 := by decide +kernel

private theorem box30328_13_gram397_run : box30328_13_gram396_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_13_gram397_run0 :=
  box30328_13_gram397_run0_eq

private def box30328_13_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram397_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram397_left : Option (Grid 12) := box30328_13_gram397_leftRows.map Grid.ofRows
private theorem box30328_13_gram397_left_eq : splitChild? row30328Orientation.signs box30328_13_gram397_run0 0 0 0 7 (136710626180799) false = box30328_13_gram397_left := by decide +kernel

private def box30328_13_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram397_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram397_right : Option (Grid 12) := box30328_13_gram397_rightRows.map Grid.ofRows
private theorem box30328_13_gram397_right_eq : splitChild? row30328Orientation.signs box30328_13_gram397_run0 0 0 0 7 (136710626180799) true = box30328_13_gram397_right := by decide +kernel

private def box30328_13_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram397_left.bind (run row30328Orientation.signs 13 0x87608730763063b8b376805263708250823082b6637286703270))).map Grid.toRows)
private def box30328_13_gram398_run0 : Option (Grid 12) := box30328_13_gram398_run0Rows.map Grid.ofRows
private theorem box30328_13_gram398_run0_eq : (box30328_13_gram397_left.bind (run row30328Orientation.signs 13 0x87608730763063b8b376805263708250823082b6637286703270)) = box30328_13_gram398_run0 := by decide +kernel

private theorem box30328_13_gram398_run : box30328_13_gram397_left.bind (run row30328Orientation.signs 13 0x87608730763063b8b376805263708250823082b6637286703270) = box30328_13_gram398_run0 :=
  box30328_13_gram398_run0_eq

def box30328_13_gram398 : Tree 12 := .close 13 0x87608730763063b8b376805263708250823082b6637286703270
private theorem box30328_13_gram398_checked : box30328_13_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram397_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram398_run (by decide +kernel)

private def box30328_13_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram397_right.bind (run row30328Orientation.signs 10 0x8073805287608250823082b68073867032707230))).map Grid.toRows)
private def box30328_13_gram399_run0 : Option (Grid 12) := box30328_13_gram399_run0Rows.map Grid.ofRows
private theorem box30328_13_gram399_run0_eq : (box30328_13_gram397_right.bind (run row30328Orientation.signs 10 0x8073805287608250823082b68073867032707230)) = box30328_13_gram399_run0 := by decide +kernel

private theorem box30328_13_gram399_run : box30328_13_gram397_right.bind (run row30328Orientation.signs 10 0x8073805287608250823082b68073867032707230) = box30328_13_gram399_run0 :=
  box30328_13_gram399_run0_eq

def box30328_13_gram399 : Tree 12 := .close 10 0x8073805287608250823082b68073867032707230
private theorem box30328_13_gram399_checked : box30328_13_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram397_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram399_run (by decide +kernel)

def box30328_13_gram397 : Tree 12 := .split 1 0x6052 0 7 (136710626180799) box30328_13_gram398 box30328_13_gram399
private theorem box30328_13_gram397_checked : box30328_13_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram396_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram397_run box30328_13_gram397_left_eq box30328_13_gram397_right_eq box30328_13_gram398_checked box30328_13_gram399_checked

private def box30328_13_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram396_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150))).map Grid.toRows)
private def box30328_13_gram400_run0 : Option (Grid 12) := box30328_13_gram400_run0Rows.map Grid.ofRows
private theorem box30328_13_gram400_run0_eq : (box30328_13_gram396_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150)) = box30328_13_gram400_run0 := by decide +kernel

private theorem box30328_13_gram400_run : box30328_13_gram396_right.bind (run row30328Orientation.signs 5 0x60526520a05260522150) = box30328_13_gram400_run0 :=
  box30328_13_gram400_run0_eq

private def box30328_13_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram400_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram400_left : Option (Grid 12) := box30328_13_gram400_leftRows.map Grid.ofRows
private theorem box30328_13_gram400_left_eq : splitChild? row30328Orientation.signs box30328_13_gram400_run0 0 0 0 7 (136710626180799) false = box30328_13_gram400_left := by decide +kernel

private def box30328_13_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram400_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram400_right : Option (Grid 12) := box30328_13_gram400_rightRows.map Grid.ofRows
private theorem box30328_13_gram400_right_eq : splitChild? row30328Orientation.signs box30328_13_gram400_run0 0 0 0 7 (136710626180799) true = box30328_13_gram400_right := by decide +kernel

private def box30328_13_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram400_left.bind (run row30328Orientation.signs 18 0x70636052653232a0531063b8a3b753a7b3766370312063b8a372637272a032a08670a370))).map Grid.toRows)
private def box30328_13_gram401_run0 : Option (Grid 12) := box30328_13_gram401_run0Rows.map Grid.ofRows
private theorem box30328_13_gram401_run0_eq : (box30328_13_gram400_left.bind (run row30328Orientation.signs 18 0x70636052653232a0531063b8a3b753a7b3766370312063b8a372637272a032a08670a370)) = box30328_13_gram401_run0 := by decide +kernel

private theorem box30328_13_gram401_run : box30328_13_gram400_left.bind (run row30328Orientation.signs 18 0x70636052653232a0531063b8a3b753a7b3766370312063b8a372637272a032a08670a370) = box30328_13_gram401_run0 :=
  box30328_13_gram401_run0_eq

def box30328_13_gram401 : Tree 12 := .close 18 0x70636052653232a0531063b8a3b753a7b3766370312063b8a372637272a032a08670a370
private theorem box30328_13_gram401_checked : box30328_13_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram400_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram401_run (by decide +kernel)

private def box30328_13_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram400_right.bind (run row30328Orientation.signs 18 0x807387628652805282a072a0a860a850a8b782b6867587658273a0738073327072306520))).map Grid.toRows)
private def box30328_13_gram402_run0 : Option (Grid 12) := box30328_13_gram402_run0Rows.map Grid.ofRows
private theorem box30328_13_gram402_run0_eq : (box30328_13_gram400_right.bind (run row30328Orientation.signs 18 0x807387628652805282a072a0a860a850a8b782b6867587658273a0738073327072306520)) = box30328_13_gram402_run0 := by decide +kernel

private theorem box30328_13_gram402_run : box30328_13_gram400_right.bind (run row30328Orientation.signs 18 0x807387628652805282a072a0a860a850a8b782b6867587658273a0738073327072306520) = box30328_13_gram402_run0 :=
  box30328_13_gram402_run0_eq

def box30328_13_gram402 : Tree 12 := .close 18 0x807387628652805282a072a0a860a850a8b782b6867587658273a0738073327072306520
private theorem box30328_13_gram402_checked : box30328_13_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram400_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram402_run (by decide +kernel)

def box30328_13_gram400 : Tree 12 := .split 5 0x60526520a05260522150 0 7 (136710626180799) box30328_13_gram401 box30328_13_gram402
private theorem box30328_13_gram400_checked : box30328_13_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram396_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram400_run box30328_13_gram400_left_eq box30328_13_gram400_right_eq box30328_13_gram401_checked box30328_13_gram402_checked

def box30328_13_gram396 : Tree 12 := .split 8 0xb2a672a68073a6b765b7b3a787b5ba75 0 5 (183152831718295) box30328_13_gram397 box30328_13_gram400
private theorem box30328_13_gram396_checked : box30328_13_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram395_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram396_run box30328_13_gram396_left_eq box30328_13_gram396_right_eq box30328_13_gram397_checked box30328_13_gram400_checked

private def box30328_13_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram395_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_13_gram403_run0 : Option (Grid 12) := box30328_13_gram403_run0Rows.map Grid.ofRows
private theorem box30328_13_gram403_run0_eq : (box30328_13_gram395_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_13_gram403_run0 := by decide +kernel

private theorem box30328_13_gram403_run : box30328_13_gram395_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_13_gram403_run0 :=
  box30328_13_gram403_run0_eq

def box30328_13_gram403 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_13_gram403_checked : box30328_13_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram395_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram403_run (by decide +kernel)

def box30328_13_gram395 : Tree 12 := .split 0 0x0 5 7 (-78497427463298) box30328_13_gram396 box30328_13_gram403
private theorem box30328_13_gram395_checked : box30328_13_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram394_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram395_run box30328_13_gram395_left_eq box30328_13_gram395_right_eq box30328_13_gram396_checked box30328_13_gram403_checked

private def box30328_13_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram394_right.bind (run row30328Orientation.signs 13 0xa32032a7a273a073a37232a0a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_13_gram404_run0 : Option (Grid 12) := box30328_13_gram404_run0Rows.map Grid.ofRows
private theorem box30328_13_gram404_run0_eq : (box30328_13_gram394_right.bind (run row30328Orientation.signs 13 0xa32032a7a273a073a37232a0a32072a6a073a672a37232707230)) = box30328_13_gram404_run0 := by decide +kernel

private theorem box30328_13_gram404_run : box30328_13_gram394_right.bind (run row30328Orientation.signs 13 0xa32032a7a273a073a37232a0a32072a6a073a672a37232707230) = box30328_13_gram404_run0 :=
  box30328_13_gram404_run0_eq

def box30328_13_gram404 : Tree 12 := .close 13 0xa32032a7a273a073a37232a0a32072a6a073a672a37232707230
private theorem box30328_13_gram404_checked : box30328_13_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram394_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram404_run (by decide +kernel)

def box30328_13_gram394 : Tree 12 := .split 1 0xa052 0 7 (159931728949547) box30328_13_gram395 box30328_13_gram404
private theorem box30328_13_gram394_checked : box30328_13_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram386_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram394_run box30328_13_gram394_left_eq box30328_13_gram394_right_eq box30328_13_gram395_checked box30328_13_gram404_checked

def box30328_13_gram386 : Tree 12 := .split 5 0x72a6a6b7ba7575a665a7 0 5 (159931728949547) box30328_13_gram387 box30328_13_gram394
theorem box30328_13_gram386_checked : box30328_13_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram314_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram386_run box30328_13_gram386_left_eq box30328_13_gram386_right_eq box30328_13_gram387_checked box30328_13_gram394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
