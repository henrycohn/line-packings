module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram436_run : box27686_29_gram435_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram435_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram435_left

private def box27686_29_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram435_left 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram436_left : Option (Grid 12) := box27686_29_gram436_leftRows.map Grid.ofRows
private theorem box27686_29_gram436_left_eq : splitChild? row27686Orientation.signs box27686_29_gram435_left 0 0 1 7 (-96827986068340) false = box27686_29_gram436_left := by decide +kernel

private def box27686_29_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram435_left 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram436_right : Option (Grid 12) := box27686_29_gram436_rightRows.map Grid.ofRows
private theorem box27686_29_gram436_right_eq : splitChild? row27686Orientation.signs box27686_29_gram435_left 0 0 1 7 (-96827986068340) true = box27686_29_gram436_right := by decide +kernel

private def box27686_29_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram436_left.bind (run row27686Orientation.signs 25 0x91749783917387a18190917497839810917497839840983084a7807387a187a3a34184934371437575a154a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram437_run0 : Option (Grid 12) := box27686_29_gram437_run0Rows.map Grid.ofRows
private theorem box27686_29_gram437_run0_eq : (box27686_29_gram436_left.bind (run row27686Orientation.signs 25 0x91749783917387a18190917497839810917497839840983084a7807387a187a3a34184934371437575a154a1a471a3717031)) = box27686_29_gram437_run0 := by decide +kernel

private theorem box27686_29_gram437_run : box27686_29_gram436_left.bind (run row27686Orientation.signs 25 0x91749783917387a18190917497839810917497839840983084a7807387a187a3a34184934371437575a154a1a471a3717031) = box27686_29_gram437_run0 :=
  box27686_29_gram437_run0_eq

def box27686_29_gram437 : Tree 12 := .close 25 0x91749783917387a18190917497839810917497839840983084a7807387a187a3a34184934371437575a154a1a471a3717031
private theorem box27686_29_gram437_checked : box27686_29_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram437_run (by decide +kernel)

private def box27686_29_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram436_right.bind (run row27686Orientation.signs 21 0x91749783817387a19840817387a18471983084a78173807387a1817387a1817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_29_gram438_run0 : Option (Grid 12) := box27686_29_gram438_run0Rows.map Grid.ofRows
private theorem box27686_29_gram438_run0_eq : (box27686_29_gram436_right.bind (run row27686Orientation.signs 21 0x91749783817387a19840817387a18471983084a78173807387a1817387a1817387a187a3a471a3717031)) = box27686_29_gram438_run0 := by decide +kernel

private theorem box27686_29_gram438_run : box27686_29_gram436_right.bind (run row27686Orientation.signs 21 0x91749783817387a19840817387a18471983084a78173807387a1817387a1817387a187a3a471a3717031) = box27686_29_gram438_run0 :=
  box27686_29_gram438_run0_eq

private def box27686_29_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram438_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram438_left : Option (Grid 12) := box27686_29_gram438_leftRows.map Grid.ofRows
private theorem box27686_29_gram438_left_eq : splitChild? row27686Orientation.signs box27686_29_gram438_run0 0 0 3 7 (9634827184666) false = box27686_29_gram438_left := by decide +kernel

private def box27686_29_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram438_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram438_right : Option (Grid 12) := box27686_29_gram438_rightRows.map Grid.ofRows
private theorem box27686_29_gram438_right_eq : splitChild? row27686Orientation.signs box27686_29_gram438_run0 0 0 3 7 (9634827184666) true = box27686_29_gram438_right := by decide +kernel

private def box27686_29_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram438_left.bind (run row27686Orientation.signs 29 0xa098a0878793a0839873807387a18091a971a3719731703171949174819397839873917387a19174819397839873917387a19731917497838173))).map Grid.toRows)
private def box27686_29_gram439_run0 : Option (Grid 12) := box27686_29_gram439_run0Rows.map Grid.ofRows
private theorem box27686_29_gram439_run0_eq : (box27686_29_gram438_left.bind (run row27686Orientation.signs 29 0xa098a0878793a0839873807387a18091a971a3719731703171949174819397839873917387a19174819397839873917387a19731917497838173)) = box27686_29_gram439_run0 := by decide +kernel

private theorem box27686_29_gram439_run : box27686_29_gram438_left.bind (run row27686Orientation.signs 29 0xa098a0878793a0839873807387a18091a971a3719731703171949174819397839873917387a19174819397839873917387a19731917497838173) = box27686_29_gram439_run0 :=
  box27686_29_gram439_run0_eq

def box27686_29_gram439 : Tree 12 := .close 29 0xa098a0878793a0839873807387a18091a971a3719731703171949174819397839873917387a19174819397839873917387a19731917497838173
private theorem box27686_29_gram439_checked : box27686_29_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram438_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram439_run (by decide +kernel)

private def box27686_29_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram438_right.bind (run row27686Orientation.signs 28 0xa9719731a980a0877194917487939783a0839083708398739173a073807387a18091a3719731703171949174819397839873917387a19731))).map Grid.toRows)
private def box27686_29_gram440_run0 : Option (Grid 12) := box27686_29_gram440_run0Rows.map Grid.ofRows
private theorem box27686_29_gram440_run0_eq : (box27686_29_gram438_right.bind (run row27686Orientation.signs 28 0xa9719731a980a0877194917487939783a0839083708398739173a073807387a18091a3719731703171949174819397839873917387a19731)) = box27686_29_gram440_run0 := by decide +kernel

private theorem box27686_29_gram440_run : box27686_29_gram438_right.bind (run row27686Orientation.signs 28 0xa9719731a980a0877194917487939783a0839083708398739173a073807387a18091a3719731703171949174819397839873917387a19731) = box27686_29_gram440_run0 :=
  box27686_29_gram440_run0_eq

def box27686_29_gram440 : Tree 12 := .close 28 0xa9719731a980a0877194917487939783a0839083708398739173a073807387a18091a3719731703171949174819397839873917387a19731
private theorem box27686_29_gram440_checked : box27686_29_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram438_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram440_run (by decide +kernel)

def box27686_29_gram438 : Tree 12 := .split 21 0x91749783817387a19840817387a18471983084a78173807387a1817387a1817387a187a3a471a3717031 3 7 (9634827184666) box27686_29_gram439 box27686_29_gram440
private theorem box27686_29_gram438_checked : box27686_29_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram436_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram438_run box27686_29_gram438_left_eq box27686_29_gram438_right_eq box27686_29_gram439_checked box27686_29_gram440_checked

def box27686_29_gram436 : Tree 12 := .split 0 0x0 1 7 (-96827986068340) box27686_29_gram437 box27686_29_gram438
theorem box27686_29_gram436_checked : box27686_29_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram435_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram436_run box27686_29_gram436_left_eq box27686_29_gram436_right_eq box27686_29_gram437_checked box27686_29_gram438_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
