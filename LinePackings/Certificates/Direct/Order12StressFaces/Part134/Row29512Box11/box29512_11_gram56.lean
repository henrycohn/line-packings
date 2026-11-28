module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

/-! # Gram checks for row 29512 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_11_gram56_run : box29512_11_gram55_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram55_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram55_left

private def box29512_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram55_left 0 0 4 8 (-94017899261327) false).map Grid.toRows)
private def box29512_11_gram56_left : Option (Grid 12) := box29512_11_gram56_leftRows.map Grid.ofRows
private theorem box29512_11_gram56_left_eq : splitChild? row29512Orientation.signs box29512_11_gram55_left 0 0 4 8 (-94017899261327) false = box29512_11_gram56_left := by decide +kernel

private def box29512_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram55_left 0 0 4 8 (-94017899261327) true).map Grid.toRows)
private def box29512_11_gram56_right : Option (Grid 12) := box29512_11_gram56_rightRows.map Grid.ofRows
private theorem box29512_11_gram56_right_eq : splitChild? row29512Orientation.signs box29512_11_gram55_left 0 0 4 8 (-94017899261327) true = box29512_11_gram56_right := by decide +kernel

private theorem box29512_11_gram57_run : box29512_11_gram56_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram56_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram56_left

private def box29512_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram56_left 0 0 0 8 (141247229609602) false).map Grid.toRows)
private def box29512_11_gram57_left : Option (Grid 12) := box29512_11_gram57_leftRows.map Grid.ofRows
private theorem box29512_11_gram57_left_eq : splitChild? row29512Orientation.signs box29512_11_gram56_left 0 0 0 8 (141247229609602) false = box29512_11_gram57_left := by decide +kernel

private def box29512_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram56_left 0 0 0 8 (141247229609602) true).map Grid.toRows)
private def box29512_11_gram57_right : Option (Grid 12) := box29512_11_gram57_rightRows.map Grid.ofRows
private theorem box29512_11_gram57_right_eq : splitChild? row29512Orientation.signs box29512_11_gram56_left 0 0 0 8 (141247229609602) true = box29512_11_gram57_right := by decide +kernel

private def box29512_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram57_left.bind (run row29512Orientation.signs 9 0xa084a074a082a7808740a284874242808720))).map Grid.toRows)
private def box29512_11_gram58_run0 : Option (Grid 12) := box29512_11_gram58_run0Rows.map Grid.ofRows
private theorem box29512_11_gram58_run0_eq : (box29512_11_gram57_left.bind (run row29512Orientation.signs 9 0xa084a074a082a7808740a284874242808720)) = box29512_11_gram58_run0 := by decide +kernel

private theorem box29512_11_gram58_run : box29512_11_gram57_left.bind (run row29512Orientation.signs 9 0xa084a074a082a7808740a284874242808720) = box29512_11_gram58_run0 :=
  box29512_11_gram58_run0_eq

def box29512_11_gram58 : Tree 12 := .close 9 0xa084a074a082a7808740a284874242808720
private theorem box29512_11_gram58_checked : box29512_11_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram58_run (by decide +kernel)

private def box29512_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram57_right.bind (run row29512Orientation.signs 3 0x874242808130))).map Grid.toRows)
private def box29512_11_gram59_run0 : Option (Grid 12) := box29512_11_gram59_run0Rows.map Grid.ofRows
private theorem box29512_11_gram59_run0_eq : (box29512_11_gram57_right.bind (run row29512Orientation.signs 3 0x874242808130)) = box29512_11_gram59_run0 := by decide +kernel

private theorem box29512_11_gram59_run : box29512_11_gram57_right.bind (run row29512Orientation.signs 3 0x874242808130) = box29512_11_gram59_run0 :=
  box29512_11_gram59_run0_eq

private def box29512_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram59_run0 0 0 4 8 (-105438220737365) false).map Grid.toRows)
private def box29512_11_gram59_left : Option (Grid 12) := box29512_11_gram59_leftRows.map Grid.ofRows
private theorem box29512_11_gram59_left_eq : splitChild? row29512Orientation.signs box29512_11_gram59_run0 0 0 4 8 (-105438220737365) false = box29512_11_gram59_left := by decide +kernel

private def box29512_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram59_run0 0 0 4 8 (-105438220737365) true).map Grid.toRows)
private def box29512_11_gram59_right : Option (Grid 12) := box29512_11_gram59_rightRows.map Grid.ofRows
private theorem box29512_11_gram59_right_eq : splitChild? row29512Orientation.signs box29512_11_gram59_run0 0 0 4 8 (-105438220737365) true = box29512_11_gram59_right := by decide +kernel

private def box29512_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram59_left.bind (run row29512Orientation.signs 19 0xa165a68461846472768164816451428061a580a4a184a084a1876187a087a685a78487408140))).map Grid.toRows)
private def box29512_11_gram60_run0 : Option (Grid 12) := box29512_11_gram60_run0Rows.map Grid.ofRows
private theorem box29512_11_gram60_run0_eq : (box29512_11_gram59_left.bind (run row29512Orientation.signs 19 0xa165a68461846472768164816451428061a580a4a184a084a1876187a087a685a78487408140)) = box29512_11_gram60_run0 := by decide +kernel

private theorem box29512_11_gram60_run : box29512_11_gram59_left.bind (run row29512Orientation.signs 19 0xa165a68461846472768164816451428061a580a4a184a084a1876187a087a685a78487408140) = box29512_11_gram60_run0 :=
  box29512_11_gram60_run0_eq

def box29512_11_gram60 : Tree 12 := .close 19 0xa165a68461846472768164816451428061a580a4a184a084a1876187a087a685a78487408140
private theorem box29512_11_gram60_checked : box29512_11_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram60_run (by decide +kernel)

private def box29512_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram59_right.bind (run row29512Orientation.signs 17 0xa165a140618781a4a1847184a0847682a0828740a187a784a2848742872142808140))).map Grid.toRows)
private def box29512_11_gram61_run0 : Option (Grid 12) := box29512_11_gram61_run0Rows.map Grid.ofRows
private theorem box29512_11_gram61_run0_eq : (box29512_11_gram59_right.bind (run row29512Orientation.signs 17 0xa165a140618781a4a1847184a0847682a0828740a187a784a2848742872142808140)) = box29512_11_gram61_run0 := by decide +kernel

private theorem box29512_11_gram61_run : box29512_11_gram59_right.bind (run row29512Orientation.signs 17 0xa165a140618781a4a1847184a0847682a0828740a187a784a2848742872142808140) = box29512_11_gram61_run0 :=
  box29512_11_gram61_run0_eq

def box29512_11_gram61 : Tree 12 := .close 17 0xa165a140618781a4a1847184a0847682a0828740a187a784a2848742872142808140
private theorem box29512_11_gram61_checked : box29512_11_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram61_run (by decide +kernel)

def box29512_11_gram59 : Tree 12 := .split 3 0x874242808130 4 8 (-105438220737365) box29512_11_gram60 box29512_11_gram61
private theorem box29512_11_gram59_checked : box29512_11_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram59_run box29512_11_gram59_left_eq box29512_11_gram59_right_eq box29512_11_gram60_checked box29512_11_gram61_checked

def box29512_11_gram57 : Tree 12 := .split 0 0x0 0 8 (141247229609602) box29512_11_gram58 box29512_11_gram59
private theorem box29512_11_gram57_checked : box29512_11_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram57_run box29512_11_gram57_left_eq box29512_11_gram57_right_eq box29512_11_gram58_checked box29512_11_gram59_checked

private theorem box29512_11_gram62_run : box29512_11_gram56_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram56_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram56_right

private def box29512_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram56_right 0 0 0 8 (141247229609602) false).map Grid.toRows)
private def box29512_11_gram62_left : Option (Grid 12) := box29512_11_gram62_leftRows.map Grid.ofRows
private theorem box29512_11_gram62_left_eq : splitChild? row29512Orientation.signs box29512_11_gram56_right 0 0 0 8 (141247229609602) false = box29512_11_gram62_left := by decide +kernel

private def box29512_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram56_right 0 0 0 8 (141247229609602) true).map Grid.toRows)
private def box29512_11_gram62_right : Option (Grid 12) := box29512_11_gram62_rightRows.map Grid.ofRows
private theorem box29512_11_gram62_right_eq : splitChild? row29512Orientation.signs box29512_11_gram56_right 0 0 0 8 (141247229609602) true = box29512_11_gram62_right := by decide +kernel

private def box29512_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram62_left.bind (run row29512Orientation.signs 4 0x8072874087424280))).map Grid.toRows)
private def box29512_11_gram63_run0 : Option (Grid 12) := box29512_11_gram63_run0Rows.map Grid.ofRows
private theorem box29512_11_gram63_run0_eq : (box29512_11_gram62_left.bind (run row29512Orientation.signs 4 0x8072874087424280)) = box29512_11_gram63_run0 := by decide +kernel

private theorem box29512_11_gram63_run : box29512_11_gram62_left.bind (run row29512Orientation.signs 4 0x8072874087424280) = box29512_11_gram63_run0 :=
  box29512_11_gram63_run0_eq

def box29512_11_gram63 : Tree 12 := .close 4 0x8072874087424280
private theorem box29512_11_gram63_checked : box29512_11_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram63_run (by decide +kernel)

private def box29512_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram62_right.bind (run row29512Orientation.signs 32 0x2187718621868176217661a581a476818671a65181a7618761a5a16581a47684a653a740a3406340a140a130648761876087a68576847184a084a0827082647276806480638087406320a2846084648264727681873187214280834081408130))).map Grid.toRows)
private def box29512_11_gram64_run0 : Option (Grid 12) := box29512_11_gram64_run0Rows.map Grid.ofRows
private theorem box29512_11_gram64_run0_eq : (box29512_11_gram62_right.bind (run row29512Orientation.signs 32 0x2187718621868176217661a581a476818671a65181a7618761a5a16581a47684a653a740a3406340a140a130648761876087a68576847184a084a0827082647276806480638087406320a2846084648264727681873187214280834081408130)) = box29512_11_gram64_run0 := by decide +kernel

private def box29512_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram64_run0.bind (run row29512Orientation.signs 16 0x2187718621868176217661a581a476818671a65181a7618761a5a16581a47684))).map Grid.toRows)
private def box29512_11_gram64_run32 : Option (Grid 12) := box29512_11_gram64_run32Rows.map Grid.ofRows
private theorem box29512_11_gram64_run32_eq : (box29512_11_gram64_run0.bind (run row29512Orientation.signs 16 0x2187718621868176217661a581a476818671a65181a7618761a5a16581a47684)) = box29512_11_gram64_run32 := by decide +kernel

private theorem box29512_11_gram64_run : box29512_11_gram62_right.bind (run row29512Orientation.signs 48 0x2187718621868176217661a581a476818671a65181a7618761a5a16581a47684a653a740a3406340a140a130648761876087a68576847184a084a0827082647276806480638087406320a2846084648264727681873187214280834081408130) = box29512_11_gram64_run32 :=
  run_from_eq row29512Orientation.signs 32 16 0x2187718621868176217661a581a476818671a65181a7618761a5a16581a47684a653a740a3406340a140a130648761876087a68576847184a084a0827082647276806480638087406320a2846084648264727681873187214280834081408130 box29512_11_gram64_run0_eq (box29512_11_gram64_run32_eq)

def box29512_11_gram64 : Tree 12 := .close 48 0x2187718621868176217661a581a476818671a65181a7618761a5a16581a47684a653a740a3406340a140a130648761876087a68576847184a084a0827082647276806480638087406320a2846084648264727681873187214280834081408130
private theorem box29512_11_gram64_checked : box29512_11_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram64_run (by decide +kernel)

def box29512_11_gram62 : Tree 12 := .split 0 0x0 0 8 (141247229609602) box29512_11_gram63 box29512_11_gram64
private theorem box29512_11_gram62_checked : box29512_11_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram62_run box29512_11_gram62_left_eq box29512_11_gram62_right_eq box29512_11_gram63_checked box29512_11_gram64_checked

def box29512_11_gram56 : Tree 12 := .split 0 0x0 4 8 (-94017899261327) box29512_11_gram57 box29512_11_gram62
theorem box29512_11_gram56_checked : box29512_11_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram56_run box29512_11_gram56_left_eq box29512_11_gram56_right_eq box29512_11_gram57_checked box29512_11_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
