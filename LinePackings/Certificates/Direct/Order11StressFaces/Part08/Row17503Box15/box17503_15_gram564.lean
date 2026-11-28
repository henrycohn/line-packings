module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram564_run : box17503_15_gram563_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram563_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram563_left

private def box17503_15_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram563_left 0 0 8 10 (-53751889668118) false).map Grid.toRows)
private def box17503_15_gram564_left : Option (Grid 11) := box17503_15_gram564_leftRows.map Grid.ofRows
private theorem box17503_15_gram564_left_eq : splitChild? row17503Orientation.signs box17503_15_gram563_left 0 0 8 10 (-53751889668118) false = box17503_15_gram564_left := by decide +kernel

private def box17503_15_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram563_left 0 0 8 10 (-53751889668118) true).map Grid.toRows)
private def box17503_15_gram564_right : Option (Grid 11) := box17503_15_gram564_rightRows.map Grid.ofRows
private theorem box17503_15_gram564_right_eq : splitChild? row17503Orientation.signs box17503_15_gram563_left 0 0 8 10 (-53751889668118) true = box17503_15_gram564_right := by decide +kernel

private theorem box17503_15_gram565_run : box17503_15_gram564_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram564_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram564_left

private def box17503_15_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram564_left 0 0 1 8 (153357695525573) false).map Grid.toRows)
private def box17503_15_gram565_left : Option (Grid 11) := box17503_15_gram565_leftRows.map Grid.ofRows
private theorem box17503_15_gram565_left_eq : splitChild? row17503Orientation.signs box17503_15_gram564_left 0 0 1 8 (153357695525573) false = box17503_15_gram565_left := by decide +kernel

private def box17503_15_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram564_left 0 0 1 8 (153357695525573) true).map Grid.toRows)
private def box17503_15_gram565_right : Option (Grid 11) := box17503_15_gram565_rightRows.map Grid.ofRows
private theorem box17503_15_gram565_right_eq : splitChild? row17503Orientation.signs box17503_15_gram564_left 0 0 1 8 (153357695525573) true = box17503_15_gram565_right := by decide +kernel

private theorem box17503_15_gram566_run : box17503_15_gram565_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram565_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram565_left

private def box17503_15_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram565_left 0 0 1 10 (29194608781758) false).map Grid.toRows)
private def box17503_15_gram566_left : Option (Grid 11) := box17503_15_gram566_leftRows.map Grid.ofRows
private theorem box17503_15_gram566_left_eq : splitChild? row17503Orientation.signs box17503_15_gram565_left 0 0 1 10 (29194608781758) false = box17503_15_gram566_left := by decide +kernel

private def box17503_15_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram565_left 0 0 1 10 (29194608781758) true).map Grid.toRows)
private def box17503_15_gram566_right : Option (Grid 11) := box17503_15_gram566_rightRows.map Grid.ofRows
private theorem box17503_15_gram566_right_eq : splitChild? row17503Orientation.signs box17503_15_gram565_left 0 0 1 10 (29194608781758) true = box17503_15_gram566_right := by decide +kernel

private def box17503_15_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram566_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_15_gram567_run0 : Option (Grid 11) := box17503_15_gram567_run0Rows.map Grid.ofRows
private theorem box17503_15_gram567_run0_eq : (box17503_15_gram566_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_15_gram567_run0 := by decide +kernel

private theorem box17503_15_gram567_run : box17503_15_gram566_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_15_gram567_run0 :=
  box17503_15_gram567_run0_eq

def box17503_15_gram567 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_15_gram567_checked : box17503_15_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram566_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram567_run (by decide +kernel)

private def box17503_15_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram566_right.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_15_gram568_run0 : Option (Grid 11) := box17503_15_gram568_run0Rows.map Grid.ofRows
private theorem box17503_15_gram568_run0_eq : (box17503_15_gram566_right.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_15_gram568_run0 := by decide +kernel

private theorem box17503_15_gram568_run : box17503_15_gram566_right.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_15_gram568_run0 :=
  box17503_15_gram568_run0_eq

private def box17503_15_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram568_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram568_left : Option (Grid 11) := box17503_15_gram568_leftRows.map Grid.ofRows
private theorem box17503_15_gram568_left_eq : splitChild? row17503Orientation.signs box17503_15_gram568_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram568_left := by decide +kernel

private def box17503_15_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram568_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram568_right : Option (Grid 11) := box17503_15_gram568_rightRows.map Grid.ofRows
private theorem box17503_15_gram568_right_eq : splitChild? row17503Orientation.signs box17503_15_gram568_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram568_right := by decide +kernel

private def box17503_15_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram568_left.bind (run row17503Orientation.signs 8 0xa871873171a881a787a575a175a871a851a887a3a381))).map Grid.toRows)
private def box17503_15_gram569_run0 : Option (Grid 11) := box17503_15_gram569_run0Rows.map Grid.ofRows
private theorem box17503_15_gram569_run0_eq : (box17503_15_gram568_left.bind (run row17503Orientation.signs 8 0xa871873171a881a787a575a175a871a851a887a3a381)) = box17503_15_gram569_run0 := by decide +kernel

private def box17503_15_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram569_run0.bind (run row17503Orientation.signs 3 0xa871873171a8))).map Grid.toRows)
private def box17503_15_gram569_run8 : Option (Grid 11) := box17503_15_gram569_run8Rows.map Grid.ofRows
private theorem box17503_15_gram569_run8_eq : (box17503_15_gram569_run0.bind (run row17503Orientation.signs 3 0xa871873171a8)) = box17503_15_gram569_run8 := by decide +kernel

private theorem box17503_15_gram569_run : box17503_15_gram568_left.bind (run row17503Orientation.signs 11 0xa871873171a881a787a575a175a871a851a887a3a381) = box17503_15_gram569_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa871873171a881a787a575a175a871a851a887a3a381 box17503_15_gram569_run0_eq (box17503_15_gram569_run8_eq)

def box17503_15_gram569 : Tree 11 := .close 11 0xa871873171a881a787a575a175a871a851a887a3a381
private theorem box17503_15_gram569_checked : box17503_15_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram568_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram569_run (by decide +kernel)

private def box17503_15_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram568_right.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_15_gram570_run0 : Option (Grid 11) := box17503_15_gram570_run0Rows.map Grid.ofRows
private theorem box17503_15_gram570_run0_eq : (box17503_15_gram568_right.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_15_gram570_run0 := by decide +kernel

private theorem box17503_15_gram570_run : box17503_15_gram568_right.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_15_gram570_run0 :=
  box17503_15_gram570_run0_eq

def box17503_15_gram570 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_15_gram570_checked : box17503_15_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram568_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram570_run (by decide +kernel)

def box17503_15_gram568 : Tree 11 := .split 3 0x518353a8a381 8 10 (-78309170554478) box17503_15_gram569 box17503_15_gram570
private theorem box17503_15_gram568_checked : box17503_15_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram566_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram568_run box17503_15_gram568_left_eq box17503_15_gram568_right_eq box17503_15_gram569_checked box17503_15_gram570_checked

def box17503_15_gram566 : Tree 11 := .split 0 0x0 1 10 (29194608781758) box17503_15_gram567 box17503_15_gram568
private theorem box17503_15_gram566_checked : box17503_15_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram565_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram566_run box17503_15_gram566_left_eq box17503_15_gram566_right_eq box17503_15_gram567_checked box17503_15_gram568_checked

private theorem box17503_15_gram571_run : box17503_15_gram565_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram565_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram565_right

private def box17503_15_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram565_right 0 0 1 10 (29194608781758) false).map Grid.toRows)
private def box17503_15_gram571_left : Option (Grid 11) := box17503_15_gram571_leftRows.map Grid.ofRows
private theorem box17503_15_gram571_left_eq : splitChild? row17503Orientation.signs box17503_15_gram565_right 0 0 1 10 (29194608781758) false = box17503_15_gram571_left := by decide +kernel

private def box17503_15_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram565_right 0 0 1 10 (29194608781758) true).map Grid.toRows)
private def box17503_15_gram571_right : Option (Grid 11) := box17503_15_gram571_rightRows.map Grid.ofRows
private theorem box17503_15_gram571_right_eq : splitChild? row17503Orientation.signs box17503_15_gram565_right 0 0 1 10 (29194608781758) true = box17503_15_gram571_right := by decide +kernel

private theorem box17503_15_gram572_run : box17503_15_gram571_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram571_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram571_left

private def box17503_15_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram571_left 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram572_left : Option (Grid 11) := box17503_15_gram572_leftRows.map Grid.ofRows
private theorem box17503_15_gram572_left_eq : splitChild? row17503Orientation.signs box17503_15_gram571_left 0 0 8 10 (-78309170554478) false = box17503_15_gram572_left := by decide +kernel

private def box17503_15_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram571_left 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram572_right : Option (Grid 11) := box17503_15_gram572_rightRows.map Grid.ofRows
private theorem box17503_15_gram572_right_eq : splitChild? row17503Orientation.signs box17503_15_gram571_left 0 0 8 10 (-78309170554478) true = box17503_15_gram572_right := by decide +kernel

private def box17503_15_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram572_left.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a251904184318031403171a851a881a7a387a187518787a184a187a575a1518353a843a1a381))).map Grid.toRows)
private def box17503_15_gram573_run0 : Option (Grid 11) := box17503_15_gram573_run0Rows.map Grid.ofRows
private theorem box17503_15_gram573_run0_eq : (box17503_15_gram572_left.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a251904184318031403171a851a881a7a387a187518787a184a187a575a1518353a843a1a381)) = box17503_15_gram573_run0 := by decide +kernel

private def box17503_15_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram573_run0.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a251904184318031403171a851a881a7a387a1875187))).map Grid.toRows)
private def box17503_15_gram573_run8 : Option (Grid 11) := box17503_15_gram573_run8Rows.map Grid.ofRows
private theorem box17503_15_gram573_run8_eq : (box17503_15_gram573_run0.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a251904184318031403171a851a881a7a387a1875187)) = box17503_15_gram573_run8 := by decide +kernel

private def box17503_15_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram573_run8.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a25190418431))).map Grid.toRows)
private def box17503_15_gram573_run16 : Option (Grid 11) := box17503_15_gram573_run16Rows.map Grid.ofRows
private theorem box17503_15_gram573_run16_eq : (box17503_15_gram573_run8.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a25190418431)) = box17503_15_gram573_run16 := by decide +kernel

private def box17503_15_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram573_run16.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a1))).map Grid.toRows)
private def box17503_15_gram573_run24 : Option (Grid 11) := box17503_15_gram573_run24Rows.map Grid.ofRows
private theorem box17503_15_gram573_run24_eq : (box17503_15_gram573_run16.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a1)) = box17503_15_gram573_run24 := by decide +kernel

private def box17503_15_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram573_run24.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a251))).map Grid.toRows)
private def box17503_15_gram573_run32 : Option (Grid 11) := box17503_15_gram573_run32Rows.map Grid.ofRows
private theorem box17503_15_gram573_run32_eq : (box17503_15_gram573_run24.bind (run row17503Orientation.signs 8 0xa94242a1a251a92142a021a0a9809276904397814381a251)) = box17503_15_gram573_run32 := by decide +kernel

private def box17503_15_gram573_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram573_run32.bind (run row17503Orientation.signs 4 0xa94242a1a251a921))).map Grid.toRows)
private def box17503_15_gram573_run40 : Option (Grid 11) := box17503_15_gram573_run40Rows.map Grid.ofRows
private theorem box17503_15_gram573_run40_eq : (box17503_15_gram573_run32.bind (run row17503Orientation.signs 4 0xa94242a1a251a921)) = box17503_15_gram573_run40 := by decide +kernel

private theorem box17503_15_gram573_run : box17503_15_gram572_left.bind (run row17503Orientation.signs 44 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a251904184318031403171a851a881a7a387a187518787a184a187a575a1518353a843a1a381) = box17503_15_gram573_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a251904184318031403171a851a881a7a387a187518787a184a187a575a1518353a843a1a381 box17503_15_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a251904184318031403171a851a881a7a387a1875187 box17503_15_gram573_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a25190418431 box17503_15_gram573_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a1 box17503_15_gram573_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa94242a1a251a92142a021a0a9809276904397814381a251 box17503_15_gram573_run32_eq (box17503_15_gram573_run40_eq)))))

def box17503_15_gram573 : Tree 11 := .close 44 0xa94242a1a251a92142a021a0a9809276904397814381a2517251403121a05187a0879184a08375a184a14381a081a871a371a251904184318031403171a851a881a7a387a187518787a184a187a575a1518353a843a1a381
private theorem box17503_15_gram573_checked : box17503_15_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram572_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram573_run (by decide +kernel)

private def box17503_15_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram572_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_15_gram574_run0 : Option (Grid 11) := box17503_15_gram574_run0Rows.map Grid.ofRows
private theorem box17503_15_gram574_run0_eq : (box17503_15_gram572_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_15_gram574_run0 := by decide +kernel

private theorem box17503_15_gram574_run : box17503_15_gram572_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_15_gram574_run0 :=
  box17503_15_gram574_run0_eq

def box17503_15_gram574 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_15_gram574_checked : box17503_15_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram572_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram574_run (by decide +kernel)

def box17503_15_gram572 : Tree 11 := .split 0 0x0 8 10 (-78309170554478) box17503_15_gram573 box17503_15_gram574
private theorem box17503_15_gram572_checked : box17503_15_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram571_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram572_run box17503_15_gram572_left_eq box17503_15_gram572_right_eq box17503_15_gram573_checked box17503_15_gram574_checked

private theorem box17503_15_gram575_run : box17503_15_gram571_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram571_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram571_right

private def box17503_15_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram571_right 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram575_left : Option (Grid 11) := box17503_15_gram575_leftRows.map Grid.ofRows
private theorem box17503_15_gram575_left_eq : splitChild? row17503Orientation.signs box17503_15_gram571_right 0 0 8 10 (-78309170554478) false = box17503_15_gram575_left := by decide +kernel

private def box17503_15_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram571_right 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram575_right : Option (Grid 11) := box17503_15_gram575_rightRows.map Grid.ofRows
private theorem box17503_15_gram575_right_eq : splitChild? row17503Orientation.signs box17503_15_gram571_right 0 0 8 10 (-78309170554478) true = box17503_15_gram575_right := by decide +kernel

private def box17503_15_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram575_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_15_gram576_run0 : Option (Grid 11) := box17503_15_gram576_run0Rows.map Grid.ofRows
private theorem box17503_15_gram576_run0_eq : (box17503_15_gram575_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_15_gram576_run0 := by decide +kernel

private theorem box17503_15_gram576_run : box17503_15_gram575_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_15_gram576_run0 :=
  box17503_15_gram576_run0_eq

private def box17503_15_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram576_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram576_left : Option (Grid 11) := box17503_15_gram576_leftRows.map Grid.ofRows
private theorem box17503_15_gram576_left_eq : splitChild? row17503Orientation.signs box17503_15_gram576_run0 0 0 1 8 (177226635255925) false = box17503_15_gram576_left := by decide +kernel

private def box17503_15_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram576_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram576_right : Option (Grid 11) := box17503_15_gram576_rightRows.map Grid.ofRows
private theorem box17503_15_gram576_right_eq : splitChild? row17503Orientation.signs box17503_15_gram576_run0 0 0 1 8 (177226635255925) true = box17503_15_gram576_right := by decide +kernel

private def box17503_15_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram576_left.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0a98071a85187a087708387a175a1a081a25151a887a391835183a083a3818031))).map Grid.toRows)
private def box17503_15_gram577_run0 : Option (Grid 11) := box17503_15_gram577_run0Rows.map Grid.ofRows
private theorem box17503_15_gram577_run0_eq : (box17503_15_gram576_left.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0a98071a85187a087708387a175a1a081a25151a887a391835183a083a3818031)) = box17503_15_gram577_run0 := by decide +kernel

private def box17503_15_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram577_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0a98071a85187a087708387a175a1a081))).map Grid.toRows)
private def box17503_15_gram577_run8 : Option (Grid 11) := box17503_15_gram577_run8Rows.map Grid.ofRows
private theorem box17503_15_gram577_run8_eq : (box17503_15_gram577_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0a98071a85187a087708387a175a1a081)) = box17503_15_gram577_run8 := by decide +kernel

private def box17503_15_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram577_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0))).map Grid.toRows)
private def box17503_15_gram577_run16 : Option (Grid 11) := box17503_15_gram577_run16Rows.map Grid.ofRows
private theorem box17503_15_gram577_run16_eq : (box17503_15_gram577_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0)) = box17503_15_gram577_run16 := by decide +kernel

private def box17503_15_gram577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram577_run16.bind (run row17503Orientation.signs 6 0xa94242a1a2514251a92121a0))).map Grid.toRows)
private def box17503_15_gram577_run24 : Option (Grid 11) := box17503_15_gram577_run24Rows.map Grid.ofRows
private theorem box17503_15_gram577_run24_eq : (box17503_15_gram577_run16.bind (run row17503Orientation.signs 6 0xa94242a1a2514251a92121a0)) = box17503_15_gram577_run24 := by decide +kernel

private theorem box17503_15_gram577_run : box17503_15_gram576_left.bind (run row17503Orientation.signs 30 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0a98071a85187a087708387a175a1a081a25151a887a391835183a083a3818031) = box17503_15_gram577_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0a98071a85187a087708387a175a1a081a25151a887a391835183a083a3818031 box17503_15_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0a98071a85187a087708387a175a1a081 box17503_15_gram577_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0 box17503_15_gram577_run16_eq (box17503_15_gram577_run24_eq)))

def box17503_15_gram577 : Tree 11 := .close 30 0xa94242a1a2514251a92121a09276728575a154a19781a25182a021a0a98071a85187a087708387a175a1a081a25151a887a391835183a083a3818031
private theorem box17503_15_gram577_checked : box17503_15_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram576_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram577_run (by decide +kernel)

private def box17503_15_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram576_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031))).map Grid.toRows)
private def box17503_15_gram578_run0 : Option (Grid 11) := box17503_15_gram578_run0Rows.map Grid.ofRows
private theorem box17503_15_gram578_run0_eq : (box17503_15_gram576_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031)) = box17503_15_gram578_run0 := by decide +kernel

private theorem box17503_15_gram578_run : box17503_15_gram576_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031) = box17503_15_gram578_run0 :=
  box17503_15_gram578_run0_eq

private def box17503_15_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram578_run0 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram578_left : Option (Grid 11) := box17503_15_gram578_leftRows.map Grid.ofRows
private theorem box17503_15_gram578_left_eq : splitChild? row17503Orientation.signs box17503_15_gram578_run0 0 0 1 10 (41473249224938) false = box17503_15_gram578_left := by decide +kernel

private def box17503_15_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram578_run0 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram578_right : Option (Grid 11) := box17503_15_gram578_rightRows.map Grid.ofRows
private theorem box17503_15_gram578_right_eq : splitChild? row17503Orientation.signs box17503_15_gram578_run0 0 0 1 10 (41473249224938) true = box17503_15_gram578_right := by decide +kernel

private def box17503_15_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram578_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a25121a071a85187a087708387a175a14381a25171a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram579_run0 : Option (Grid 11) := box17503_15_gram579_run0Rows.map Grid.ofRows
private theorem box17503_15_gram579_run0_eq : (box17503_15_gram578_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a25121a071a85187a087708387a175a14381a25171a851a8918487a384a1a381a081)) = box17503_15_gram579_run0 := by decide +kernel

private def box17503_15_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram579_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a25121a071a85187a087708387a175a14381))).map Grid.toRows)
private def box17503_15_gram579_run8 : Option (Grid 11) := box17503_15_gram579_run8Rows.map Grid.ofRows
private theorem box17503_15_gram579_run8_eq : (box17503_15_gram579_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a25121a071a85187a087708387a175a14381)) = box17503_15_gram579_run8 := by decide +kernel

private def box17503_15_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram579_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a251))).map Grid.toRows)
private def box17503_15_gram579_run16 : Option (Grid 11) := box17503_15_gram579_run16Rows.map Grid.ofRows
private theorem box17503_15_gram579_run16_eq : (box17503_15_gram579_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a251)) = box17503_15_gram579_run16 := by decide +kernel

private def box17503_15_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram579_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a25172519041))).map Grid.toRows)
private def box17503_15_gram579_run24 : Option (Grid 11) := box17503_15_gram579_run24Rows.map Grid.ofRows
private theorem box17503_15_gram579_run24_eq : (box17503_15_gram579_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a25172519041)) = box17503_15_gram579_run24 := by decide +kernel

private def box17503_15_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram579_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0))).map Grid.toRows)
private def box17503_15_gram579_run32 : Option (Grid 11) := box17503_15_gram579_run32Rows.map Grid.ofRows
private theorem box17503_15_gram579_run32_eq : (box17503_15_gram579_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0)) = box17503_15_gram579_run32 := by decide +kernel

private def box17503_15_gram579_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram579_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a2519241))).map Grid.toRows)
private def box17503_15_gram579_run40 : Option (Grid 11) := box17503_15_gram579_run40Rows.map Grid.ofRows
private theorem box17503_15_gram579_run40_eq : (box17503_15_gram579_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a974976272a19781a2519241)) = box17503_15_gram579_run40 := by decide +kernel

private def box17503_15_gram579_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram579_run40.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_15_gram579_run48 : Option (Grid 11) := box17503_15_gram579_run48Rows.map Grid.ofRows
private theorem box17503_15_gram579_run48_eq : (box17503_15_gram579_run40.bind (run row17503Orientation.signs 1 0xa210)) = box17503_15_gram579_run48 := by decide +kernel

private theorem box17503_15_gram579_run : box17503_15_gram578_left.bind (run row17503Orientation.signs 49 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a25121a071a85187a087708387a175a14381a25171a851a8918487a384a1a381a081) = box17503_15_gram579_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a25121a071a85187a087708387a175a14381a25171a851a8918487a384a1a381a081 box17503_15_gram579_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a25121a071a85187a087708387a175a14381 box17503_15_gram579_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a251 box17503_15_gram579_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a25172519041 box17503_15_gram579_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0 box17503_15_gram579_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a974976272a19781a2519241 box17503_15_gram579_run40_eq (box17503_15_gram579_run48_eq))))))

def box17503_15_gram579 : Tree 11 := .close 49 0xa21021a99276a974976272a19781a251924121a0927691a272a142a1a251425121a0a9805187927675a154a1a2517251904121a05187904375a174a140a17481a25121a071a85187a087708387a175a14381a25171a851a8918487a384a1a381a081
private theorem box17503_15_gram579_checked : box17503_15_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram578_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram579_run (by decide +kernel)

private theorem box17503_15_gram580_run : box17503_15_gram578_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram578_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram578_right

private def box17503_15_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram578_right 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram580_left : Option (Grid 11) := box17503_15_gram580_leftRows.map Grid.ofRows
private theorem box17503_15_gram580_left_eq : splitChild? row17503Orientation.signs box17503_15_gram578_right 0 0 8 10 (-90587810997658) false = box17503_15_gram580_left := by decide +kernel

private def box17503_15_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram578_right 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram580_right : Option (Grid 11) := box17503_15_gram580_rightRows.map Grid.ofRows
private theorem box17503_15_gram580_right_eq : splitChild? row17503Orientation.signs box17503_15_gram578_right 0 0 8 10 (-90587810997658) true = box17503_15_gram580_right := by decide +kernel

private def box17503_15_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram580_left.bind (run row17503Orientation.signs 8 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a054a1a25121a05187a087708387a175a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram581_run0 : Option (Grid 11) := box17503_15_gram581_run0Rows.map Grid.ofRows
private theorem box17503_15_gram581_run0_eq : (box17503_15_gram580_left.bind (run row17503Orientation.signs 8 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a054a1a25121a05187a087708387a175a1a25151a8918487a384a1a381a081)) = box17503_15_gram581_run0 := by decide +kernel

private def box17503_15_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram581_run0.bind (run row17503Orientation.signs 8 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a054a1a25121a05187a087708387a1))).map Grid.toRows)
private def box17503_15_gram581_run8 : Option (Grid 11) := box17503_15_gram581_run8Rows.map Grid.ofRows
private theorem box17503_15_gram581_run8_eq : (box17503_15_gram581_run0.bind (run row17503Orientation.signs 8 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a054a1a25121a05187a087708387a1)) = box17503_15_gram581_run8 := by decide +kernel

private def box17503_15_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram581_run8.bind (run row17503Orientation.signs 8 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram581_run16 : Option (Grid 11) := box17503_15_gram581_run16Rows.map Grid.ofRows
private theorem box17503_15_gram581_run16_eq : (box17503_15_gram581_run8.bind (run row17503Orientation.signs 8 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_15_gram581_run16 := by decide +kernel

private def box17503_15_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram581_run16.bind (run row17503Orientation.signs 6 0xa251425121a0a28582a0a251))).map Grid.toRows)
private def box17503_15_gram581_run24 : Option (Grid 11) := box17503_15_gram581_run24Rows.map Grid.ofRows
private theorem box17503_15_gram581_run24_eq : (box17503_15_gram581_run16.bind (run row17503Orientation.signs 6 0xa251425121a0a28582a0a251)) = box17503_15_gram581_run24 := by decide +kernel

private theorem box17503_15_gram581_run : box17503_15_gram580_left.bind (run row17503Orientation.signs 30 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a054a1a25121a05187a087708387a175a1a25151a8918487a384a1a381a081) = box17503_15_gram581_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a054a1a25121a05187a087708387a175a1a25151a8918487a384a1a381a081 box17503_15_gram581_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a054a1a25121a05187a087708387a1 box17503_15_gram581_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a251 box17503_15_gram581_run16_eq (box17503_15_gram581_run24_eq)))

private def box17503_15_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram581_run24 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram581_left : Option (Grid 11) := box17503_15_gram581_leftRows.map Grid.ofRows
private theorem box17503_15_gram581_left_eq : splitChild? row17503Orientation.signs box17503_15_gram581_run24 0 0 1 8 (189161105121101) false = box17503_15_gram581_left := by decide +kernel

private def box17503_15_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram581_run24 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram581_right : Option (Grid 11) := box17503_15_gram581_rightRows.map Grid.ofRows
private theorem box17503_15_gram581_right_eq : splitChild? row17503Orientation.signs box17503_15_gram581_run24 0 0 1 8 (189161105121101) true = box17503_15_gram581_right := by decide +kernel

private def box17503_15_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram581_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a251a92121a021a95187a0879276a285a984918487a184a182a19781a0817251803121a0))).map Grid.toRows)
private def box17503_15_gram582_run0 : Option (Grid 11) := box17503_15_gram582_run0Rows.map Grid.ofRows
private theorem box17503_15_gram582_run0_eq : (box17503_15_gram581_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a251a92121a021a95187a0879276a285a984918487a184a182a19781a0817251803121a0)) = box17503_15_gram582_run0 := by decide +kernel

private def box17503_15_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram582_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a251a92121a021a95187a0879276a285a9849184))).map Grid.toRows)
private def box17503_15_gram582_run8 : Option (Grid 11) := box17503_15_gram582_run8Rows.map Grid.ofRows
private theorem box17503_15_gram582_run8_eq : (box17503_15_gram582_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a251a92121a021a95187a0879276a285a9849184)) = box17503_15_gram582_run8 := by decide +kernel

private def box17503_15_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram582_run8.bind (run row17503Orientation.signs 6 0xa94292a142a1a291a251a921))).map Grid.toRows)
private def box17503_15_gram582_run16 : Option (Grid 11) := box17503_15_gram582_run16Rows.map Grid.ofRows
private theorem box17503_15_gram582_run16_eq : (box17503_15_gram582_run8.bind (run row17503Orientation.signs 6 0xa94292a142a1a291a251a921)) = box17503_15_gram582_run16 := by decide +kernel

private theorem box17503_15_gram582_run : box17503_15_gram581_left.bind (run row17503Orientation.signs 22 0xa94292a142a1a291a251a92121a021a95187a0879276a285a984918487a184a182a19781a0817251803121a0) = box17503_15_gram582_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa94292a142a1a291a251a92121a021a95187a0879276a285a984918487a184a182a19781a0817251803121a0 box17503_15_gram582_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa94292a142a1a291a251a92121a021a95187a0879276a285a9849184 box17503_15_gram582_run8_eq (box17503_15_gram582_run16_eq))

def box17503_15_gram582 : Tree 11 := .close 22 0xa94292a142a1a291a251a92121a021a95187a0879276a285a984918487a184a182a19781a0817251803121a0
private theorem box17503_15_gram582_checked : box17503_15_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram581_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram582_run (by decide +kernel)

private def box17503_15_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram581_right.bind (run row17503Orientation.signs 8 0x21a77296a285924397a142a197814381a25182a021a0321051a8a285a9849384918484a14381a081803182a0))).map Grid.toRows)
private def box17503_15_gram583_run0 : Option (Grid 11) := box17503_15_gram583_run0Rows.map Grid.ofRows
private theorem box17503_15_gram583_run0_eq : (box17503_15_gram581_right.bind (run row17503Orientation.signs 8 0x21a77296a285924397a142a197814381a25182a021a0321051a8a285a9849384918484a14381a081803182a0)) = box17503_15_gram583_run0 := by decide +kernel

private def box17503_15_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram583_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924397a142a197814381a25182a021a0321051a8a285))).map Grid.toRows)
private def box17503_15_gram583_run8 : Option (Grid 11) := box17503_15_gram583_run8Rows.map Grid.ofRows
private theorem box17503_15_gram583_run8_eq : (box17503_15_gram583_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924397a142a197814381a25182a021a0321051a8a285)) = box17503_15_gram583_run8 := by decide +kernel

private def box17503_15_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram583_run8.bind (run row17503Orientation.signs 6 0x21a77296a285924397a142a1))).map Grid.toRows)
private def box17503_15_gram583_run16 : Option (Grid 11) := box17503_15_gram583_run16Rows.map Grid.ofRows
private theorem box17503_15_gram583_run16_eq : (box17503_15_gram583_run8.bind (run row17503Orientation.signs 6 0x21a77296a285924397a142a1)) = box17503_15_gram583_run16 := by decide +kernel

private theorem box17503_15_gram583_run : box17503_15_gram581_right.bind (run row17503Orientation.signs 22 0x21a77296a285924397a142a197814381a25182a021a0321051a8a285a9849384918484a14381a081803182a0) = box17503_15_gram583_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a77296a285924397a142a197814381a25182a021a0321051a8a285a9849384918484a14381a081803182a0 box17503_15_gram583_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a285924397a142a197814381a25182a021a0321051a8a285 box17503_15_gram583_run8_eq (box17503_15_gram583_run16_eq))

def box17503_15_gram583 : Tree 11 := .close 22 0x21a77296a285924397a142a197814381a25182a021a0321051a8a285a9849384918484a14381a081803182a0
private theorem box17503_15_gram583_checked : box17503_15_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram581_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram583_run (by decide +kernel)

def box17503_15_gram581 : Tree 11 := .split 30 0xa251425121a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a054a1a25121a05187a087708387a175a1a25151a8918487a384a1a381a081 1 8 (189161105121101) box17503_15_gram582 box17503_15_gram583
private theorem box17503_15_gram581_checked : box17503_15_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram580_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram581_run box17503_15_gram581_left_eq box17503_15_gram581_right_eq box17503_15_gram582_checked box17503_15_gram583_checked

private def box17503_15_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram580_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram584_run0 : Option (Grid 11) := box17503_15_gram584_run0Rows.map Grid.ofRows
private theorem box17503_15_gram584_run0_eq : (box17503_15_gram580_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081)) = box17503_15_gram584_run0 := by decide +kernel

private def box17503_15_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram584_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a871a85187a0879384708387a175a154a1))).map Grid.toRows)
private def box17503_15_gram584_run8 : Option (Grid 11) := box17503_15_gram584_run8Rows.map Grid.ofRows
private theorem box17503_15_gram584_run8_eq : (box17503_15_gram584_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a871a85187a0879384708387a175a154a1)) = box17503_15_gram584_run8 := by decide +kernel

private def box17503_15_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram584_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a8))).map Grid.toRows)
private def box17503_15_gram584_run16 : Option (Grid 11) := box17503_15_gram584_run16Rows.map Grid.ofRows
private theorem box17503_15_gram584_run16_eq : (box17503_15_gram584_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a8)) = box17503_15_gram584_run16 := by decide +kernel

private def box17503_15_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram584_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183))).map Grid.toRows)
private def box17503_15_gram584_run24 : Option (Grid 11) := box17503_15_gram584_run24Rows.map Grid.ofRows
private theorem box17503_15_gram584_run24_eq : (box17503_15_gram584_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183)) = box17503_15_gram584_run24 := by decide +kernel

private def box17503_15_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram584_run24.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a98032105187))).map Grid.toRows)
private def box17503_15_gram584_run32 : Option (Grid 11) := box17503_15_gram584_run32Rows.map Grid.ofRows
private theorem box17503_15_gram584_run32_eq : (box17503_15_gram584_run24.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a98032105187)) = box17503_15_gram584_run32 := by decide +kernel

private def box17503_15_gram584_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram584_run32.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a03210518792769243))).map Grid.toRows)
private def box17503_15_gram584_run40 : Option (Grid 11) := box17503_15_gram584_run40Rows.map Grid.ofRows
private theorem box17503_15_gram584_run40_eq : (box17503_15_gram584_run32.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a03210518792769243)) = box17503_15_gram584_run40 := by decide +kernel

private def box17503_15_gram584_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram584_run40.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a29762))).map Grid.toRows)
private def box17503_15_gram584_run48 : Option (Grid 11) := box17503_15_gram584_run48Rows.map Grid.ofRows
private theorem box17503_15_gram584_run48_eq : (box17503_15_gram584_run40.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a974976297819276924391a29762)) = box17503_15_gram584_run48 := by decide +kernel

private def box17503_15_gram584_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram584_run48.bind (run row17503Orientation.signs 6 0xa52121a05120a21021a95087))).map Grid.toRows)
private def box17503_15_gram584_run56 : Option (Grid 11) := box17503_15_gram584_run56Rows.map Grid.ofRows
private theorem box17503_15_gram584_run56_eq : (box17503_15_gram584_run48.bind (run row17503Orientation.signs 6 0xa52121a05120a21021a95087)) = box17503_15_gram584_run56 := by decide +kernel

private theorem box17503_15_gram584_run : box17503_15_gram580_right.bind (run row17503Orientation.signs 62 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081) = box17503_15_gram584_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081 box17503_15_gram584_run0_eq (run_from_eq row17503Orientation.signs 8 46 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a871a85187a0879384708387a175a154a1 box17503_15_gram584_run8_eq (run_from_eq row17503Orientation.signs 8 38 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a8 box17503_15_gram584_run16_eq (run_from_eq row17503Orientation.signs 8 30 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183 box17503_15_gram584_run24_eq (run_from_eq row17503Orientation.signs 8 22 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a98032105187 box17503_15_gram584_run32_eq (run_from_eq row17503Orientation.signs 8 14 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a03210518792769243 box17503_15_gram584_run40_eq (run_from_eq row17503Orientation.signs 8 6 0xa52121a05120a21021a950879276a974976297819276924391a29762 box17503_15_gram584_run48_eq (box17503_15_gram584_run56_eq)))))))

def box17503_15_gram584 : Tree 11 := .close 62 0xa52121a05120a21021a950879276a974976297819276924391a2976272a142a1a25121a0321051879276924375a142a1a251725121a0a9803210518775a19781a2514251904121a051879183904375a174a140a17451a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081
private theorem box17503_15_gram584_checked : box17503_15_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram580_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram584_run (by decide +kernel)

def box17503_15_gram580 : Tree 11 := .split 0 0x0 8 10 (-90587810997658) box17503_15_gram581 box17503_15_gram584
private theorem box17503_15_gram580_checked : box17503_15_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram578_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram580_run box17503_15_gram580_left_eq box17503_15_gram580_right_eq box17503_15_gram581_checked box17503_15_gram584_checked

def box17503_15_gram578 : Tree 11 := .split 6 0x518353a8a083a38184318031 1 10 (41473249224938) box17503_15_gram579 box17503_15_gram580
private theorem box17503_15_gram578_checked : box17503_15_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram576_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram578_run box17503_15_gram578_left_eq box17503_15_gram578_right_eq box17503_15_gram579_checked box17503_15_gram580_checked

def box17503_15_gram576 : Tree 11 := .split 2 0x53a8a381 1 8 (177226635255925) box17503_15_gram577 box17503_15_gram578
private theorem box17503_15_gram576_checked : box17503_15_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram575_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram576_run box17503_15_gram576_left_eq box17503_15_gram576_right_eq box17503_15_gram577_checked box17503_15_gram578_checked

private theorem box17503_15_gram585_run : box17503_15_gram575_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram575_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram575_right

private def box17503_15_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram575_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram585_left : Option (Grid 11) := box17503_15_gram585_leftRows.map Grid.ofRows
private theorem box17503_15_gram585_left_eq : splitChild? row17503Orientation.signs box17503_15_gram575_right 0 0 1 8 (177226635255925) false = box17503_15_gram585_left := by decide +kernel

private def box17503_15_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram575_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram585_right : Option (Grid 11) := box17503_15_gram585_rightRows.map Grid.ofRows
private theorem box17503_15_gram585_right_eq : splitChild? row17503Orientation.signs box17503_15_gram575_right 0 0 1 8 (177226635255925) true = box17503_15_gram585_right := by decide +kernel

private def box17503_15_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram585_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_15_gram586_run0 : Option (Grid 11) := box17503_15_gram586_run0Rows.map Grid.ofRows
private theorem box17503_15_gram586_run0_eq : (box17503_15_gram585_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_15_gram586_run0 := by decide +kernel

private theorem box17503_15_gram586_run : box17503_15_gram585_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_15_gram586_run0 :=
  box17503_15_gram586_run0_eq

def box17503_15_gram586 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_15_gram586_checked : box17503_15_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram585_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram586_run (by decide +kernel)

private def box17503_15_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram585_right.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381a08175a871a851a881a7a187a08791835183708387a153a871a887a3a3818031))).map Grid.toRows)
private def box17503_15_gram587_run0 : Option (Grid 11) := box17503_15_gram587_run0Rows.map Grid.ofRows
private theorem box17503_15_gram587_run0_eq : (box17503_15_gram585_right.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381a08175a871a851a881a7a187a08791835183708387a153a871a887a3a3818031)) = box17503_15_gram587_run0 := by decide +kernel

private def box17503_15_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram587_run0.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381a08175a871a851a881a7a187a0879183))).map Grid.toRows)
private def box17503_15_gram587_run8 : Option (Grid 11) := box17503_15_gram587_run8Rows.map Grid.ofRows
private theorem box17503_15_gram587_run8_eq : (box17503_15_gram587_run0.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381a08175a871a851a881a7a187a0879183)) = box17503_15_gram587_run8 := by decide +kernel

private def box17503_15_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram587_run8.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381))).map Grid.toRows)
private def box17503_15_gram587_run16 : Option (Grid 11) := box17503_15_gram587_run16Rows.map Grid.ofRows
private theorem box17503_15_gram587_run16_eq : (box17503_15_gram587_run8.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381)) = box17503_15_gram587_run16 := by decide +kernel

private def box17503_15_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram587_run16.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a0))).map Grid.toRows)
private def box17503_15_gram587_run24 : Option (Grid 11) := box17503_15_gram587_run24Rows.map Grid.ofRows
private theorem box17503_15_gram587_run24_eq : (box17503_15_gram587_run16.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a0)) = box17503_15_gram587_run24 := by decide +kernel

private def box17503_15_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram587_run24.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a1))).map Grid.toRows)
private def box17503_15_gram587_run32 : Option (Grid 11) := box17503_15_gram587_run32Rows.map Grid.ofRows
private theorem box17503_15_gram587_run32_eq : (box17503_15_gram587_run24.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a1)) = box17503_15_gram587_run32 := by decide +kernel

private def box17503_15_gram587_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram587_run32.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a8))).map Grid.toRows)
private def box17503_15_gram587_run40 : Option (Grid 11) := box17503_15_gram587_run40Rows.map Grid.ofRows
private theorem box17503_15_gram587_run40_eq : (box17503_15_gram587_run32.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a8)) = box17503_15_gram587_run40 := by decide +kernel

private def box17503_15_gram587_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram587_run40.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a1))).map Grid.toRows)
private def box17503_15_gram587_run48 : Option (Grid 11) := box17503_15_gram587_run48Rows.map Grid.ofRows
private theorem box17503_15_gram587_run48_eq : (box17503_15_gram587_run40.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a1)) = box17503_15_gram587_run48 := by decide +kernel

private def box17503_15_gram587_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram587_run48.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0))).map Grid.toRows)
private def box17503_15_gram587_run56 : Option (Grid 11) := box17503_15_gram587_run56Rows.map Grid.ofRows
private theorem box17503_15_gram587_run56_eq : (box17503_15_gram587_run48.bind (run row17503Orientation.signs 8 0x729697a492a4a97474a142a19781a25172514251a92121a0)) = box17503_15_gram587_run56 := by decide +kernel

private def box17503_15_gram587_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram587_run56.bind (run row17503Orientation.signs 4 0x729697a492a4a974))).map Grid.toRows)
private def box17503_15_gram587_run64 : Option (Grid 11) := box17503_15_gram587_run64Rows.map Grid.ofRows
private theorem box17503_15_gram587_run64_eq : (box17503_15_gram587_run56.bind (run row17503Orientation.signs 4 0x729697a492a4a974)) = box17503_15_gram587_run64 := by decide +kernel

private theorem box17503_15_gram587_run : box17503_15_gram585_right.bind (run row17503Orientation.signs 68 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381a08175a871a851a881a7a187a08791835183708387a153a871a887a3a3818031) = box17503_15_gram587_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381a08175a871a851a881a7a187a08791835183708387a153a871a887a3a3818031 box17503_15_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381a08175a871a851a881a7a187a0879183 box17503_15_gram587_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381 box17503_15_gram587_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a0 box17503_15_gram587_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a1 box17503_15_gram587_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a8 box17503_15_gram587_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a1 box17503_15_gram587_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x729697a492a4a97474a142a19781a25172514251a92121a0 box17503_15_gram587_run56_eq (box17503_15_gram587_run64_eq))))))))

def box17503_15_gram587 : Tree 11 := .close 68 0x729697a492a4a97474a142a19781a25172514251a92121a0a1875187a087927672859183a08375a19781a371a251703182a021a075a871a881a75187a08793849183a08375a184a193814381a871a3717451a251703184a05187918387a175a184a154a140a19381a08175a871a851a881a7a187a08791835183708387a153a871a887a3a3818031
private theorem box17503_15_gram587_checked : box17503_15_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram585_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram587_run (by decide +kernel)

def box17503_15_gram585 : Tree 11 := .split 0 0x0 1 8 (177226635255925) box17503_15_gram586 box17503_15_gram587
private theorem box17503_15_gram585_checked : box17503_15_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram575_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram585_run box17503_15_gram585_left_eq box17503_15_gram585_right_eq box17503_15_gram586_checked box17503_15_gram587_checked

def box17503_15_gram575 : Tree 11 := .split 0 0x0 8 10 (-78309170554478) box17503_15_gram576 box17503_15_gram585
private theorem box17503_15_gram575_checked : box17503_15_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram571_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram575_run box17503_15_gram575_left_eq box17503_15_gram575_right_eq box17503_15_gram576_checked box17503_15_gram585_checked

def box17503_15_gram571 : Tree 11 := .split 0 0x0 1 10 (29194608781758) box17503_15_gram572 box17503_15_gram575
private theorem box17503_15_gram571_checked : box17503_15_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram565_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram571_run box17503_15_gram571_left_eq box17503_15_gram571_right_eq box17503_15_gram572_checked box17503_15_gram575_checked

def box17503_15_gram565 : Tree 11 := .split 0 0x0 1 8 (153357695525573) box17503_15_gram566 box17503_15_gram571
private theorem box17503_15_gram565_checked : box17503_15_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram564_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram565_run box17503_15_gram565_left_eq box17503_15_gram565_right_eq box17503_15_gram566_checked box17503_15_gram571_checked

private def box17503_15_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram564_right.bind (run row17503Orientation.signs 8 0xa831a38787a3a831a38787a3a38787a1))).map Grid.toRows)
private def box17503_15_gram588_run0 : Option (Grid 11) := box17503_15_gram588_run0Rows.map Grid.ofRows
private theorem box17503_15_gram588_run0_eq : (box17503_15_gram564_right.bind (run row17503Orientation.signs 8 0xa831a38787a3a831a38787a3a38787a1)) = box17503_15_gram588_run0 := by decide +kernel

private theorem box17503_15_gram588_run : box17503_15_gram564_right.bind (run row17503Orientation.signs 8 0xa831a38787a3a831a38787a3a38787a1) = box17503_15_gram588_run0 :=
  box17503_15_gram588_run0_eq

def box17503_15_gram588 : Tree 11 := .close 8 0xa831a38787a3a831a38787a3a38787a1
private theorem box17503_15_gram588_checked : box17503_15_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram564_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram588_run (by decide +kernel)

def box17503_15_gram564 : Tree 11 := .split 0 0x0 8 10 (-53751889668118) box17503_15_gram565 box17503_15_gram588
theorem box17503_15_gram564_checked : box17503_15_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram563_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram564_run box17503_15_gram564_left_eq box17503_15_gram564_right_eq box17503_15_gram565_checked box17503_15_gram588_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
