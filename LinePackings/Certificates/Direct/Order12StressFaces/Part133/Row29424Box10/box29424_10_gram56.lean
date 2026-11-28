module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds

/-! # Gram checks for row 29424 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram14_right.bind (run row29424Orientation.signs 4 0x6031617484627642))).map Grid.toRows)
private def box29424_10_gram56_run0 : Option (Grid 12) := box29424_10_gram56_run0Rows.map Grid.ofRows
private theorem box29424_10_gram56_run0_eq : (box29424_10_gram14_right.bind (run row29424Orientation.signs 4 0x6031617484627642)) = box29424_10_gram56_run0 := by decide +kernel

private theorem box29424_10_gram56_run : box29424_10_gram14_right.bind (run row29424Orientation.signs 4 0x6031617484627642) = box29424_10_gram56_run0 :=
  box29424_10_gram56_run0_eq

private def box29424_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram56_run0 0 0 0 8 (166867692188148) false).map Grid.toRows)
private def box29424_10_gram56_left : Option (Grid 12) := box29424_10_gram56_leftRows.map Grid.ofRows
private theorem box29424_10_gram56_left_eq : splitChild? row29424Orientation.signs box29424_10_gram56_run0 0 0 0 8 (166867692188148) false = box29424_10_gram56_left := by decide +kernel

private def box29424_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram56_run0 0 0 0 8 (166867692188148) true).map Grid.toRows)
private def box29424_10_gram56_right : Option (Grid 12) := box29424_10_gram56_rightRows.map Grid.ofRows
private theorem box29424_10_gram56_right_eq : splitChild? row29424Orientation.signs box29424_10_gram56_run0 0 0 0 8 (166867692188148) true = box29424_10_gram56_right := by decide +kernel

private def box29424_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram56_left.bind (run row29424Orientation.signs 3 0x814081308420))).map Grid.toRows)
private def box29424_10_gram57_run0 : Option (Grid 12) := box29424_10_gram57_run0Rows.map Grid.ofRows
private theorem box29424_10_gram57_run0_eq : (box29424_10_gram56_left.bind (run row29424Orientation.signs 3 0x814081308420)) = box29424_10_gram57_run0 := by decide +kernel

private theorem box29424_10_gram57_run : box29424_10_gram56_left.bind (run row29424Orientation.signs 3 0x814081308420) = box29424_10_gram57_run0 :=
  box29424_10_gram57_run0_eq

private def box29424_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram57_run0 0 0 2 4 (-63488359122207) false).map Grid.toRows)
private def box29424_10_gram57_left : Option (Grid 12) := box29424_10_gram57_leftRows.map Grid.ofRows
private theorem box29424_10_gram57_left_eq : splitChild? row29424Orientation.signs box29424_10_gram57_run0 0 0 2 4 (-63488359122207) false = box29424_10_gram57_left := by decide +kernel

private def box29424_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram57_run0 0 0 2 4 (-63488359122207) true).map Grid.toRows)
private def box29424_10_gram57_right : Option (Grid 12) := box29424_10_gram57_rightRows.map Grid.ofRows
private theorem box29424_10_gram57_right_eq : splitChild? row29424Orientation.signs box29424_10_gram57_run0 0 0 2 4 (-63488359122207) true = box29424_10_gram57_right := by decide +kernel

private def box29424_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram57_left.bind (run row29424Orientation.signs 32 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b763706276426042973290329281a9716321734071404230213081203210b397a1866174b763a672706276426042973291329281b32163216021734071404230213081203210b165a2846174706276426042913297407140423021308320b762706260429032942132402140423032109281b26132419731214021747340714070626042607476427042))).map Grid.toRows)
private def box29424_10_gram58_run0 : Option (Grid 12) := box29424_10_gram58_run0Rows.map Grid.ofRows
private theorem box29424_10_gram58_run0_eq : (box29424_10_gram57_left.bind (run row29424Orientation.signs 32 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b763706276426042973290329281a9716321734071404230213081203210b397a1866174b763a672706276426042973291329281b32163216021734071404230213081203210b165a2846174706276426042913297407140423021308320b762706260429032942132402140423032109281b26132419731214021747340714070626042607476427042)) = box29424_10_gram58_run0 := by decide +kernel

private def box29424_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram58_run0.bind (run row29424Orientation.signs 32 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b763706276426042973290329281a9716321734071404230213081203210b397a1866174b763a672706276426042973291329281b32163216021734071404230213081203210b165a284))).map Grid.toRows)
private def box29424_10_gram58_run32 : Option (Grid 12) := box29424_10_gram58_run32Rows.map Grid.ofRows
private theorem box29424_10_gram58_run32_eq : (box29424_10_gram58_run0.bind (run row29424Orientation.signs 32 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b763706276426042973290329281a9716321734071404230213081203210b397a1866174b763a672706276426042973291329281b32163216021734071404230213081203210b165a284)) = box29424_10_gram58_run32 := by decide +kernel

private def box29424_10_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram58_run32.bind (run row29424Orientation.signs 26 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b7637062764260429732))).map Grid.toRows)
private def box29424_10_gram58_run64 : Option (Grid 12) := box29424_10_gram58_run64Rows.map Grid.ofRows
private theorem box29424_10_gram58_run64_eq : (box29424_10_gram58_run32.bind (run row29424Orientation.signs 26 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b7637062764260429732)) = box29424_10_gram58_run64 := by decide +kernel

private theorem box29424_10_gram58_run : box29424_10_gram57_left.bind (run row29424Orientation.signs 90 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b763706276426042973290329281a9716321734071404230213081203210b397a1866174b763a672706276426042973291329281b32163216021734071404230213081203210b165a2846174706276426042913297407140423021308320b762706260429032942132402140423032109281b26132419731214021747340714070626042607476427042) = box29424_10_gram58_run64 :=
  run_from_eq row29424Orientation.signs 32 58 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b763706276426042973290329281a9716321734071404230213081203210b397a1866174b763a672706276426042973291329281b32163216021734071404230213081203210b165a2846174706276426042913297407140423021308320b762706260429032942132402140423032109281b26132419731214021747340714070626042607476427042 box29424_10_gram58_run0_eq (run_from_eq row29424Orientation.signs 32 26 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b763706276426042973290329281a9716321734071404230213081203210b397a1866174b763a672706276426042973291329281b32163216021734071404230213081203210b165a284 box29424_10_gram58_run32_eq (box29424_10_gram58_run64_eq))

def box29424_10_gram58 : Tree 12 := .close 90 0xa186a1b56174ba73a673b763b163764286216321a37073404230213081203210a398a098b39761749073b763706276426042973290329281a9716321734071404230213081203210b397a1866174b763a672706276426042973291329281b32163216021734071404230213081203210b165a2846174706276426042913297407140423021308320b762706260429032942132402140423032109281b26132419731214021747340714070626042607476427042
private theorem box29424_10_gram58_checked : box29424_10_gram58.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram58_run (by decide +kernel)

private def box29424_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram57_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_10_gram59_run0 : Option (Grid 12) := box29424_10_gram59_run0Rows.map Grid.ofRows
private theorem box29424_10_gram59_run0_eq : (box29424_10_gram57_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_10_gram59_run0 := by decide +kernel

private theorem box29424_10_gram59_run : box29424_10_gram57_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_10_gram59_run0 :=
  box29424_10_gram59_run0_eq

def box29424_10_gram59 : Tree 12 := .close 1 0x7642
private theorem box29424_10_gram59_checked : box29424_10_gram59.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram59_run (by decide +kernel)

def box29424_10_gram57 : Tree 12 := .split 3 0x814081308420 2 4 (-63488359122207) box29424_10_gram58 box29424_10_gram59
private theorem box29424_10_gram57_checked : box29424_10_gram57.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram57_run box29424_10_gram57_left_eq box29424_10_gram57_right_eq box29424_10_gram58_checked box29424_10_gram59_checked

private theorem box29424_10_gram60_run : box29424_10_gram56_right.bind (run row29424Orientation.signs 0 0x0) = box29424_10_gram56_right :=
  run_from_zero row29424Orientation.signs 0 box29424_10_gram56_right

private def box29424_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram56_right 0 0 2 4 (-63488359122207) false).map Grid.toRows)
private def box29424_10_gram60_left : Option (Grid 12) := box29424_10_gram60_leftRows.map Grid.ofRows
private theorem box29424_10_gram60_left_eq : splitChild? row29424Orientation.signs box29424_10_gram56_right 0 0 2 4 (-63488359122207) false = box29424_10_gram60_left := by decide +kernel

private def box29424_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram56_right 0 0 2 4 (-63488359122207) true).map Grid.toRows)
private def box29424_10_gram60_right : Option (Grid 12) := box29424_10_gram60_rightRows.map Grid.ofRows
private theorem box29424_10_gram60_right_eq : splitChild? row29424Orientation.signs box29424_10_gram56_right 0 0 2 4 (-63488359122207) true = box29424_10_gram60_right := by decide +kernel

private def box29424_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram60_left.bind (run row29424Orientation.signs 32 0xa15252a1a2615261a6512130321065b9a198a687a28761749543a972a67296728742764297328732913281329281952194215421874073408140714042308130213084203210a2847062764260429132803292815261973152314230813021308420832032109132803292815471324021404230813083203210324121402174714070626042607476427042))).map Grid.toRows)
private def box29424_10_gram61_run0 : Option (Grid 12) := box29424_10_gram61_run0Rows.map Grid.ofRows
private theorem box29424_10_gram61_run0_eq : (box29424_10_gram60_left.bind (run row29424Orientation.signs 32 0xa15252a1a2615261a6512130321065b9a198a687a28761749543a972a67296728742764297328732913281329281952194215421874073408140714042308130213084203210a2847062764260429132803292815261973152314230813021308420832032109132803292815471324021404230813083203210324121402174714070626042607476427042)) = box29424_10_gram61_run0 := by decide +kernel

private def box29424_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram61_run0.bind (run row29424Orientation.signs 32 0xa15252a1a2615261a6512130321065b9a198a687a28761749543a972a67296728742764297328732913281329281952194215421874073408140714042308130213084203210a28470627642))).map Grid.toRows)
private def box29424_10_gram61_run32 : Option (Grid 12) := box29424_10_gram61_run32Rows.map Grid.ofRows
private theorem box29424_10_gram61_run32_eq : (box29424_10_gram61_run0.bind (run row29424Orientation.signs 32 0xa15252a1a2615261a6512130321065b9a198a687a28761749543a972a67296728742764297328732913281329281952194215421874073408140714042308130213084203210a28470627642)) = box29424_10_gram61_run32 := by decide +kernel

private def box29424_10_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram61_run32.bind (run row29424Orientation.signs 6 0xa15252a1a2615261a6512130))).map Grid.toRows)
private def box29424_10_gram61_run64 : Option (Grid 12) := box29424_10_gram61_run64Rows.map Grid.ofRows
private theorem box29424_10_gram61_run64_eq : (box29424_10_gram61_run32.bind (run row29424Orientation.signs 6 0xa15252a1a2615261a6512130)) = box29424_10_gram61_run64 := by decide +kernel

private theorem box29424_10_gram61_run : box29424_10_gram60_left.bind (run row29424Orientation.signs 70 0xa15252a1a2615261a6512130321065b9a198a687a28761749543a972a67296728742764297328732913281329281952194215421874073408140714042308130213084203210a2847062764260429132803292815261973152314230813021308420832032109132803292815471324021404230813083203210324121402174714070626042607476427042) = box29424_10_gram61_run64 :=
  run_from_eq row29424Orientation.signs 32 38 0xa15252a1a2615261a6512130321065b9a198a687a28761749543a972a67296728742764297328732913281329281952194215421874073408140714042308130213084203210a2847062764260429132803292815261973152314230813021308420832032109132803292815471324021404230813083203210324121402174714070626042607476427042 box29424_10_gram61_run0_eq (run_from_eq row29424Orientation.signs 32 6 0xa15252a1a2615261a6512130321065b9a198a687a28761749543a972a67296728742764297328732913281329281952194215421874073408140714042308130213084203210a28470627642 box29424_10_gram61_run32_eq (box29424_10_gram61_run64_eq))

def box29424_10_gram61 : Tree 12 := .close 70 0xa15252a1a2615261a6512130321065b9a198a687a28761749543a972a67296728742764297328732913281329281952194215421874073408140714042308130213084203210a2847062764260429132803292815261973152314230813021308420832032109132803292815471324021404230813083203210324121402174714070626042607476427042
private theorem box29424_10_gram61_checked : box29424_10_gram61.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram61_run (by decide +kernel)

private def box29424_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram60_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_10_gram62_run0 : Option (Grid 12) := box29424_10_gram62_run0Rows.map Grid.ofRows
private theorem box29424_10_gram62_run0_eq : (box29424_10_gram60_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_10_gram62_run0 := by decide +kernel

private theorem box29424_10_gram62_run : box29424_10_gram60_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_10_gram62_run0 :=
  box29424_10_gram62_run0_eq

def box29424_10_gram62 : Tree 12 := .close 1 0x7642
private theorem box29424_10_gram62_checked : box29424_10_gram62.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram62_run (by decide +kernel)

def box29424_10_gram60 : Tree 12 := .split 0 0x0 2 4 (-63488359122207) box29424_10_gram61 box29424_10_gram62
private theorem box29424_10_gram60_checked : box29424_10_gram60.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram60_run box29424_10_gram60_left_eq box29424_10_gram60_right_eq box29424_10_gram61_checked box29424_10_gram62_checked

def box29424_10_gram56 : Tree 12 := .split 4 0x6031617484627642 0 8 (166867692188148) box29424_10_gram57 box29424_10_gram60
theorem box29424_10_gram56_checked : box29424_10_gram56.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram56_run box29424_10_gram56_left_eq box29424_10_gram56_right_eq box29424_10_gram57_checked box29424_10_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
