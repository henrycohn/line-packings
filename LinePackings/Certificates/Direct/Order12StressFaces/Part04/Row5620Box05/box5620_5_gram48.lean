module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box05.Bounds

/-! # Gram checks for row 5620 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram0_right.bind (run row5620Orientation.signs 8 0x3210916221306032326172302130321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5620_5_gram48_run0 : Option (Grid 12) := box5620_5_gram48_run0Rows.map Grid.ofRows
private theorem box5620_5_gram48_run0_eq : (box5620_5_gram0_right.bind (run row5620Orientation.signs 8 0x3210916221306032326172302130321021303210326121303210326121303210326121303210)) = box5620_5_gram48_run0 := by decide +kernel

private def box5620_5_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram48_run0.bind (run row5620Orientation.signs 8 0x32109162213060323261723021303210213032103261))).map Grid.toRows)
private def box5620_5_gram48_run8 : Option (Grid 12) := box5620_5_gram48_run8Rows.map Grid.ofRows
private theorem box5620_5_gram48_run8_eq : (box5620_5_gram48_run0.bind (run row5620Orientation.signs 8 0x32109162213060323261723021303210213032103261)) = box5620_5_gram48_run8 := by decide +kernel

private def box5620_5_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram48_run8.bind (run row5620Orientation.signs 3 0x321091622130))).map Grid.toRows)
private def box5620_5_gram48_run16 : Option (Grid 12) := box5620_5_gram48_run16Rows.map Grid.ofRows
private theorem box5620_5_gram48_run16_eq : (box5620_5_gram48_run8.bind (run row5620Orientation.signs 3 0x321091622130)) = box5620_5_gram48_run16 := by decide +kernel

private theorem box5620_5_gram48_run : box5620_5_gram0_right.bind (run row5620Orientation.signs 19 0x3210916221306032326172302130321021303210326121303210326121303210326121303210) = box5620_5_gram48_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x3210916221306032326172302130321021303210326121303210326121303210326121303210 box5620_5_gram48_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x32109162213060323261723021303210213032103261 box5620_5_gram48_run8_eq (box5620_5_gram48_run16_eq))

private def box5620_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram48_run16 0 0 1 9 (106011237598633) false).map Grid.toRows)
private def box5620_5_gram48_left : Option (Grid 12) := box5620_5_gram48_leftRows.map Grid.ofRows
private theorem box5620_5_gram48_left_eq : splitChild? row5620Orientation.signs box5620_5_gram48_run16 0 0 1 9 (106011237598633) false = box5620_5_gram48_left := by decide +kernel

private def box5620_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram48_run16 0 0 1 9 (106011237598633) true).map Grid.toRows)
private def box5620_5_gram48_right : Option (Grid 12) := box5620_5_gram48_rightRows.map Grid.ofRows
private theorem box5620_5_gram48_right_eq : splitChild? row5620Orientation.signs box5620_5_gram48_run16 0 0 1 9 (106011237598633) true = box5620_5_gram48_right := by decide +kernel

private theorem box5620_5_gram49_run : box5620_5_gram48_left.bind (run row5620Orientation.signs 0 0x0) = box5620_5_gram48_left :=
  run_from_zero row5620Orientation.signs 0 box5620_5_gram48_left

private def box5620_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram48_left 0 0 3 9 (-128408576941585) false).map Grid.toRows)
private def box5620_5_gram49_left : Option (Grid 12) := box5620_5_gram49_leftRows.map Grid.ofRows
private theorem box5620_5_gram49_left_eq : splitChild? row5620Orientation.signs box5620_5_gram48_left 0 0 3 9 (-128408576941585) false = box5620_5_gram49_left := by decide +kernel

private def box5620_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram48_left 0 0 3 9 (-128408576941585) true).map Grid.toRows)
private def box5620_5_gram49_right : Option (Grid 12) := box5620_5_gram49_rightRows.map Grid.ofRows
private theorem box5620_5_gram49_right_eq : splitChild? row5620Orientation.signs box5620_5_gram48_left 0 0 3 9 (-128408576941585) true = box5620_5_gram49_right := by decide +kernel

private def box5620_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram49_left.bind (run row5620Orientation.signs 2 0x90739843))).map Grid.toRows)
private def box5620_5_gram50_run0 : Option (Grid 12) := box5620_5_gram50_run0Rows.map Grid.ofRows
private theorem box5620_5_gram50_run0_eq : (box5620_5_gram49_left.bind (run row5620Orientation.signs 2 0x90739843)) = box5620_5_gram50_run0 := by decide +kernel

private theorem box5620_5_gram50_run : box5620_5_gram49_left.bind (run row5620Orientation.signs 2 0x90739843) = box5620_5_gram50_run0 :=
  box5620_5_gram50_run0_eq

private def box5620_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram50_run0 0 0 7 9 (-65738790323292) false).map Grid.toRows)
private def box5620_5_gram50_left : Option (Grid 12) := box5620_5_gram50_leftRows.map Grid.ofRows
private theorem box5620_5_gram50_left_eq : splitChild? row5620Orientation.signs box5620_5_gram50_run0 0 0 7 9 (-65738790323292) false = box5620_5_gram50_left := by decide +kernel

private def box5620_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram50_run0 0 0 7 9 (-65738790323292) true).map Grid.toRows)
private def box5620_5_gram50_right : Option (Grid 12) := box5620_5_gram50_rightRows.map Grid.ofRows
private theorem box5620_5_gram50_right_eq : splitChild? row5620Orientation.signs box5620_5_gram50_run0 0 0 7 9 (-65738790323292) true = box5620_5_gram50_right := by decide +kernel

private theorem box5620_5_gram51_run : box5620_5_gram50_left.bind (run row5620Orientation.signs 0 0x0) = box5620_5_gram50_left :=
  run_from_zero row5620Orientation.signs 0 box5620_5_gram50_left

private def box5620_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram50_left 0 0 1 9 (62497395918159) false).map Grid.toRows)
private def box5620_5_gram51_left : Option (Grid 12) := box5620_5_gram51_leftRows.map Grid.ofRows
private theorem box5620_5_gram51_left_eq : splitChild? row5620Orientation.signs box5620_5_gram50_left 0 0 1 9 (62497395918159) false = box5620_5_gram51_left := by decide +kernel

private def box5620_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram50_left 0 0 1 9 (62497395918159) true).map Grid.toRows)
private def box5620_5_gram51_right : Option (Grid 12) := box5620_5_gram51_rightRows.map Grid.ofRows
private theorem box5620_5_gram51_right_eq : splitChild? row5620Orientation.signs box5620_5_gram50_left 0 0 1 9 (62497395918159) true = box5620_5_gram51_right := by decide +kernel

private theorem box5620_5_gram52_run : box5620_5_gram51_left.bind (run row5620Orientation.signs 0 0x0) = box5620_5_gram51_left :=
  run_from_zero row5620Orientation.signs 0 box5620_5_gram51_left

private def box5620_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram51_left 0 0 3 9 (-167206537760848) false).map Grid.toRows)
private def box5620_5_gram52_left : Option (Grid 12) := box5620_5_gram52_leftRows.map Grid.ofRows
private theorem box5620_5_gram52_left_eq : splitChild? row5620Orientation.signs box5620_5_gram51_left 0 0 3 9 (-167206537760848) false = box5620_5_gram52_left := by decide +kernel

private def box5620_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram51_left 0 0 3 9 (-167206537760848) true).map Grid.toRows)
private def box5620_5_gram52_right : Option (Grid 12) := box5620_5_gram52_rightRows.map Grid.ofRows
private theorem box5620_5_gram52_right_eq : splitChild? row5620Orientation.signs box5620_5_gram51_left 0 0 3 9 (-167206537760848) true = box5620_5_gram52_right := by decide +kernel

private def box5620_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram52_left.bind (run row5620Orientation.signs 2 0x90739063))).map Grid.toRows)
private def box5620_5_gram53_run0 : Option (Grid 12) := box5620_5_gram53_run0Rows.map Grid.ofRows
private theorem box5620_5_gram53_run0_eq : (box5620_5_gram52_left.bind (run row5620Orientation.signs 2 0x90739063)) = box5620_5_gram53_run0 := by decide +kernel

private theorem box5620_5_gram53_run : box5620_5_gram52_left.bind (run row5620Orientation.signs 2 0x90739063) = box5620_5_gram53_run0 :=
  box5620_5_gram53_run0_eq

private def box5620_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram53_run0 0 0 7 9 (-89982520902080) false).map Grid.toRows)
private def box5620_5_gram53_left : Option (Grid 12) := box5620_5_gram53_leftRows.map Grid.ofRows
private theorem box5620_5_gram53_left_eq : splitChild? row5620Orientation.signs box5620_5_gram53_run0 0 0 7 9 (-89982520902080) false = box5620_5_gram53_left := by decide +kernel

private def box5620_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram53_run0 0 0 7 9 (-89982520902080) true).map Grid.toRows)
private def box5620_5_gram53_right : Option (Grid 12) := box5620_5_gram53_rightRows.map Grid.ofRows
private theorem box5620_5_gram53_right_eq : splitChild? row5620Orientation.signs box5620_5_gram53_run0 0 0 7 9 (-89982520902080) true = box5620_5_gram53_right := by decide +kernel

private def box5620_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram53_left.bind (run row5620Orientation.signs 8 0xa097a295a173a06395a2a697a397a2977196907676937290))).map Grid.toRows)
private def box5620_5_gram54_run0 : Option (Grid 12) := box5620_5_gram54_run0Rows.map Grid.ofRows
private theorem box5620_5_gram54_run0_eq : (box5620_5_gram53_left.bind (run row5620Orientation.signs 8 0xa097a295a173a06395a2a697a397a2977196907676937290)) = box5620_5_gram54_run0 := by decide +kernel

private def box5620_5_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram54_run0.bind (run row5620Orientation.signs 4 0xa097a295a173a063))).map Grid.toRows)
private def box5620_5_gram54_run8 : Option (Grid 12) := box5620_5_gram54_run8Rows.map Grid.ofRows
private theorem box5620_5_gram54_run8_eq : (box5620_5_gram54_run0.bind (run row5620Orientation.signs 4 0xa097a295a173a063)) = box5620_5_gram54_run8 := by decide +kernel

private theorem box5620_5_gram54_run : box5620_5_gram53_left.bind (run row5620Orientation.signs 12 0xa097a295a173a06395a2a697a397a2977196907676937290) = box5620_5_gram54_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa097a295a173a06395a2a697a397a2977196907676937290 box5620_5_gram54_run0_eq (box5620_5_gram54_run8_eq)

private def box5620_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram54_run8 0 0 1 9 (38859984728412) false).map Grid.toRows)
private def box5620_5_gram54_left : Option (Grid 12) := box5620_5_gram54_leftRows.map Grid.ofRows
private theorem box5620_5_gram54_left_eq : splitChild? row5620Orientation.signs box5620_5_gram54_run8 0 0 1 9 (38859984728412) false = box5620_5_gram54_left := by decide +kernel

private def box5620_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram54_run8 0 0 1 9 (38859984728412) true).map Grid.toRows)
private def box5620_5_gram54_right : Option (Grid 12) := box5620_5_gram54_rightRows.map Grid.ofRows
private theorem box5620_5_gram54_right_eq : splitChild? row5620Orientation.signs box5620_5_gram54_run8 0 0 1 9 (38859984728412) true = box5620_5_gram54_right := by decide +kernel

private def box5620_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram54_left.bind (run row5620Orientation.signs 8 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190))).map Grid.toRows)
private def box5620_5_gram55_run0 : Option (Grid 12) := box5620_5_gram55_run0Rows.map Grid.ofRows
private theorem box5620_5_gram55_run0_eq : (box5620_5_gram54_left.bind (run row5620Orientation.signs 8 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190)) = box5620_5_gram55_run0 := by decide +kernel

private def box5620_5_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram55_run0.bind (run row5620Orientation.signs 8 0x907595a275a250a27592a0929572a2917590729072a9a197))).map Grid.toRows)
private def box5620_5_gram55_run8 : Option (Grid 12) := box5620_5_gram55_run8Rows.map Grid.ofRows
private theorem box5620_5_gram55_run8_eq : (box5620_5_gram55_run0.bind (run row5620Orientation.signs 8 0x907595a275a250a27592a0929572a2917590729072a9a197)) = box5620_5_gram55_run8 := by decide +kernel

private def box5620_5_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram55_run8.bind (run row5620Orientation.signs 4 0x907595a275a250a2))).map Grid.toRows)
private def box5620_5_gram55_run16 : Option (Grid 12) := box5620_5_gram55_run16Rows.map Grid.ofRows
private theorem box5620_5_gram55_run16_eq : (box5620_5_gram55_run8.bind (run row5620Orientation.signs 4 0x907595a275a250a2)) = box5620_5_gram55_run16 := by decide +kernel

private theorem box5620_5_gram55_run : box5620_5_gram54_left.bind (run row5620Orientation.signs 20 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190) = box5620_5_gram55_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190 box5620_5_gram55_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x907595a275a250a27592a0929572a2917590729072a9a197 box5620_5_gram55_run8_eq (box5620_5_gram55_run16_eq))

def box5620_5_gram55 : Tree 12 := .close 20 0x907595a275a250a27592a0929572a2917590729072a9a1977196a29595a250a2a092a29192612190
private theorem box5620_5_gram55_checked : box5620_5_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram55_run (by decide +kernel)

private def box5620_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram54_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_5_gram56_run0 : Option (Grid 12) := box5620_5_gram56_run0Rows.map Grid.ofRows
private theorem box5620_5_gram56_run0_eq : (box5620_5_gram54_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_5_gram56_run0 := by decide +kernel

private theorem box5620_5_gram56_run : box5620_5_gram54_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_5_gram56_run0 :=
  box5620_5_gram56_run0_eq

def box5620_5_gram56 : Tree 12 := .close 1 0x9031
private theorem box5620_5_gram56_checked : box5620_5_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram56_run (by decide +kernel)

def box5620_5_gram54 : Tree 12 := .split 12 0xa097a295a173a06395a2a697a397a2977196907676937290 1 9 (38859984728412) box5620_5_gram55 box5620_5_gram56
private theorem box5620_5_gram54_checked : box5620_5_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram54_run box5620_5_gram54_left_eq box5620_5_gram54_right_eq box5620_5_gram55_checked box5620_5_gram56_checked

private def box5620_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram53_right.bind (run row5620Orientation.signs 8 0x72a5759095a25092a29797637290907676939073))).map Grid.toRows)
private def box5620_5_gram57_run0 : Option (Grid 12) := box5620_5_gram57_run0Rows.map Grid.ofRows
private theorem box5620_5_gram57_run0_eq : (box5620_5_gram53_right.bind (run row5620Orientation.signs 8 0x72a5759095a25092a29797637290907676939073)) = box5620_5_gram57_run0 := by decide +kernel

private def box5620_5_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram57_run0.bind (run row5620Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5620_5_gram57_run8 : Option (Grid 12) := box5620_5_gram57_run8Rows.map Grid.ofRows
private theorem box5620_5_gram57_run8_eq : (box5620_5_gram57_run0.bind (run row5620Orientation.signs 2 0x72a57590)) = box5620_5_gram57_run8 := by decide +kernel

private theorem box5620_5_gram57_run : box5620_5_gram53_right.bind (run row5620Orientation.signs 10 0x72a5759095a25092a29797637290907676939073) = box5620_5_gram57_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x72a5759095a25092a29797637290907676939073 box5620_5_gram57_run0_eq (box5620_5_gram57_run8_eq)

def box5620_5_gram57 : Tree 12 := .close 10 0x72a5759095a25092a29797637290907676939073
private theorem box5620_5_gram57_checked : box5620_5_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram57_run (by decide +kernel)

def box5620_5_gram53 : Tree 12 := .split 2 0x90739063 7 9 (-89982520902080) box5620_5_gram54 box5620_5_gram57
private theorem box5620_5_gram53_checked : box5620_5_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram52_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram53_run box5620_5_gram53_left_eq box5620_5_gram53_right_eq box5620_5_gram54_checked box5620_5_gram57_checked

private def box5620_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram52_right.bind (run row5620Orientation.signs 3 0x719676939063))).map Grid.toRows)
private def box5620_5_gram58_run0 : Option (Grid 12) := box5620_5_gram58_run0Rows.map Grid.ofRows
private theorem box5620_5_gram58_run0_eq : (box5620_5_gram52_right.bind (run row5620Orientation.signs 3 0x719676939063)) = box5620_5_gram58_run0 := by decide +kernel

private theorem box5620_5_gram58_run : box5620_5_gram52_right.bind (run row5620Orientation.signs 3 0x719676939063) = box5620_5_gram58_run0 :=
  box5620_5_gram58_run0_eq

private def box5620_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram58_run0 0 0 7 9 (-89116408366095) false).map Grid.toRows)
private def box5620_5_gram58_left : Option (Grid 12) := box5620_5_gram58_leftRows.map Grid.ofRows
private theorem box5620_5_gram58_left_eq : splitChild? row5620Orientation.signs box5620_5_gram58_run0 0 0 7 9 (-89116408366095) false = box5620_5_gram58_left := by decide +kernel

private def box5620_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram58_run0 0 0 7 9 (-89116408366095) true).map Grid.toRows)
private def box5620_5_gram58_right : Option (Grid 12) := box5620_5_gram58_rightRows.map Grid.ofRows
private theorem box5620_5_gram58_right_eq : splitChild? row5620Orientation.signs box5620_5_gram58_run0 0 0 7 9 (-89116408366095) true = box5620_5_gram58_right := by decide +kernel

private def box5620_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram58_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a29595a2a291a173a397))).map Grid.toRows)
private def box5620_5_gram59_run0 : Option (Grid 12) := box5620_5_gram59_run0Rows.map Grid.ofRows
private theorem box5620_5_gram59_run0_eq : (box5620_5_gram58_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a29595a2a291a173a397)) = box5620_5_gram59_run0 := by decide +kernel

private def box5620_5_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram59_run0.bind (run row5620Orientation.signs 3 0xa29595a2a295))).map Grid.toRows)
private def box5620_5_gram59_run8 : Option (Grid 12) := box5620_5_gram59_run8Rows.map Grid.ofRows
private theorem box5620_5_gram59_run8_eq : (box5620_5_gram59_run0.bind (run row5620Orientation.signs 3 0xa29595a2a295)) = box5620_5_gram59_run8 := by decide +kernel

private theorem box5620_5_gram59_run : box5620_5_gram58_left.bind (run row5620Orientation.signs 11 0xa29595a2a29595a2a29595a2a29595a2a291a173a397) = box5620_5_gram59_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a2a29595a2a29595a2a29595a2a291a173a397 box5620_5_gram59_run0_eq (box5620_5_gram59_run8_eq)

private def box5620_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram59_run8 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5620_5_gram59_left : Option (Grid 12) := box5620_5_gram59_leftRows.map Grid.ofRows
private theorem box5620_5_gram59_left_eq : splitChild? row5620Orientation.signs box5620_5_gram59_run8 0 0 1 9 (40740475077922) false = box5620_5_gram59_left := by decide +kernel

private def box5620_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram59_run8 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5620_5_gram59_right : Option (Grid 12) := box5620_5_gram59_rightRows.map Grid.ofRows
private theorem box5620_5_gram59_right_eq : splitChild? row5620Orientation.signs box5620_5_gram59_run8 0 0 1 9 (40740475077922) true = box5620_5_gram59_right := by decide +kernel

private def box5620_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram59_left.bind (run row5620Orientation.signs 8 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190))).map Grid.toRows)
private def box5620_5_gram60_run0 : Option (Grid 12) := box5620_5_gram60_run0Rows.map Grid.ofRows
private theorem box5620_5_gram60_run0_eq : (box5620_5_gram59_left.bind (run row5620Orientation.signs 8 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190)) = box5620_5_gram60_run0 := by decide +kernel

private def box5620_5_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram60_run0.bind (run row5620Orientation.signs 8 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196))).map Grid.toRows)
private def box5620_5_gram60_run8 : Option (Grid 12) := box5620_5_gram60_run8Rows.map Grid.ofRows
private theorem box5620_5_gram60_run8_eq : (box5620_5_gram60_run0.bind (run row5620Orientation.signs 8 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196)) = box5620_5_gram60_run8 := by decide +kernel

private def box5620_5_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram60_run8.bind (run row5620Orientation.signs 8 0x973272919261972121303210329772a5a2957293))).map Grid.toRows)
private def box5620_5_gram60_run16 : Option (Grid 12) := box5620_5_gram60_run16Rows.map Grid.ofRows
private theorem box5620_5_gram60_run16_eq : (box5620_5_gram60_run8.bind (run row5620Orientation.signs 8 0x973272919261972121303210329772a5a2957293)) = box5620_5_gram60_run16 := by decide +kernel

private def box5620_5_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram60_run16.bind (run row5620Orientation.signs 2 0x97327291))).map Grid.toRows)
private def box5620_5_gram60_run24 : Option (Grid 12) := box5620_5_gram60_run24Rows.map Grid.ofRows
private theorem box5620_5_gram60_run24_eq : (box5620_5_gram60_run16.bind (run row5620Orientation.signs 2 0x97327291)) = box5620_5_gram60_run24 := by decide +kernel

private theorem box5620_5_gram60_run : box5620_5_gram59_left.bind (run row5620Orientation.signs 26 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190) = box5620_5_gram60_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190 box5620_5_gram60_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196 box5620_5_gram60_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x973272919261972121303210329772a5a2957293 box5620_5_gram60_run16_eq (box5620_5_gram60_run24_eq)))

def box5620_5_gram60 : Tree 12 := .close 26 0x973272919261972121303210329772a5a295729395a2a2919261759021903210a1977196a29595a250626032a291926132612190
private theorem box5620_5_gram60_checked : box5620_5_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram59_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram60_run (by decide +kernel)

private def box5620_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram59_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194))).map Grid.toRows)
private def box5620_5_gram61_run0 : Option (Grid 12) := box5620_5_gram61_run0Rows.map Grid.ofRows
private theorem box5620_5_gram61_run0_eq : (box5620_5_gram59_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194)) = box5620_5_gram61_run0 := by decide +kernel

private theorem box5620_5_gram61_run : box5620_5_gram59_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194) = box5620_5_gram61_run0 :=
  box5620_5_gram61_run0_eq

private def box5620_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram61_run0 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5620_5_gram61_left : Option (Grid 12) := box5620_5_gram61_leftRows.map Grid.ofRows
private theorem box5620_5_gram61_left_eq : splitChild? row5620Orientation.signs box5620_5_gram61_run0 0 0 3 9 (-147807557351217) false = box5620_5_gram61_left := by decide +kernel

private def box5620_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram61_run0 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5620_5_gram61_right : Option (Grid 12) := box5620_5_gram61_rightRows.map Grid.ofRows
private theorem box5620_5_gram61_right_eq : splitChild? row5620Orientation.signs box5620_5_gram61_run0 0 0 3 9 (-147807557351217) true = box5620_5_gram61_right := by decide +kernel

private def box5620_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram61_left.bind (run row5620Orientation.signs 8 0x834242913261924143212130321083968294219442838291429132619841429032108162829140912190839681949073906398434391))).map Grid.toRows)
private def box5620_5_gram62_run0 : Option (Grid 12) := box5620_5_gram62_run0Rows.map Grid.ofRows
private theorem box5620_5_gram62_run0_eq : (box5620_5_gram61_left.bind (run row5620Orientation.signs 8 0x834242913261924143212130321083968294219442838291429132619841429032108162829140912190839681949073906398434391)) = box5620_5_gram62_run0 := by decide +kernel

private def box5620_5_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram62_run0.bind (run row5620Orientation.signs 8 0x8342429132619241432121303210839682942194428382914291326198414290321081628291))).map Grid.toRows)
private def box5620_5_gram62_run8 : Option (Grid 12) := box5620_5_gram62_run8Rows.map Grid.ofRows
private theorem box5620_5_gram62_run8_eq : (box5620_5_gram62_run0.bind (run row5620Orientation.signs 8 0x8342429132619241432121303210839682942194428382914291326198414290321081628291)) = box5620_5_gram62_run8 := by decide +kernel

private def box5620_5_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram62_run8.bind (run row5620Orientation.signs 8 0x83424291326192414321213032108396829421944283))).map Grid.toRows)
private def box5620_5_gram62_run16 : Option (Grid 12) := box5620_5_gram62_run16Rows.map Grid.ofRows
private theorem box5620_5_gram62_run16_eq : (box5620_5_gram62_run8.bind (run row5620Orientation.signs 8 0x83424291326192414321213032108396829421944283)) = box5620_5_gram62_run16 := by decide +kernel

private def box5620_5_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram62_run16.bind (run row5620Orientation.signs 3 0x834242913261))).map Grid.toRows)
private def box5620_5_gram62_run24 : Option (Grid 12) := box5620_5_gram62_run24Rows.map Grid.ofRows
private theorem box5620_5_gram62_run24_eq : (box5620_5_gram62_run16.bind (run row5620Orientation.signs 3 0x834242913261)) = box5620_5_gram62_run24 := by decide +kernel

private theorem box5620_5_gram62_run : box5620_5_gram61_left.bind (run row5620Orientation.signs 27 0x834242913261924143212130321083968294219442838291429132619841429032108162829140912190839681949073906398434391) = box5620_5_gram62_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x834242913261924143212130321083968294219442838291429132619841429032108162829140912190839681949073906398434391 box5620_5_gram62_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x8342429132619241432121303210839682942194428382914291326198414290321081628291 box5620_5_gram62_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x83424291326192414321213032108396829421944283 box5620_5_gram62_run16_eq (box5620_5_gram62_run24_eq)))

def box5620_5_gram62 : Tree 12 := .close 27 0x834242913261924143212130321083968294219442838291429132619841429032108162829140912190839681949073906398434391
private theorem box5620_5_gram62_checked : box5620_5_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram62_run (by decide +kernel)

private def box5620_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram61_right.bind (run row5620Orientation.signs 8 0x3210329692862186819498419821813021303210839632969286819480629832829198418031813021303210329681948062983282919261803121308396329681949832))).map Grid.toRows)
private def box5620_5_gram63_run0 : Option (Grid 12) := box5620_5_gram63_run0Rows.map Grid.ofRows
private theorem box5620_5_gram63_run0_eq : (box5620_5_gram61_right.bind (run row5620Orientation.signs 8 0x3210329692862186819498419821813021303210839632969286819480629832829198418031813021303210329681948062983282919261803121308396329681949832)) = box5620_5_gram63_run0 := by decide +kernel

private def box5620_5_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram63_run0.bind (run row5620Orientation.signs 8 0x32103296928621868194984198218130213032108396329692868194806298328291984180318130213032103296819480629832))).map Grid.toRows)
private def box5620_5_gram63_run8 : Option (Grid 12) := box5620_5_gram63_run8Rows.map Grid.ofRows
private theorem box5620_5_gram63_run8_eq : (box5620_5_gram63_run0.bind (run row5620Orientation.signs 8 0x32103296928621868194984198218130213032108396329692868194806298328291984180318130213032103296819480629832)) = box5620_5_gram63_run8 := by decide +kernel

private def box5620_5_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram63_run8.bind (run row5620Orientation.signs 8 0x321032969286218681949841982181302130321083963296928681948062983282919841))).map Grid.toRows)
private def box5620_5_gram63_run16 : Option (Grid 12) := box5620_5_gram63_run16Rows.map Grid.ofRows
private theorem box5620_5_gram63_run16_eq : (box5620_5_gram63_run8.bind (run row5620Orientation.signs 8 0x321032969286218681949841982181302130321083963296928681948062983282919841)) = box5620_5_gram63_run16 := by decide +kernel

private def box5620_5_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram63_run16.bind (run row5620Orientation.signs 8 0x3210329692862186819498419821813021303210))).map Grid.toRows)
private def box5620_5_gram63_run24 : Option (Grid 12) := box5620_5_gram63_run24Rows.map Grid.ofRows
private theorem box5620_5_gram63_run24_eq : (box5620_5_gram63_run16.bind (run row5620Orientation.signs 8 0x3210329692862186819498419821813021303210)) = box5620_5_gram63_run24 := by decide +kernel

private def box5620_5_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram63_run24.bind (run row5620Orientation.signs 2 0x32103296))).map Grid.toRows)
private def box5620_5_gram63_run32 : Option (Grid 12) := box5620_5_gram63_run32Rows.map Grid.ofRows
private theorem box5620_5_gram63_run32_eq : (box5620_5_gram63_run24.bind (run row5620Orientation.signs 2 0x32103296)) = box5620_5_gram63_run32 := by decide +kernel

private theorem box5620_5_gram63_run : box5620_5_gram61_right.bind (run row5620Orientation.signs 34 0x3210329692862186819498419821813021303210839632969286819480629832829198418031813021303210329681948062983282919261803121308396329681949832) = box5620_5_gram63_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x3210329692862186819498419821813021303210839632969286819480629832829198418031813021303210329681948062983282919261803121308396329681949832 box5620_5_gram63_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32103296928621868194984198218130213032108396329692868194806298328291984180318130213032103296819480629832 box5620_5_gram63_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x321032969286218681949841982181302130321083963296928681948062983282919841 box5620_5_gram63_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x3210329692862186819498419821813021303210 box5620_5_gram63_run24_eq (box5620_5_gram63_run32_eq))))

def box5620_5_gram63 : Tree 12 := .close 34 0x3210329692862186819498419821813021303210839632969286819480629832829198418031813021303210329681948062983282919261803121308396329681949832
private theorem box5620_5_gram63_checked : box5620_5_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram63_run (by decide +kernel)

def box5620_5_gram61 : Tree 12 := .split 6 0x816282918194983282918194 3 9 (-147807557351217) box5620_5_gram62 box5620_5_gram63
private theorem box5620_5_gram61_checked : box5620_5_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram61_run box5620_5_gram61_left_eq box5620_5_gram61_right_eq box5620_5_gram62_checked box5620_5_gram63_checked

def box5620_5_gram59 : Tree 12 := .split 11 0xa29595a2a29595a2a29595a2a29595a2a291a173a397 1 9 (40740475077922) box5620_5_gram60 box5620_5_gram61
private theorem box5620_5_gram59_checked : box5620_5_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram59_run box5620_5_gram59_left_eq box5620_5_gram59_right_eq box5620_5_gram60_checked box5620_5_gram61_checked

private def box5620_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram58_right.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a2913210a097a173a06350622190a697a3976097719676939073))).map Grid.toRows)
private def box5620_5_gram64_run0 : Option (Grid 12) := box5620_5_gram64_run0Rows.map Grid.ofRows
private theorem box5620_5_gram64_run0_eq : (box5620_5_gram58_right.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a2913210a097a173a06350622190a697a3976097719676939073)) = box5620_5_gram64_run0 := by decide +kernel

private def box5620_5_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram64_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a2913210a097a173a063))).map Grid.toRows)
private def box5620_5_gram64_run8 : Option (Grid 12) := box5620_5_gram64_run8Rows.map Grid.ofRows
private theorem box5620_5_gram64_run8_eq : (box5620_5_gram64_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a2913210a097a173a063)) = box5620_5_gram64_run8 := by decide +kernel

private def box5620_5_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram64_run8.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_5_gram64_run16 : Option (Grid 12) := box5620_5_gram64_run16Rows.map Grid.ofRows
private theorem box5620_5_gram64_run16_eq : (box5620_5_gram64_run8.bind (run row5620Orientation.signs 1 0xa295)) = box5620_5_gram64_run16 := by decide +kernel

private theorem box5620_5_gram64_run : box5620_5_gram58_right.bind (run row5620Orientation.signs 17 0xa29595a2a29595a2a2913210a097a173a06350622190a697a3976097719676939073) = box5620_5_gram64_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0xa29595a2a29595a2a2913210a097a173a06350622190a697a3976097719676939073 box5620_5_gram64_run0_eq (run_from_eq row5620Orientation.signs 8 1 0xa29595a2a29595a2a2913210a097a173a063 box5620_5_gram64_run8_eq (box5620_5_gram64_run16_eq))

private def box5620_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram64_run16 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5620_5_gram64_left : Option (Grid 12) := box5620_5_gram64_leftRows.map Grid.ofRows
private theorem box5620_5_gram64_left_eq : splitChild? row5620Orientation.signs box5620_5_gram64_run16 0 0 1 9 (40740475077922) false = box5620_5_gram64_left := by decide +kernel

private def box5620_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram64_run16 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5620_5_gram64_right : Option (Grid 12) := box5620_5_gram64_rightRows.map Grid.ofRows
private theorem box5620_5_gram64_right_eq : splitChild? row5620Orientation.signs box5620_5_gram64_run16 0 0 1 9 (40740475077922) true = box5620_5_gram64_right := by decide +kernel

private def box5620_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram64_left.bind (run row5620Orientation.signs 8 0x907595a250a27592a0929752a05295a1a291729192617590519021905120619750977196a1769076a29595a250a2a192a092a6917691a29192612190))).map Grid.toRows)
private def box5620_5_gram65_run0 : Option (Grid 12) := box5620_5_gram65_run0Rows.map Grid.ofRows
private theorem box5620_5_gram65_run0_eq : (box5620_5_gram64_left.bind (run row5620Orientation.signs 8 0x907595a250a27592a0929752a05295a1a291729192617590519021905120619750977196a1769076a29595a250a2a192a092a6917691a29192612190)) = box5620_5_gram65_run0 := by decide +kernel

private def box5620_5_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram65_run0.bind (run row5620Orientation.signs 8 0x907595a250a27592a0929752a05295a1a291729192617590519021905120619750977196a1769076a29595a2))).map Grid.toRows)
private def box5620_5_gram65_run8 : Option (Grid 12) := box5620_5_gram65_run8Rows.map Grid.ofRows
private theorem box5620_5_gram65_run8_eq : (box5620_5_gram65_run0.bind (run row5620Orientation.signs 8 0x907595a250a27592a0929752a05295a1a291729192617590519021905120619750977196a1769076a29595a2)) = box5620_5_gram65_run8 := by decide +kernel

private def box5620_5_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram65_run8.bind (run row5620Orientation.signs 8 0x907595a250a27592a0929752a05295a1a29172919261759051902190))).map Grid.toRows)
private def box5620_5_gram65_run16 : Option (Grid 12) := box5620_5_gram65_run16Rows.map Grid.ofRows
private theorem box5620_5_gram65_run16_eq : (box5620_5_gram65_run8.bind (run row5620Orientation.signs 8 0x907595a250a27592a0929752a05295a1a29172919261759051902190)) = box5620_5_gram65_run16 := by decide +kernel

private def box5620_5_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram65_run16.bind (run row5620Orientation.signs 6 0x907595a250a27592a0929752))).map Grid.toRows)
private def box5620_5_gram65_run24 : Option (Grid 12) := box5620_5_gram65_run24Rows.map Grid.ofRows
private theorem box5620_5_gram65_run24_eq : (box5620_5_gram65_run16.bind (run row5620Orientation.signs 6 0x907595a250a27592a0929752)) = box5620_5_gram65_run24 := by decide +kernel

private theorem box5620_5_gram65_run : box5620_5_gram64_left.bind (run row5620Orientation.signs 30 0x907595a250a27592a0929752a05295a1a291729192617590519021905120619750977196a1769076a29595a250a2a192a092a6917691a29192612190) = box5620_5_gram65_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x907595a250a27592a0929752a05295a1a291729192617590519021905120619750977196a1769076a29595a250a2a192a092a6917691a29192612190 box5620_5_gram65_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x907595a250a27592a0929752a05295a1a291729192617590519021905120619750977196a1769076a29595a2 box5620_5_gram65_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x907595a250a27592a0929752a05295a1a29172919261759051902190 box5620_5_gram65_run16_eq (box5620_5_gram65_run24_eq)))

def box5620_5_gram65 : Tree 12 := .close 30 0x907595a250a27592a0929752a05295a1a291729192617590519021905120619750977196a1769076a29595a250a2a192a092a6917691a29192612190
private theorem box5620_5_gram65_checked : box5620_5_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram65_run (by decide +kernel)

private def box5620_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram64_right.bind (run row5620Orientation.signs 8 0x87b381628291b387819487b3983282918396819498328291b38787968194983282918194))).map Grid.toRows)
private def box5620_5_gram66_run0 : Option (Grid 12) := box5620_5_gram66_run0Rows.map Grid.ofRows
private theorem box5620_5_gram66_run0_eq : (box5620_5_gram64_right.bind (run row5620Orientation.signs 8 0x87b381628291b387819487b3983282918396819498328291b38787968194983282918194)) = box5620_5_gram66_run0 := by decide +kernel

private def box5620_5_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram66_run0.bind (run row5620Orientation.signs 8 0x87b381628291b387819487b39832829183968194))).map Grid.toRows)
private def box5620_5_gram66_run8 : Option (Grid 12) := box5620_5_gram66_run8Rows.map Grid.ofRows
private theorem box5620_5_gram66_run8_eq : (box5620_5_gram66_run0.bind (run row5620Orientation.signs 8 0x87b381628291b387819487b39832829183968194)) = box5620_5_gram66_run8 := by decide +kernel

private def box5620_5_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram66_run8.bind (run row5620Orientation.signs 2 0x87b38162))).map Grid.toRows)
private def box5620_5_gram66_run16 : Option (Grid 12) := box5620_5_gram66_run16Rows.map Grid.ofRows
private theorem box5620_5_gram66_run16_eq : (box5620_5_gram66_run8.bind (run row5620Orientation.signs 2 0x87b38162)) = box5620_5_gram66_run16 := by decide +kernel

private theorem box5620_5_gram66_run : box5620_5_gram64_right.bind (run row5620Orientation.signs 18 0x87b381628291b387819487b3983282918396819498328291b38787968194983282918194) = box5620_5_gram66_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x87b381628291b387819487b3983282918396819498328291b38787968194983282918194 box5620_5_gram66_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x87b381628291b387819487b39832829183968194 box5620_5_gram66_run8_eq (box5620_5_gram66_run16_eq))

private def box5620_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram66_run16 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5620_5_gram66_left : Option (Grid 12) := box5620_5_gram66_leftRows.map Grid.ofRows
private theorem box5620_5_gram66_left_eq : splitChild? row5620Orientation.signs box5620_5_gram66_run16 0 0 3 9 (-147807557351217) false = box5620_5_gram66_left := by decide +kernel

private def box5620_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram66_run16 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5620_5_gram66_right : Option (Grid 12) := box5620_5_gram66_rightRows.map Grid.ofRows
private theorem box5620_5_gram66_right_eq : splitChild? row5620Orientation.signs box5620_5_gram66_run16 0 0 3 9 (-147807557351217) true = box5620_5_gram66_right := by decide +kernel

private def box5620_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram66_left.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062829140919261984180312190b387879683968194769370939073906398434391))).map Grid.toRows)
private def box5620_5_gram67_run0 : Option (Grid 12) := box5620_5_gram67_run0Rows.map Grid.ofRows
private theorem box5620_5_gram67_run0_eq : (box5620_5_gram66_left.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062829140919261984180312190b387879683968194769370939073906398434391)) = box5620_5_gram67_run0 := by decide +kernel

private def box5620_5_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram67_run0.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062829140919261984180312190b3878796))).map Grid.toRows)
private def box5620_5_gram67_run8 : Option (Grid 12) := box5620_5_gram67_run8Rows.map Grid.ofRows
private theorem box5620_5_gram67_run8_eq : (box5620_5_gram67_run0.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062829140919261984180312190b3878796)) = box5620_5_gram67_run8 := by decide +kernel

private def box5620_5_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram67_run8.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062))).map Grid.toRows)
private def box5620_5_gram67_run16 : Option (Grid 12) := box5620_5_gram67_run16Rows.map Grid.ofRows
private theorem box5620_5_gram67_run16_eq : (box5620_5_gram67_run8.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062)) = box5620_5_gram67_run16 := by decide +kernel

private def box5620_5_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram67_run16.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210))).map Grid.toRows)
private def box5620_5_gram67_run24 : Option (Grid 12) := box5620_5_gram67_run24Rows.map Grid.ofRows
private theorem box5620_5_gram67_run24_eq : (box5620_5_gram67_run16.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210)) = box5620_5_gram67_run24 := by decide +kernel

private def box5620_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram67_run24.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b243829142919261))).map Grid.toRows)
private def box5620_5_gram67_run32 : Option (Grid 12) := box5620_5_gram67_run32Rows.map Grid.ofRows
private theorem box5620_5_gram67_run32_eq : (box5620_5_gram67_run24.bind (run row5620Orientation.signs 8 0x9241927021309720321072b88796329692868294219487b34283b243829142919261)) = box5620_5_gram67_run32 := by decide +kernel

private def box5620_5_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram67_run32.bind (run row5620Orientation.signs 8 0x9241927021309720321072b8879632969286))).map Grid.toRows)
private def box5620_5_gram67_run40 : Option (Grid 12) := box5620_5_gram67_run40Rows.map Grid.ofRows
private theorem box5620_5_gram67_run40_eq : (box5620_5_gram67_run32.bind (run row5620Orientation.signs 8 0x9241927021309720321072b8879632969286)) = box5620_5_gram67_run40 := by decide +kernel

private def box5620_5_gram67_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram67_run40.bind (run row5620Orientation.signs 1 0x9241))).map Grid.toRows)
private def box5620_5_gram67_run48 : Option (Grid 12) := box5620_5_gram67_run48Rows.map Grid.ofRows
private theorem box5620_5_gram67_run48_eq : (box5620_5_gram67_run40.bind (run row5620Orientation.signs 1 0x9241)) = box5620_5_gram67_run48 := by decide +kernel

private theorem box5620_5_gram67_run : box5620_5_gram66_left.bind (run row5620Orientation.signs 49 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062829140919261984180312190b387879683968194769370939073906398434391) = box5620_5_gram67_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062829140919261984180312190b387879683968194769370939073906398434391 box5620_5_gram67_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062829140919261984180312190b3878796 box5620_5_gram67_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062 box5620_5_gram67_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210 box5620_5_gram67_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x9241927021309720321072b88796329692868294219487b34283b243829142919261 box5620_5_gram67_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x9241927021309720321072b8879632969286 box5620_5_gram67_run40_eq (box5620_5_gram67_run48_eq))))))

def box5620_5_gram67 : Tree 12 := .close 49 0x9241927021309720321072b88796329692868294219487b34283b24382914291926132619841429021908130431042103210b3878796839687b3b483408380438062829140919261984180312190b387879683968194769370939073906398434391
private theorem box5620_5_gram67_checked : box5620_5_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram67_run (by decide +kernel)

private def box5620_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram66_right.bind (run row5620Orientation.signs 8 0x9082907292818261984180318130213083963296928672a5819480629832a2918291984180317590729032108194a17395a281629832a291829192612190a39783963296819490639832))).map Grid.toRows)
private def box5620_5_gram68_run0 : Option (Grid 12) := box5620_5_gram68_run0Rows.map Grid.ofRows
private theorem box5620_5_gram68_run0_eq : (box5620_5_gram66_right.bind (run row5620Orientation.signs 8 0x9082907292818261984180318130213083963296928672a5819480629832a2918291984180317590729032108194a17395a281629832a291829192612190a39783963296819490639832)) = box5620_5_gram68_run0 := by decide +kernel

private def box5620_5_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram68_run0.bind (run row5620Orientation.signs 8 0x9082907292818261984180318130213083963296928672a5819480629832a2918291984180317590729032108194a17395a281629832a2918291))).map Grid.toRows)
private def box5620_5_gram68_run8 : Option (Grid 12) := box5620_5_gram68_run8Rows.map Grid.ofRows
private theorem box5620_5_gram68_run8_eq : (box5620_5_gram68_run0.bind (run row5620Orientation.signs 8 0x9082907292818261984180318130213083963296928672a5819480629832a2918291984180317590729032108194a17395a281629832a2918291)) = box5620_5_gram68_run8 := by decide +kernel

private def box5620_5_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram68_run8.bind (run row5620Orientation.signs 8 0x9082907292818261984180318130213083963296928672a5819480629832a29182919841803175907290))).map Grid.toRows)
private def box5620_5_gram68_run16 : Option (Grid 12) := box5620_5_gram68_run16Rows.map Grid.ofRows
private theorem box5620_5_gram68_run16_eq : (box5620_5_gram68_run8.bind (run row5620Orientation.signs 8 0x9082907292818261984180318130213083963296928672a5819480629832a29182919841803175907290)) = box5620_5_gram68_run16 := by decide +kernel

private def box5620_5_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram68_run16.bind (run row5620Orientation.signs 8 0x9082907292818261984180318130213083963296928672a58194))).map Grid.toRows)
private def box5620_5_gram68_run24 : Option (Grid 12) := box5620_5_gram68_run24Rows.map Grid.ofRows
private theorem box5620_5_gram68_run24_eq : (box5620_5_gram68_run16.bind (run row5620Orientation.signs 8 0x9082907292818261984180318130213083963296928672a58194)) = box5620_5_gram68_run24 := by decide +kernel

private def box5620_5_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram68_run24.bind (run row5620Orientation.signs 5 0x90829072928182619841))).map Grid.toRows)
private def box5620_5_gram68_run32 : Option (Grid 12) := box5620_5_gram68_run32Rows.map Grid.ofRows
private theorem box5620_5_gram68_run32_eq : (box5620_5_gram68_run24.bind (run row5620Orientation.signs 5 0x90829072928182619841)) = box5620_5_gram68_run32 := by decide +kernel

private theorem box5620_5_gram68_run : box5620_5_gram66_right.bind (run row5620Orientation.signs 37 0x9082907292818261984180318130213083963296928672a5819480629832a2918291984180317590729032108194a17395a281629832a291829192612190a39783963296819490639832) = box5620_5_gram68_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x9082907292818261984180318130213083963296928672a5819480629832a2918291984180317590729032108194a17395a281629832a291829192612190a39783963296819490639832 box5620_5_gram68_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x9082907292818261984180318130213083963296928672a5819480629832a2918291984180317590729032108194a17395a281629832a2918291 box5620_5_gram68_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x9082907292818261984180318130213083963296928672a5819480629832a29182919841803175907290 box5620_5_gram68_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x9082907292818261984180318130213083963296928672a58194 box5620_5_gram68_run24_eq (box5620_5_gram68_run32_eq))))

def box5620_5_gram68 : Tree 12 := .close 37 0x9082907292818261984180318130213083963296928672a5819480629832a2918291984180317590729032108194a17395a281629832a291829192612190a39783963296819490639832
private theorem box5620_5_gram68_checked : box5620_5_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram66_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram68_run (by decide +kernel)

def box5620_5_gram66 : Tree 12 := .split 18 0x87b381628291b387819487b3983282918396819498328291b38787968194983282918194 3 9 (-147807557351217) box5620_5_gram67 box5620_5_gram68
private theorem box5620_5_gram66_checked : box5620_5_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram64_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram66_run box5620_5_gram66_left_eq box5620_5_gram66_right_eq box5620_5_gram67_checked box5620_5_gram68_checked

def box5620_5_gram64 : Tree 12 := .split 17 0xa29595a2a29595a2a2913210a097a173a06350622190a697a3976097719676939073 1 9 (40740475077922) box5620_5_gram65 box5620_5_gram66
private theorem box5620_5_gram64_checked : box5620_5_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram64_run box5620_5_gram64_left_eq box5620_5_gram64_right_eq box5620_5_gram65_checked box5620_5_gram66_checked

def box5620_5_gram58 : Tree 12 := .split 3 0x719676939063 7 9 (-89116408366095) box5620_5_gram59 box5620_5_gram64
private theorem box5620_5_gram58_checked : box5620_5_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram52_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram58_run box5620_5_gram58_left_eq box5620_5_gram58_right_eq box5620_5_gram59_checked box5620_5_gram64_checked

def box5620_5_gram52 : Tree 12 := .split 0 0x0 3 9 (-167206537760848) box5620_5_gram53 box5620_5_gram58
private theorem box5620_5_gram52_checked : box5620_5_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram52_run box5620_5_gram52_left_eq box5620_5_gram52_right_eq box5620_5_gram53_checked box5620_5_gram58_checked

private def box5620_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram51_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194))).map Grid.toRows)
private def box5620_5_gram69_run0 : Option (Grid 12) := box5620_5_gram69_run0Rows.map Grid.ofRows
private theorem box5620_5_gram69_run0_eq : (box5620_5_gram51_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194)) = box5620_5_gram69_run0 := by decide +kernel

private theorem box5620_5_gram69_run : box5620_5_gram51_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194) = box5620_5_gram69_run0 :=
  box5620_5_gram69_run0_eq

def box5620_5_gram69 : Tree 12 := .close 7 0x3120218681949821816282918194
private theorem box5620_5_gram69_checked : box5620_5_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram69_run (by decide +kernel)

def box5620_5_gram51 : Tree 12 := .split 0 0x0 1 9 (62497395918159) box5620_5_gram52 box5620_5_gram69
private theorem box5620_5_gram51_checked : box5620_5_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram51_run box5620_5_gram51_left_eq box5620_5_gram51_right_eq box5620_5_gram52_checked box5620_5_gram69_checked

private def box5620_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram50_right.bind (run row5620Orientation.signs 8 0x50626097769393769076769393767693906393767693a173a3979376769390737192))).map Grid.toRows)
private def box5620_5_gram70_run0 : Option (Grid 12) := box5620_5_gram70_run0Rows.map Grid.ofRows
private theorem box5620_5_gram70_run0_eq : (box5620_5_gram50_right.bind (run row5620Orientation.signs 8 0x50626097769393769076769393767693906393767693a173a3979376769390737192)) = box5620_5_gram70_run0 := by decide +kernel

private def box5620_5_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram70_run0.bind (run row5620Orientation.signs 8 0x506260977693937690767693937676939063))).map Grid.toRows)
private def box5620_5_gram70_run8 : Option (Grid 12) := box5620_5_gram70_run8Rows.map Grid.ofRows
private theorem box5620_5_gram70_run8_eq : (box5620_5_gram70_run0.bind (run row5620Orientation.signs 8 0x506260977693937690767693937676939063)) = box5620_5_gram70_run8 := by decide +kernel

private def box5620_5_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram70_run8.bind (run row5620Orientation.signs 1 0x5062))).map Grid.toRows)
private def box5620_5_gram70_run16 : Option (Grid 12) := box5620_5_gram70_run16Rows.map Grid.ofRows
private theorem box5620_5_gram70_run16_eq : (box5620_5_gram70_run8.bind (run row5620Orientation.signs 1 0x5062)) = box5620_5_gram70_run16 := by decide +kernel

private theorem box5620_5_gram70_run : box5620_5_gram50_right.bind (run row5620Orientation.signs 17 0x50626097769393769076769393767693906393767693a173a3979376769390737192) = box5620_5_gram70_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x50626097769393769076769393767693906393767693a173a3979376769390737192 box5620_5_gram70_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x506260977693937690767693937676939063 box5620_5_gram70_run8_eq (box5620_5_gram70_run16_eq))

private def box5620_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram70_run16 0 0 1 9 (62497395918159) false).map Grid.toRows)
private def box5620_5_gram70_left : Option (Grid 12) := box5620_5_gram70_leftRows.map Grid.ofRows
private theorem box5620_5_gram70_left_eq : splitChild? row5620Orientation.signs box5620_5_gram70_run16 0 0 1 9 (62497395918159) false = box5620_5_gram70_left := by decide +kernel

private def box5620_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram70_run16 0 0 1 9 (62497395918159) true).map Grid.toRows)
private def box5620_5_gram70_right : Option (Grid 12) := box5620_5_gram70_rightRows.map Grid.ofRows
private theorem box5620_5_gram70_right_eq : splitChild? row5620Orientation.signs box5620_5_gram70_run16 0 0 1 9 (62497395918159) true = box5620_5_gram70_right := by decide +kernel

private def box5620_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram70_left.bind (run row5620Orientation.signs 6 0x719672a5a29595a2a291a091))).map Grid.toRows)
private def box5620_5_gram71_run0 : Option (Grid 12) := box5620_5_gram71_run0Rows.map Grid.ofRows
private theorem box5620_5_gram71_run0_eq : (box5620_5_gram70_left.bind (run row5620Orientation.signs 6 0x719672a5a29595a2a291a091)) = box5620_5_gram71_run0 := by decide +kernel

private theorem box5620_5_gram71_run : box5620_5_gram70_left.bind (run row5620Orientation.signs 6 0x719672a5a29595a2a291a091) = box5620_5_gram71_run0 :=
  box5620_5_gram71_run0_eq

private def box5620_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram71_run0 0 0 3 9 (-158999192122868) false).map Grid.toRows)
private def box5620_5_gram71_left : Option (Grid 12) := box5620_5_gram71_leftRows.map Grid.ofRows
private theorem box5620_5_gram71_left_eq : splitChild? row5620Orientation.signs box5620_5_gram71_run0 0 0 3 9 (-158999192122868) false = box5620_5_gram71_left := by decide +kernel

private def box5620_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram71_run0 0 0 3 9 (-158999192122868) true).map Grid.toRows)
private def box5620_5_gram71_right : Option (Grid 12) := box5620_5_gram71_rightRows.map Grid.ofRows
private theorem box5620_5_gram71_right_eq : splitChild? row5620Orientation.signs box5620_5_gram71_run0 0 0 3 9 (-158999192122868) true = box5620_5_gram71_right := by decide +kernel

private def box5620_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram71_left.bind (run row5620Orientation.signs 8 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763))).map Grid.toRows)
private def box5620_5_gram72_run0 : Option (Grid 12) := box5620_5_gram72_run0Rows.map Grid.ofRows
private theorem box5620_5_gram72_run0_eq : (box5620_5_gram71_left.bind (run row5620Orientation.signs 8 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763)) = box5620_5_gram72_run0 := by decide +kernel

private def box5620_5_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram72_run0.bind (run row5620Orientation.signs 8 0x509790a57095976350929572926195a072902190913061309310a097))).map Grid.toRows)
private def box5620_5_gram72_run8 : Option (Grid 12) := box5620_5_gram72_run8Rows.map Grid.ofRows
private theorem box5620_5_gram72_run8_eq : (box5620_5_gram72_run0.bind (run row5620Orientation.signs 8 0x509790a57095976350929572926195a072902190913061309310a097)) = box5620_5_gram72_run8 := by decide +kernel

private def box5620_5_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram72_run8.bind (run row5620Orientation.signs 6 0x509790a57095976350929572))).map Grid.toRows)
private def box5620_5_gram72_run16 : Option (Grid 12) := box5620_5_gram72_run16Rows.map Grid.ofRows
private theorem box5620_5_gram72_run16_eq : (box5620_5_gram72_run8.bind (run row5620Orientation.signs 6 0x509790a57095976350929572)) = box5620_5_gram72_run16 := by decide +kernel

private theorem box5620_5_gram72_run : box5620_5_gram71_left.bind (run row5620Orientation.signs 22 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763) = box5620_5_gram72_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763 box5620_5_gram72_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x509790a57095976350929572926195a072902190913061309310a097 box5620_5_gram72_run8_eq (box5620_5_gram72_run16_eq))

def box5620_5_gram72 : Tree 12 := .close 22 0x509790a57095976350929572926195a072902190913061309310a09760977096917690767693609390739763
private theorem box5620_5_gram72_checked : box5620_5_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram71_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram72_run (by decide +kernel)

private def box5620_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram71_right.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a17691769076a69176919761926170312190a6976197609771969176a69376939063))).map Grid.toRows)
private def box5620_5_gram73_run0 : Option (Grid 12) := box5620_5_gram73_run0Rows.map Grid.ofRows
private theorem box5620_5_gram73_run0_eq : (box5620_5_gram71_right.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a17691769076a69176919761926170312190a6976197609771969176a69376939063)) = box5620_5_gram73_run0 := by decide +kernel

private def box5620_5_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram73_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a17691769076a69176919761926170312190))).map Grid.toRows)
private def box5620_5_gram73_run8 : Option (Grid 12) := box5620_5_gram73_run8Rows.map Grid.ofRows
private theorem box5620_5_gram73_run8_eq : (box5620_5_gram73_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a17691769076a69176919761926170312190)) = box5620_5_gram73_run8 := by decide +kernel

private def box5620_5_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram73_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a176))).map Grid.toRows)
private def box5620_5_gram73_run16 : Option (Grid 12) := box5620_5_gram73_run16Rows.map Grid.ofRows
private theorem box5620_5_gram73_run16_eq : (box5620_5_gram73_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a176)) = box5620_5_gram73_run16 := by decide +kernel

private def box5620_5_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram73_run16.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a291))).map Grid.toRows)
private def box5620_5_gram73_run24 : Option (Grid 12) := box5620_5_gram73_run24Rows.map Grid.ofRows
private theorem box5620_5_gram73_run24_eq : (box5620_5_gram73_run16.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a291)) = box5620_5_gram73_run24 := by decide +kernel

private def box5620_5_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram73_run24.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190))).map Grid.toRows)
private def box5620_5_gram73_run32 : Option (Grid 12) := box5620_5_gram73_run32Rows.map Grid.ofRows
private theorem box5620_5_gram73_run32_eq : (box5620_5_gram73_run24.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190)) = box5620_5_gram73_run32 := by decide +kernel

private def box5620_5_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram73_run32.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a295))).map Grid.toRows)
private def box5620_5_gram73_run40 : Option (Grid 12) := box5620_5_gram73_run40Rows.map Grid.ofRows
private theorem box5620_5_gram73_run40_eq : (box5620_5_gram73_run32.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a295)) = box5620_5_gram73_run40 := by decide +kernel

private def box5620_5_gram73_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram73_run40.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a2))).map Grid.toRows)
private def box5620_5_gram73_run48 : Option (Grid 12) := box5620_5_gram73_run48Rows.map Grid.ofRows
private theorem box5620_5_gram73_run48_eq : (box5620_5_gram73_run40.bind (run row5620Orientation.signs 8 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a2)) = box5620_5_gram73_run48 := by decide +kernel

private def box5620_5_gram73_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram73_run48.bind (run row5620Orientation.signs 6 0x72a5a29595a29572a2917590))).map Grid.toRows)
private def box5620_5_gram73_run56 : Option (Grid 12) := box5620_5_gram73_run56Rows.map Grid.ofRows
private theorem box5620_5_gram73_run56_eq : (box5620_5_gram73_run48.bind (run row5620Orientation.signs 6 0x72a5a29595a29572a2917590)) = box5620_5_gram73_run56 := by decide +kernel

private theorem box5620_5_gram73_run : box5620_5_gram71_right.bind (run row5620Orientation.signs 62 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a17691769076a69176919761926170312190a6976197609771969176a69376939063) = box5620_5_gram73_run56 :=
  run_from_eq row5620Orientation.signs 8 54 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a17691769076a69176919761926170312190a6976197609771969176a69376939063 box5620_5_gram73_run0_eq (run_from_eq row5620Orientation.signs 8 46 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a17691769076a69176919761926170312190 box5620_5_gram73_run8_eq (run_from_eq row5620Orientation.signs 8 38 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a176 box5620_5_gram73_run16_eq (run_from_eq row5620Orientation.signs 8 30 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a291 box5620_5_gram73_run24_eq (run_from_eq row5620Orientation.signs 8 22 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190 box5620_5_gram73_run32_eq (run_from_eq row5620Orientation.signs 8 14 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a295 box5620_5_gram73_run40_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a2 box5620_5_gram73_run48_eq (box5620_5_gram73_run56_eq)))))))

def box5620_5_gram73 : Tree 12 := .close 62 0x72a5a29595a29572a29175907290219092709720a17672a5a29595a29572a691a29170317590a17672a5a29595a2a691a29197619261759072902190a17691769076a29595a25062a691a2919261219065a7a697619760977196a17691769076a69176919761926170312190a6976197609771969176a69376939063
private theorem box5620_5_gram73_checked : box5620_5_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram71_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram73_run (by decide +kernel)

def box5620_5_gram71 : Tree 12 := .split 6 0x719672a5a29595a2a291a091 3 9 (-158999192122868) box5620_5_gram72 box5620_5_gram73
private theorem box5620_5_gram71_checked : box5620_5_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram71_run box5620_5_gram71_left_eq box5620_5_gram71_right_eq box5620_5_gram72_checked box5620_5_gram73_checked

private def box5620_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram70_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194))).map Grid.toRows)
private def box5620_5_gram74_run0 : Option (Grid 12) := box5620_5_gram74_run0Rows.map Grid.ofRows
private theorem box5620_5_gram74_run0_eq : (box5620_5_gram70_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194)) = box5620_5_gram74_run0 := by decide +kernel

private theorem box5620_5_gram74_run : box5620_5_gram70_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194) = box5620_5_gram74_run0 :=
  box5620_5_gram74_run0_eq

def box5620_5_gram74 : Tree 12 := .close 7 0x3120218681949821816282918194
private theorem box5620_5_gram74_checked : box5620_5_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram70_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram74_run (by decide +kernel)

def box5620_5_gram70 : Tree 12 := .split 17 0x50626097769393769076769393767693906393767693a173a3979376769390737192 1 9 (62497395918159) box5620_5_gram71 box5620_5_gram74
private theorem box5620_5_gram70_checked : box5620_5_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram70_run box5620_5_gram70_left_eq box5620_5_gram70_right_eq box5620_5_gram71_checked box5620_5_gram74_checked

def box5620_5_gram50 : Tree 12 := .split 2 0x90739843 7 9 (-65738790323292) box5620_5_gram51 box5620_5_gram70
private theorem box5620_5_gram50_checked : box5620_5_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram50_run box5620_5_gram50_left_eq box5620_5_gram50_right_eq box5620_5_gram51_checked box5620_5_gram70_checked

private def box5620_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram49_right.bind (run row5620Orientation.signs 8 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293))).map Grid.toRows)
private def box5620_5_gram75_run0 : Option (Grid 12) := box5620_5_gram75_run0Rows.map Grid.ofRows
private theorem box5620_5_gram75_run0_eq : (box5620_5_gram49_right.bind (run row5620Orientation.signs 8 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293)) = box5620_5_gram75_run0 := by decide +kernel

private def box5620_5_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram75_run0.bind (run row5620Orientation.signs 8 0x918481629832913232918261984192318231213032108396819491848162983291329321213032108194))).map Grid.toRows)
private def box5620_5_gram75_run8 : Option (Grid 12) := box5620_5_gram75_run8Rows.map Grid.ofRows
private theorem box5620_5_gram75_run8_eq : (box5620_5_gram75_run0.bind (run row5620Orientation.signs 8 0x918481629832913232918261984192318231213032108396819491848162983291329321213032108194)) = box5620_5_gram75_run8 := by decide +kernel

private def box5620_5_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram75_run8.bind (run row5620Orientation.signs 8 0x9184816298329132329182619841923182312130321083968194))).map Grid.toRows)
private def box5620_5_gram75_run16 : Option (Grid 12) := box5620_5_gram75_run16Rows.map Grid.ofRows
private theorem box5620_5_gram75_run16_eq : (box5620_5_gram75_run8.bind (run row5620Orientation.signs 8 0x9184816298329132329182619841923182312130321083968194)) = box5620_5_gram75_run16 := by decide +kernel

private def box5620_5_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram75_run16.bind (run row5620Orientation.signs 5 0x91848162983291323291))).map Grid.toRows)
private def box5620_5_gram75_run24 : Option (Grid 12) := box5620_5_gram75_run24Rows.map Grid.ofRows
private theorem box5620_5_gram75_run24_eq : (box5620_5_gram75_run16.bind (run row5620Orientation.signs 5 0x91848162983291323291)) = box5620_5_gram75_run24 := by decide +kernel

private theorem box5620_5_gram75_run : box5620_5_gram49_right.bind (run row5620Orientation.signs 29 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293) = box5620_5_gram75_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293 box5620_5_gram75_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x918481629832913232918261984192318231213032108396819491848162983291329321213032108194 box5620_5_gram75_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x9184816298329132329182619841923182312130321083968194 box5620_5_gram75_run16_eq (box5620_5_gram75_run24_eq)))

def box5620_5_gram75 : Tree 12 := .close 29 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293
private theorem box5620_5_gram75_checked : box5620_5_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram75_run (by decide +kernel)

def box5620_5_gram49 : Tree 12 := .split 0 0x0 3 9 (-128408576941585) box5620_5_gram50 box5620_5_gram75
private theorem box5620_5_gram49_checked : box5620_5_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram49_run box5620_5_gram49_left_eq box5620_5_gram49_right_eq box5620_5_gram50_checked box5620_5_gram75_checked

private def box5620_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram48_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_5_gram76_run0 : Option (Grid 12) := box5620_5_gram76_run0Rows.map Grid.ofRows
private theorem box5620_5_gram76_run0_eq : (box5620_5_gram48_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_5_gram76_run0 := by decide +kernel

private theorem box5620_5_gram76_run : box5620_5_gram48_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_5_gram76_run0 :=
  box5620_5_gram76_run0_eq

def box5620_5_gram76 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_5_gram76_checked : box5620_5_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram76_run (by decide +kernel)

def box5620_5_gram48 : Tree 12 := .split 19 0x3210916221306032326172302130321021303210326121303210326121303210326121303210 1 9 (106011237598633) box5620_5_gram49 box5620_5_gram76
theorem box5620_5_gram48_checked : box5620_5_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram48_run box5620_5_gram48_left_eq box5620_5_gram48_right_eq box5620_5_gram49_checked box5620_5_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
