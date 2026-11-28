module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram508_left.bind (run row17503Orientation.signs 8 0x90414031431091a44031a98043109041403191a4a980431090414031431091a4a983a071a3414031438170818731))).map Grid.toRows)
private def box17503_8_gram509_run0 : Option (Grid 11) := box17503_8_gram509_run0Rows.map Grid.ofRows
private theorem box17503_8_gram509_run0_eq : (box17503_8_gram508_left.bind (run row17503Orientation.signs 8 0x90414031431091a44031a98043109041403191a4a980431090414031431091a4a983a071a3414031438170818731)) = box17503_8_gram509_run0 := by decide +kernel

private def box17503_8_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram509_run0.bind (run row17503Orientation.signs 8 0x90414031431091a44031a98043109041403191a4a9804310904140314310))).map Grid.toRows)
private def box17503_8_gram509_run8 : Option (Grid 11) := box17503_8_gram509_run8Rows.map Grid.ofRows
private theorem box17503_8_gram509_run8_eq : (box17503_8_gram509_run0.bind (run row17503Orientation.signs 8 0x90414031431091a44031a98043109041403191a4a9804310904140314310)) = box17503_8_gram509_run8 := by decide +kernel

private def box17503_8_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram509_run8.bind (run row17503Orientation.signs 7 0x90414031431091a44031a9804310))).map Grid.toRows)
private def box17503_8_gram509_run16 : Option (Grid 11) := box17503_8_gram509_run16Rows.map Grid.ofRows
private theorem box17503_8_gram509_run16_eq : (box17503_8_gram509_run8.bind (run row17503Orientation.signs 7 0x90414031431091a44031a9804310)) = box17503_8_gram509_run16 := by decide +kernel

private theorem box17503_8_gram509_run : box17503_8_gram508_left.bind (run row17503Orientation.signs 23 0x90414031431091a44031a98043109041403191a4a980431090414031431091a4a983a071a3414031438170818731) = box17503_8_gram509_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90414031431091a44031a98043109041403191a4a980431090414031431091a4a983a071a3414031438170818731 box17503_8_gram509_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90414031431091a44031a98043109041403191a4a9804310904140314310 box17503_8_gram509_run8_eq (box17503_8_gram509_run16_eq))

private def box17503_8_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram509_run16 0 0 1 10 (172840822932959) false).map Grid.toRows)
private def box17503_8_gram509_left : Option (Grid 11) := box17503_8_gram509_leftRows.map Grid.ofRows
private theorem box17503_8_gram509_left_eq : splitChild? row17503Orientation.signs box17503_8_gram509_run16 0 0 1 10 (172840822932959) false = box17503_8_gram509_left := by decide +kernel

private def box17503_8_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram509_run16 0 0 1 10 (172840822932959) true).map Grid.toRows)
private def box17503_8_gram509_right : Option (Grid 11) := box17503_8_gram509_rightRows.map Grid.ofRows
private theorem box17503_8_gram509_right_eq : splitChild? row17503Orientation.signs box17503_8_gram509_run16 0 0 1 10 (172840822932959) true = box17503_8_gram509_right := by decide +kernel

private def box17503_8_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram509_left.bind (run row17503Orientation.signs 2 0xa0718431))).map Grid.toRows)
private def box17503_8_gram510_run0 : Option (Grid 11) := box17503_8_gram510_run0Rows.map Grid.ofRows
private theorem box17503_8_gram510_run0_eq : (box17503_8_gram509_left.bind (run row17503Orientation.signs 2 0xa0718431)) = box17503_8_gram510_run0 := by decide +kernel

private theorem box17503_8_gram510_run : box17503_8_gram509_left.bind (run row17503Orientation.signs 2 0xa0718431) = box17503_8_gram510_run0 :=
  box17503_8_gram510_run0_eq

private def box17503_8_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram510_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram510_left : Option (Grid 11) := box17503_8_gram510_leftRows.map Grid.ofRows
private theorem box17503_8_gram510_left_eq : splitChild? row17503Orientation.signs box17503_8_gram510_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram510_left := by decide +kernel

private def box17503_8_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram510_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram510_right : Option (Grid 11) := box17503_8_gram510_rightRows.map Grid.ofRows
private theorem box17503_8_gram510_right_eq : splitChild? row17503Orientation.signs box17503_8_gram510_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram510_right := by decide +kernel

private def box17503_8_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram510_left.bind (run row17503Orientation.signs 4 0x82a5a28591a4a980))).map Grid.toRows)
private def box17503_8_gram511_run0 : Option (Grid 11) := box17503_8_gram511_run0Rows.map Grid.ofRows
private theorem box17503_8_gram511_run0_eq : (box17503_8_gram510_left.bind (run row17503Orientation.signs 4 0x82a5a28591a4a980)) = box17503_8_gram511_run0 := by decide +kernel

private theorem box17503_8_gram511_run : box17503_8_gram510_left.bind (run row17503Orientation.signs 4 0x82a5a28591a4a980) = box17503_8_gram511_run0 :=
  box17503_8_gram511_run0_eq

private def box17503_8_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram511_run0 0 0 1 8 (26763343663112) false).map Grid.toRows)
private def box17503_8_gram511_left : Option (Grid 11) := box17503_8_gram511_leftRows.map Grid.ofRows
private theorem box17503_8_gram511_left_eq : splitChild? row17503Orientation.signs box17503_8_gram511_run0 0 0 1 8 (26763343663112) false = box17503_8_gram511_left := by decide +kernel

private def box17503_8_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram511_run0 0 0 1 8 (26763343663112) true).map Grid.toRows)
private def box17503_8_gram511_right : Option (Grid 11) := box17503_8_gram511_rightRows.map Grid.ofRows
private theorem box17503_8_gram511_right_eq : splitChild? row17503Orientation.signs box17503_8_gram511_run0 0 0 1 8 (26763343663112) true = box17503_8_gram511_right := by decide +kernel

private def box17503_8_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram511_left.bind (run row17503Orientation.signs 5 0x804184a0a08140818431))).map Grid.toRows)
private def box17503_8_gram512_run0 : Option (Grid 11) := box17503_8_gram512_run0Rows.map Grid.ofRows
private theorem box17503_8_gram512_run0_eq : (box17503_8_gram511_left.bind (run row17503Orientation.signs 5 0x804184a0a08140818431)) = box17503_8_gram512_run0 := by decide +kernel

private theorem box17503_8_gram512_run : box17503_8_gram511_left.bind (run row17503Orientation.signs 5 0x804184a0a08140818431) = box17503_8_gram512_run0 :=
  box17503_8_gram512_run0_eq

def box17503_8_gram512 : Tree 11 := .close 5 0x804184a0a08140818431
private theorem box17503_8_gram512_checked : box17503_8_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram511_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram512_run (by decide +kernel)

private def box17503_8_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram511_right.bind (run row17503Orientation.signs 8 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052438142814081804184a082a042a0a980218050a89781a0819081708140818031))).map Grid.toRows)
private def box17503_8_gram513_run0 : Option (Grid 11) := box17503_8_gram513_run0Rows.map Grid.ofRows
private theorem box17503_8_gram513_run0_eq : (box17503_8_gram511_right.bind (run row17503Orientation.signs 8 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052438142814081804184a082a042a0a980218050a89781a0819081708140818031)) = box17503_8_gram513_run0 := by decide +kernel

private def box17503_8_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram513_run0.bind (run row17503Orientation.signs 8 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052438142814081804184a082a042a0a980))).map Grid.toRows)
private def box17503_8_gram513_run8 : Option (Grid 11) := box17503_8_gram513_run8Rows.map Grid.ofRows
private theorem box17503_8_gram513_run8_eq : (box17503_8_gram513_run0.bind (run row17503Orientation.signs 8 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052438142814081804184a082a042a0a980)) = box17503_8_gram513_run8 := by decide +kernel

private def box17503_8_gram513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram513_run8.bind (run row17503Orientation.signs 8 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052))).map Grid.toRows)
private def box17503_8_gram513_run16 : Option (Grid 11) := box17503_8_gram513_run16Rows.map Grid.ofRows
private theorem box17503_8_gram513_run16_eq : (box17503_8_gram513_run8.bind (run row17503Orientation.signs 8 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052)) = box17503_8_gram513_run16 := by decide +kernel

private def box17503_8_gram513_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram513_run16.bind (run row17503Orientation.signs 8 0xa832a29182919281a341a32182a091a02180a940a92043108210))).map Grid.toRows)
private def box17503_8_gram513_run24 : Option (Grid 11) := box17503_8_gram513_run24Rows.map Grid.ofRows
private theorem box17503_8_gram513_run24_eq : (box17503_8_gram513_run16.bind (run row17503Orientation.signs 8 0xa832a29182919281a341a32182a091a02180a940a92043108210)) = box17503_8_gram513_run24 := by decide +kernel

private def box17503_8_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram513_run24.bind (run row17503Orientation.signs 5 0xa832a29182919281a341))).map Grid.toRows)
private def box17503_8_gram513_run32 : Option (Grid 11) := box17503_8_gram513_run32Rows.map Grid.ofRows
private theorem box17503_8_gram513_run32_eq : (box17503_8_gram513_run24.bind (run row17503Orientation.signs 5 0xa832a29182919281a341)) = box17503_8_gram513_run32 := by decide +kernel

private theorem box17503_8_gram513_run : box17503_8_gram511_right.bind (run row17503Orientation.signs 37 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052438142814081804184a082a042a0a980218050a89781a0819081708140818031) = box17503_8_gram513_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052438142814081804184a082a042a0a980218050a89781a0819081708140818031 box17503_8_gram513_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052438142814081804184a082a042a0a980 box17503_8_gram513_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052 box17503_8_gram513_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa832a29182919281a341a32182a091a02180a940a92043108210 box17503_8_gram513_run24_eq (box17503_8_gram513_run32_eq))))

def box17503_8_gram513 : Tree 11 := .close 37 0xa832a29182919281a341a32182a091a02180a940a92043108210321021a99076a28592a4918490846052438142814081804184a082a042a0a980218050a89781a0819081708140818031
private theorem box17503_8_gram513_checked : box17503_8_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram511_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram513_run (by decide +kernel)

def box17503_8_gram511 : Tree 11 := .split 4 0x82a5a28591a4a980 1 8 (26763343663112) box17503_8_gram512 box17503_8_gram513
private theorem box17503_8_gram511_checked : box17503_8_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram510_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram511_run box17503_8_gram511_left_eq box17503_8_gram511_right_eq box17503_8_gram512_checked box17503_8_gram513_checked

private def box17503_8_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram510_right.bind (run row17503Orientation.signs 8 0x982192a082a021a0a290a9409076a285918490846052708140818041843184a082a081a0a250431050a850a280a140a19781a081))).map Grid.toRows)
private def box17503_8_gram514_run0 : Option (Grid 11) := box17503_8_gram514_run0Rows.map Grid.ofRows
private theorem box17503_8_gram514_run0_eq : (box17503_8_gram510_right.bind (run row17503Orientation.signs 8 0x982192a082a021a0a290a9409076a285918490846052708140818041843184a082a081a0a250431050a850a280a140a19781a081)) = box17503_8_gram514_run0 := by decide +kernel

private def box17503_8_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram514_run0.bind (run row17503Orientation.signs 8 0x982192a082a021a0a290a9409076a285918490846052708140818041843184a082a081a0))).map Grid.toRows)
private def box17503_8_gram514_run8 : Option (Grid 11) := box17503_8_gram514_run8Rows.map Grid.ofRows
private theorem box17503_8_gram514_run8_eq : (box17503_8_gram514_run0.bind (run row17503Orientation.signs 8 0x982192a082a021a0a290a9409076a285918490846052708140818041843184a082a081a0)) = box17503_8_gram514_run8 := by decide +kernel

private def box17503_8_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram514_run8.bind (run row17503Orientation.signs 8 0x982192a082a021a0a290a9409076a28591849084))).map Grid.toRows)
private def box17503_8_gram514_run16 : Option (Grid 11) := box17503_8_gram514_run16Rows.map Grid.ofRows
private theorem box17503_8_gram514_run16_eq : (box17503_8_gram514_run8.bind (run row17503Orientation.signs 8 0x982192a082a021a0a290a9409076a28591849084)) = box17503_8_gram514_run16 := by decide +kernel

private def box17503_8_gram514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram514_run16.bind (run row17503Orientation.signs 2 0x982192a0))).map Grid.toRows)
private def box17503_8_gram514_run24 : Option (Grid 11) := box17503_8_gram514_run24Rows.map Grid.ofRows
private theorem box17503_8_gram514_run24_eq : (box17503_8_gram514_run16.bind (run row17503Orientation.signs 2 0x982192a0)) = box17503_8_gram514_run24 := by decide +kernel

private theorem box17503_8_gram514_run : box17503_8_gram510_right.bind (run row17503Orientation.signs 26 0x982192a082a021a0a290a9409076a285918490846052708140818041843184a082a081a0a250431050a850a280a140a19781a081) = box17503_8_gram514_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x982192a082a021a0a290a9409076a285918490846052708140818041843184a082a081a0a250431050a850a280a140a19781a081 box17503_8_gram514_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x982192a082a021a0a290a9409076a285918490846052708140818041843184a082a081a0 box17503_8_gram514_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x982192a082a021a0a290a9409076a28591849084 box17503_8_gram514_run16_eq (box17503_8_gram514_run24_eq)))

def box17503_8_gram514 : Tree 11 := .close 26 0x982192a082a021a0a290a9409076a285918490846052708140818041843184a082a081a0a250431050a850a280a140a19781a081
private theorem box17503_8_gram514_checked : box17503_8_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram510_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram514_run (by decide +kernel)

def box17503_8_gram510 : Tree 11 := .split 2 0xa0718431 8 10 (-122349429750259) box17503_8_gram511 box17503_8_gram514
private theorem box17503_8_gram510_checked : box17503_8_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram509_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram510_run box17503_8_gram510_left_eq box17503_8_gram510_right_eq box17503_8_gram511_checked box17503_8_gram514_checked

private def box17503_8_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram509_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980908191a4a980a071a0418431))).map Grid.toRows)
private def box17503_8_gram515_run0 : Option (Grid 11) := box17503_8_gram515_run0Rows.map Grid.ofRows
private theorem box17503_8_gram515_run0_eq : (box17503_8_gram509_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980908191a4a980a071a0418431)) = box17503_8_gram515_run0 := by decide +kernel

private def box17503_8_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram515_run0.bind (run row17503Orientation.signs 3 0x91a4a9809081))).map Grid.toRows)
private def box17503_8_gram515_run8 : Option (Grid 11) := box17503_8_gram515_run8Rows.map Grid.ofRows
private theorem box17503_8_gram515_run8_eq : (box17503_8_gram515_run0.bind (run row17503Orientation.signs 3 0x91a4a9809081)) = box17503_8_gram515_run8 := by decide +kernel

private theorem box17503_8_gram515_run : box17503_8_gram509_right.bind (run row17503Orientation.signs 11 0x91a4a980908191a4a980908191a4a980a071a0418431) = box17503_8_gram515_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a4a980908191a4a980908191a4a980a071a0418431 box17503_8_gram515_run0_eq (box17503_8_gram515_run8_eq)

private def box17503_8_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram515_run8 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram515_left : Option (Grid 11) := box17503_8_gram515_leftRows.map Grid.ofRows
private theorem box17503_8_gram515_left_eq : splitChild? row17503Orientation.signs box17503_8_gram515_run8 0 0 8 10 (-122349429750259) false = box17503_8_gram515_left := by decide +kernel

private def box17503_8_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram515_run8 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram515_right : Option (Grid 11) := box17503_8_gram515_rightRows.map Grid.ofRows
private theorem box17503_8_gram515_right_eq : splitChild? row17503Orientation.signs box17503_8_gram515_run8 0 0 8 10 (-122349429750259) true = box17503_8_gram515_right := by decide +kernel

private def box17503_8_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram515_left.bind (run row17503Orientation.signs 2 0x82a56194))).map Grid.toRows)
private def box17503_8_gram516_run0 : Option (Grid 11) := box17503_8_gram516_run0Rows.map Grid.ofRows
private theorem box17503_8_gram516_run0_eq : (box17503_8_gram515_left.bind (run row17503Orientation.signs 2 0x82a56194)) = box17503_8_gram516_run0 := by decide +kernel

private theorem box17503_8_gram516_run : box17503_8_gram515_left.bind (run row17503Orientation.signs 2 0x82a56194) = box17503_8_gram516_run0 :=
  box17503_8_gram516_run0_eq

private def box17503_8_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram516_run0 0 0 1 8 (26763343663112) false).map Grid.toRows)
private def box17503_8_gram516_left : Option (Grid 11) := box17503_8_gram516_leftRows.map Grid.ofRows
private theorem box17503_8_gram516_left_eq : splitChild? row17503Orientation.signs box17503_8_gram516_run0 0 0 1 8 (26763343663112) false = box17503_8_gram516_left := by decide +kernel

private def box17503_8_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram516_run0 0 0 1 8 (26763343663112) true).map Grid.toRows)
private def box17503_8_gram516_right : Option (Grid 11) := box17503_8_gram516_rightRows.map Grid.ofRows
private theorem box17503_8_gram516_right_eq : splitChild? row17503Orientation.signs box17503_8_gram516_run0 0 0 1 8 (26763343663112) true = box17503_8_gram516_right := by decide +kernel

private def box17503_8_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram516_left.bind (run row17503Orientation.signs 8 0x10838041403184a043104381a081408180418431))).map Grid.toRows)
private def box17503_8_gram517_run0 : Option (Grid 11) := box17503_8_gram517_run0Rows.map Grid.ofRows
private theorem box17503_8_gram517_run0_eq : (box17503_8_gram516_left.bind (run row17503Orientation.signs 8 0x10838041403184a043104381a081408180418431)) = box17503_8_gram517_run0 := by decide +kernel

private def box17503_8_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram517_run0.bind (run row17503Orientation.signs 2 0x10838041))).map Grid.toRows)
private def box17503_8_gram517_run8 : Option (Grid 11) := box17503_8_gram517_run8Rows.map Grid.ofRows
private theorem box17503_8_gram517_run8_eq : (box17503_8_gram517_run0.bind (run row17503Orientation.signs 2 0x10838041)) = box17503_8_gram517_run8 := by decide +kernel

private theorem box17503_8_gram517_run : box17503_8_gram516_left.bind (run row17503Orientation.signs 10 0x10838041403184a043104381a081408180418431) = box17503_8_gram517_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x10838041403184a043104381a081408180418431 box17503_8_gram517_run0_eq (box17503_8_gram517_run8_eq)

def box17503_8_gram517 : Tree 11 := .close 10 0x10838041403184a043104381a081408180418431
private theorem box17503_8_gram517_checked : box17503_8_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram516_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram517_run (by decide +kernel)

private def box17503_8_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram516_right.bind (run row17503Orientation.signs 8 0x9642928142802180824084206420429691a460944081849064804280a940906242819081408186719271843161204310421091a4608497817281408186718431a980218061204310408180312180))).map Grid.toRows)
private def box17503_8_gram518_run0 : Option (Grid 11) := box17503_8_gram518_run0Rows.map Grid.ofRows
private theorem box17503_8_gram518_run0_eq : (box17503_8_gram516_right.bind (run row17503Orientation.signs 8 0x9642928142802180824084206420429691a460944081849064804280a940906242819081408186719271843161204310421091a4608497817281408186718431a980218061204310408180312180)) = box17503_8_gram518_run0 := by decide +kernel

private def box17503_8_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram518_run0.bind (run row17503Orientation.signs 8 0x9642928142802180824084206420429691a460944081849064804280a940906242819081408186719271843161204310421091a460849781728140818671))).map Grid.toRows)
private def box17503_8_gram518_run8 : Option (Grid 11) := box17503_8_gram518_run8Rows.map Grid.ofRows
private theorem box17503_8_gram518_run8_eq : (box17503_8_gram518_run0.bind (run row17503Orientation.signs 8 0x9642928142802180824084206420429691a460944081849064804280a940906242819081408186719271843161204310421091a460849781728140818671)) = box17503_8_gram518_run8 := by decide +kernel

private def box17503_8_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram518_run8.bind (run row17503Orientation.signs 8 0x9642928142802180824084206420429691a460944081849064804280a94090624281908140818671927184316120))).map Grid.toRows)
private def box17503_8_gram518_run16 : Option (Grid 11) := box17503_8_gram518_run16Rows.map Grid.ofRows
private theorem box17503_8_gram518_run16_eq : (box17503_8_gram518_run8.bind (run row17503Orientation.signs 8 0x9642928142802180824084206420429691a460944081849064804280a94090624281908140818671927184316120)) = box17503_8_gram518_run16 := by decide +kernel

private def box17503_8_gram518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram518_run16.bind (run row17503Orientation.signs 8 0x9642928142802180824084206420429691a460944081849064804280a940))).map Grid.toRows)
private def box17503_8_gram518_run24 : Option (Grid 11) := box17503_8_gram518_run24Rows.map Grid.ofRows
private theorem box17503_8_gram518_run24_eq : (box17503_8_gram518_run16.bind (run row17503Orientation.signs 8 0x9642928142802180824084206420429691a460944081849064804280a940)) = box17503_8_gram518_run24 := by decide +kernel

private def box17503_8_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram518_run24.bind (run row17503Orientation.signs 7 0x9642928142802180824084206420))).map Grid.toRows)
private def box17503_8_gram518_run32 : Option (Grid 11) := box17503_8_gram518_run32Rows.map Grid.ofRows
private theorem box17503_8_gram518_run32_eq : (box17503_8_gram518_run24.bind (run row17503Orientation.signs 7 0x9642928142802180824084206420)) = box17503_8_gram518_run32 := by decide +kernel

private theorem box17503_8_gram518_run : box17503_8_gram516_right.bind (run row17503Orientation.signs 39 0x9642928142802180824084206420429691a460944081849064804280a940906242819081408186719271843161204310421091a4608497817281408186718431a980218061204310408180312180) = box17503_8_gram518_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9642928142802180824084206420429691a460944081849064804280a940906242819081408186719271843161204310421091a4608497817281408186718431a980218061204310408180312180 box17503_8_gram518_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9642928142802180824084206420429691a460944081849064804280a940906242819081408186719271843161204310421091a460849781728140818671 box17503_8_gram518_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9642928142802180824084206420429691a460944081849064804280a94090624281908140818671927184316120 box17503_8_gram518_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9642928142802180824084206420429691a460944081849064804280a940 box17503_8_gram518_run24_eq (box17503_8_gram518_run32_eq))))

def box17503_8_gram518 : Tree 11 := .close 39 0x9642928142802180824084206420429691a460944081849064804280a940906242819081408186719271843161204310421091a4608497817281408186718431a980218061204310408180312180
private theorem box17503_8_gram518_checked : box17503_8_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram516_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram518_run (by decide +kernel)

def box17503_8_gram516 : Tree 11 := .split 2 0x82a56194 1 8 (26763343663112) box17503_8_gram517 box17503_8_gram518
private theorem box17503_8_gram516_checked : box17503_8_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram515_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram516_run box17503_8_gram516_left_eq box17503_8_gram516_right_eq box17503_8_gram517_checked box17503_8_gram518_checked

private def box17503_8_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram515_right.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381a081408186718041843184a032a0a250a310431053a850a8619440a1a381a081))).map Grid.toRows)
private def box17503_8_gram519_run0 : Option (Grid 11) := box17503_8_gram519_run0Rows.map Grid.ofRows
private theorem box17503_8_gram519_run0_eq : (box17503_8_gram515_right.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381a081408186718041843184a032a0a250a310431053a850a8619440a1a381a081)) = box17503_8_gram519_run0 := by decide +kernel

private def box17503_8_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram519_run0.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381a081408186718041843184a032a0a250))).map Grid.toRows)
private def box17503_8_gram519_run8 : Option (Grid 11) := box17503_8_gram519_run8Rows.map Grid.ofRows
private theorem box17503_8_gram519_run8_eq : (box17503_8_gram519_run0.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381a081408186718041843184a032a0a250)) = box17503_8_gram519_run8 := by decide +kernel

private def box17503_8_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram519_run8.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381))).map Grid.toRows)
private def box17503_8_gram519_run16 : Option (Grid 11) := box17503_8_gram519_run16Rows.map Grid.ofRows
private theorem box17503_8_gram519_run16_eq : (box17503_8_gram519_run8.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381)) = box17503_8_gram519_run16 := by decide +kernel

private def box17503_8_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram519_run16.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076))).map Grid.toRows)
private def box17503_8_gram519_run24 : Option (Grid 11) := box17503_8_gram519_run24Rows.map Grid.ofRows
private theorem box17503_8_gram519_run24_eq : (box17503_8_gram519_run16.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076)) = box17503_8_gram519_run24 := by decide +kernel

private def box17503_8_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram519_run24.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a0))).map Grid.toRows)
private def box17503_8_gram519_run32 : Option (Grid 11) := box17503_8_gram519_run32Rows.map Grid.ofRows
private theorem box17503_8_gram519_run32_eq : (box17503_8_gram519_run24.bind (run row17503Orientation.signs 8 0x6094908490a2905260529281927180418431403184a0)) = box17503_8_gram519_run32 := by decide +kernel

private def box17503_8_gram519_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram519_run32.bind (run row17503Orientation.signs 3 0x6094908490a2))).map Grid.toRows)
private def box17503_8_gram519_run40 : Option (Grid 11) := box17503_8_gram519_run40Rows.map Grid.ofRows
private theorem box17503_8_gram519_run40_eq : (box17503_8_gram519_run32.bind (run row17503Orientation.signs 3 0x6094908490a2)) = box17503_8_gram519_run40 := by decide +kernel

private theorem box17503_8_gram519_run : box17503_8_gram515_right.bind (run row17503Orientation.signs 43 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381a081408186718041843184a032a0a250a310431053a850a8619440a1a381a081) = box17503_8_gram519_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381a081408186718041843184a032a0a250a310431053a850a8619440a1a381a081 box17503_8_gram519_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381a081408186718041843184a032a0a250 box17503_8_gram519_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381 box17503_8_gram519_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076 box17503_8_gram519_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x6094908490a2905260529281927180418431403184a0 box17503_8_gram519_run32_eq (box17503_8_gram519_run40_eq)))))

def box17503_8_gram519 : Tree 11 := .close 43 0x6094908490a2905260529281927180418431403184a082a021a0a98095806480431050a89076a2859184908482a3a253605297814381a081408186718041843184a032a0a250a310431053a850a8619440a1a381a081
private theorem box17503_8_gram519_checked : box17503_8_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram515_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram519_run (by decide +kernel)

def box17503_8_gram515 : Tree 11 := .split 11 0x91a4a980908191a4a980908191a4a980a071a0418431 8 10 (-122349429750259) box17503_8_gram516 box17503_8_gram519
private theorem box17503_8_gram515_checked : box17503_8_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram509_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram515_run box17503_8_gram515_left_eq box17503_8_gram515_right_eq box17503_8_gram516_checked box17503_8_gram519_checked

def box17503_8_gram509 : Tree 11 := .split 23 0x90414031431091a44031a98043109041403191a4a980431090414031431091a4a983a071a3414031438170818731 1 10 (172840822932959) box17503_8_gram510 box17503_8_gram515
theorem box17503_8_gram509_checked : box17503_8_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram508_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram509_run box17503_8_gram509_left_eq box17503_8_gram509_right_eq box17503_8_gram510_checked box17503_8_gram515_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
