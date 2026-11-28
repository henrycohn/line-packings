module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram57_left.bind (run row27141Orientation.signs 2 0x50415461))).map Grid.toRows)
private def box27141_13_gram58_run0 : Option (Grid 12) := box27141_13_gram58_run0Rows.map Grid.ofRows
private theorem box27141_13_gram58_run0_eq : (box27141_13_gram57_left.bind (run row27141Orientation.signs 2 0x50415461)) = box27141_13_gram58_run0 := by decide +kernel

private theorem box27141_13_gram58_run : box27141_13_gram57_left.bind (run row27141Orientation.signs 2 0x50415461) = box27141_13_gram58_run0 :=
  box27141_13_gram58_run0_eq

private def box27141_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram58_run0 0 0 4 6 (-41143579110369) false).map Grid.toRows)
private def box27141_13_gram58_left : Option (Grid 12) := box27141_13_gram58_leftRows.map Grid.ofRows
private theorem box27141_13_gram58_left_eq : splitChild? row27141Orientation.signs box27141_13_gram58_run0 0 0 4 6 (-41143579110369) false = box27141_13_gram58_left := by decide +kernel

private def box27141_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram58_run0 0 0 4 6 (-41143579110369) true).map Grid.toRows)
private def box27141_13_gram58_right : Option (Grid 12) := box27141_13_gram58_rightRows.map Grid.ofRows
private theorem box27141_13_gram58_right_eq : splitChild? row27141Orientation.signs box27141_13_gram58_run0 0 0 4 6 (-41143579110369) true = box27141_13_gram58_right := by decide +kernel

private def box27141_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram58_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964))).map Grid.toRows)
private def box27141_13_gram59_run0 : Option (Grid 12) := box27141_13_gram59_run0Rows.map Grid.ofRows
private theorem box27141_13_gram59_run0_eq : (box27141_13_gram58_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964)) = box27141_13_gram59_run0 := by decide +kernel

private theorem box27141_13_gram59_run : box27141_13_gram58_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964) = box27141_13_gram59_run0 :=
  box27141_13_gram59_run0_eq

private def box27141_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram59_run0 0 0 1 6 (131401637969664) false).map Grid.toRows)
private def box27141_13_gram59_left : Option (Grid 12) := box27141_13_gram59_leftRows.map Grid.ofRows
private theorem box27141_13_gram59_left_eq : splitChild? row27141Orientation.signs box27141_13_gram59_run0 0 0 1 6 (131401637969664) false = box27141_13_gram59_left := by decide +kernel

private def box27141_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram59_run0 0 0 1 6 (131401637969664) true).map Grid.toRows)
private def box27141_13_gram59_right : Option (Grid 12) := box27141_13_gram59_rightRows.map Grid.ofRows
private theorem box27141_13_gram59_right_eq : splitChild? row27141Orientation.signs box27141_13_gram59_run0 0 0 1 6 (131401637969664) true = box27141_13_gram59_right := by decide +kernel

private def box27141_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram59_left.bind (run row27141Orientation.signs 32 0xa062a2876084a8648264a064806484634263a65386b15341426032508640b165b6848164846386b154614250b6408640b4105410b06586948064846386535261506163416041))).map Grid.toRows)
private def box27141_13_gram60_run0 : Option (Grid 12) := box27141_13_gram60_run0Rows.map Grid.ofRows
private theorem box27141_13_gram60_run0_eq : (box27141_13_gram59_left.bind (run row27141Orientation.signs 32 0xa062a2876084a8648264a064806484634263a65386b15341426032508640b165b6848164846386b154614250b6408640b4105410b06586948064846386535261506163416041)) = box27141_13_gram60_run0 := by decide +kernel

private def box27141_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram60_run0.bind (run row27141Orientation.signs 3 0xa062a2876084))).map Grid.toRows)
private def box27141_13_gram60_run32 : Option (Grid 12) := box27141_13_gram60_run32Rows.map Grid.ofRows
private theorem box27141_13_gram60_run32_eq : (box27141_13_gram60_run0.bind (run row27141Orientation.signs 3 0xa062a2876084)) = box27141_13_gram60_run32 := by decide +kernel

private theorem box27141_13_gram60_run : box27141_13_gram59_left.bind (run row27141Orientation.signs 35 0xa062a2876084a8648264a064806484634263a65386b15341426032508640b165b6848164846386b154614250b6408640b4105410b06586948064846386535261506163416041) = box27141_13_gram60_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0xa062a2876084a8648264a064806484634263a65386b15341426032508640b165b6848164846386b154614250b6408640b4105410b06586948064846386535261506163416041 box27141_13_gram60_run0_eq (box27141_13_gram60_run32_eq)

def box27141_13_gram60 : Tree 12 := .close 35 0xa062a2876084a8648264a064806484634263a65386b15341426032508640b165b6848164846386b154614250b6408640b4105410b06586948064846386535261506163416041
private theorem box27141_13_gram60_checked : box27141_13_gram60.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram60_run (by decide +kernel)

private def box27141_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram59_right.bind (run row27141Orientation.signs 13 0x5261213086b998b1b05150413250b165b6915461526150616041))).map Grid.toRows)
private def box27141_13_gram61_run0 : Option (Grid 12) := box27141_13_gram61_run0Rows.map Grid.ofRows
private theorem box27141_13_gram61_run0_eq : (box27141_13_gram59_right.bind (run row27141Orientation.signs 13 0x5261213086b998b1b05150413250b165b6915461526150616041)) = box27141_13_gram61_run0 := by decide +kernel

private theorem box27141_13_gram61_run : box27141_13_gram59_right.bind (run row27141Orientation.signs 13 0x5261213086b998b1b05150413250b165b6915461526150616041) = box27141_13_gram61_run0 :=
  box27141_13_gram61_run0_eq

private def box27141_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram61_run0 0 0 4 6 (-47874222614389) false).map Grid.toRows)
private def box27141_13_gram61_left : Option (Grid 12) := box27141_13_gram61_leftRows.map Grid.ofRows
private theorem box27141_13_gram61_left_eq : splitChild? row27141Orientation.signs box27141_13_gram61_run0 0 0 4 6 (-47874222614389) false = box27141_13_gram61_left := by decide +kernel

private def box27141_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram61_run0 0 0 4 6 (-47874222614389) true).map Grid.toRows)
private def box27141_13_gram61_right : Option (Grid 12) := box27141_13_gram61_rightRows.map Grid.ofRows
private theorem box27141_13_gram61_right_eq : splitChild? row27141Orientation.signs box27141_13_gram61_run0 0 0 4 6 (-47874222614389) true = box27141_13_gram61_right := by decide +kernel

private def box27141_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram61_left.bind (run row27141Orientation.signs 19 0x8694846376a2325086408694736484635463a2635261634186312160634074a6806150616041))).map Grid.toRows)
private def box27141_13_gram62_run0 : Option (Grid 12) := box27141_13_gram62_run0Rows.map Grid.ofRows
private theorem box27141_13_gram62_run0_eq : (box27141_13_gram61_left.bind (run row27141Orientation.signs 19 0x8694846376a2325086408694736484635463a2635261634186312160634074a6806150616041)) = box27141_13_gram62_run0 := by decide +kernel

private theorem box27141_13_gram62_run : box27141_13_gram61_left.bind (run row27141Orientation.signs 19 0x8694846376a2325086408694736484635463a2635261634186312160634074a6806150616041) = box27141_13_gram62_run0 :=
  box27141_13_gram62_run0_eq

private def box27141_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram62_run0 0 0 1 6 (136941519960086) false).map Grid.toRows)
private def box27141_13_gram62_left : Option (Grid 12) := box27141_13_gram62_leftRows.map Grid.ofRows
private theorem box27141_13_gram62_left_eq : splitChild? row27141Orientation.signs box27141_13_gram62_run0 0 0 1 6 (136941519960086) false = box27141_13_gram62_left := by decide +kernel

private def box27141_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram62_run0 0 0 1 6 (136941519960086) true).map Grid.toRows)
private def box27141_13_gram62_right : Option (Grid 12) := box27141_13_gram62_rightRows.map Grid.ofRows
private theorem box27141_13_gram62_right_eq : splitChild? row27141Orientation.signs box27141_13_gram62_run0 0 0 1 6 (136941519960086) true = box27141_13_gram62_right := by decide +kernel

private def box27141_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram62_left.bind (run row27141Orientation.signs 20 0xa287a8648463a2638263a6535341325086408694a36484635263a653546153618061506163416041))).map Grid.toRows)
private def box27141_13_gram63_run0 : Option (Grid 12) := box27141_13_gram63_run0Rows.map Grid.ofRows
private theorem box27141_13_gram63_run0_eq : (box27141_13_gram62_left.bind (run row27141Orientation.signs 20 0xa287a8648463a2638263a6535341325086408694a36484635263a653546153618061506163416041)) = box27141_13_gram63_run0 := by decide +kernel

private theorem box27141_13_gram63_run : box27141_13_gram62_left.bind (run row27141Orientation.signs 20 0xa287a8648463a2638263a6535341325086408694a36484635263a653546153618061506163416041) = box27141_13_gram63_run0 :=
  box27141_13_gram63_run0_eq

def box27141_13_gram63 : Tree 12 := .close 20 0xa287a8648463a2638263a6535341325086408694a36484635263a653546153618061506163416041
private theorem box27141_13_gram63_checked : box27141_13_gram63.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram63_run (by decide +kernel)

private def box27141_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram62_right.bind (run row27141Orientation.signs 32 0xa8768694a8648463a65363828632763298b182615341325082a77386b1658694b654a8638463a263a6538632763298b1b481546153415041325082a7b1658694a36473649164a86384635463a2635263a6537632b691546153618261506163416041))).map Grid.toRows)
private def box27141_13_gram64_run0 : Option (Grid 12) := box27141_13_gram64_run0Rows.map Grid.ofRows
private theorem box27141_13_gram64_run0_eq : (box27141_13_gram62_right.bind (run row27141Orientation.signs 32 0xa8768694a8648463a65363828632763298b182615341325082a77386b1658694b654a8638463a263a6538632763298b1b481546153415041325082a7b1658694a36473649164a86384635463a2635263a6537632b691546153618261506163416041)) = box27141_13_gram64_run0 := by decide +kernel

private def box27141_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram64_run0.bind (run row27141Orientation.signs 17 0xa8768694a8648463a65363828632763298b182615341325082a77386b1658694b654))).map Grid.toRows)
private def box27141_13_gram64_run32 : Option (Grid 12) := box27141_13_gram64_run32Rows.map Grid.ofRows
private theorem box27141_13_gram64_run32_eq : (box27141_13_gram64_run0.bind (run row27141Orientation.signs 17 0xa8768694a8648463a65363828632763298b182615341325082a77386b1658694b654)) = box27141_13_gram64_run32 := by decide +kernel

private theorem box27141_13_gram64_run : box27141_13_gram62_right.bind (run row27141Orientation.signs 49 0xa8768694a8648463a65363828632763298b182615341325082a77386b1658694b654a8638463a263a6538632763298b1b481546153415041325082a7b1658694a36473649164a86384635463a2635263a6537632b691546153618261506163416041) = box27141_13_gram64_run32 :=
  run_from_eq row27141Orientation.signs 32 17 0xa8768694a8648463a65363828632763298b182615341325082a77386b1658694b654a8638463a263a6538632763298b1b481546153415041325082a7b1658694a36473649164a86384635463a2635263a6537632b691546153618261506163416041 box27141_13_gram64_run0_eq (box27141_13_gram64_run32_eq)

def box27141_13_gram64 : Tree 12 := .close 49 0xa8768694a8648463a65363828632763298b182615341325082a77386b1658694b654a8638463a263a6538632763298b1b481546153415041325082a7b1658694a36473649164a86384635463a2635263a6537632b691546153618261506163416041
private theorem box27141_13_gram64_checked : box27141_13_gram64.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram64_run (by decide +kernel)

def box27141_13_gram62 : Tree 12 := .split 19 0x8694846376a2325086408694736484635463a2635261634186312160634074a6806150616041 1 6 (136941519960086) box27141_13_gram63 box27141_13_gram64
private theorem box27141_13_gram62_checked : box27141_13_gram62.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram62_run box27141_13_gram62_left_eq box27141_13_gram62_right_eq box27141_13_gram63_checked box27141_13_gram64_checked

private def box27141_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram61_right.bind (run row27141Orientation.signs 32 0x604360a2638286b182a7a287b165b684a86482648164a0648463a2634263a65386b1b481864153413250b465b165b684a364816484635263a65386b1b48154618641534132508640b41054108694a364806484638653b061506163416041))).map Grid.toRows)
private def box27141_13_gram65_run0 : Option (Grid 12) := box27141_13_gram65_run0Rows.map Grid.ofRows
private theorem box27141_13_gram65_run0_eq : (box27141_13_gram61_right.bind (run row27141Orientation.signs 32 0x604360a2638286b182a7a287b165b684a86482648164a0648463a2634263a65386b1b481864153413250b465b165b684a364816484635263a65386b1b48154618641534132508640b41054108694a364806484638653b061506163416041)) = box27141_13_gram65_run0 := by decide +kernel

private def box27141_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram65_run0.bind (run row27141Orientation.signs 15 0x604360a2638286b182a7a287b165b684a86482648164a0648463a2634263))).map Grid.toRows)
private def box27141_13_gram65_run32 : Option (Grid 12) := box27141_13_gram65_run32Rows.map Grid.ofRows
private theorem box27141_13_gram65_run32_eq : (box27141_13_gram65_run0.bind (run row27141Orientation.signs 15 0x604360a2638286b182a7a287b165b684a86482648164a0648463a2634263)) = box27141_13_gram65_run32 := by decide +kernel

private theorem box27141_13_gram65_run : box27141_13_gram61_right.bind (run row27141Orientation.signs 47 0x604360a2638286b182a7a287b165b684a86482648164a0648463a2634263a65386b1b481864153413250b465b165b684a364816484635263a65386b1b48154618641534132508640b41054108694a364806484638653b061506163416041) = box27141_13_gram65_run32 :=
  run_from_eq row27141Orientation.signs 32 15 0x604360a2638286b182a7a287b165b684a86482648164a0648463a2634263a65386b1b481864153413250b465b165b684a364816484635263a65386b1b48154618641534132508640b41054108694a364806484638653b061506163416041 box27141_13_gram65_run0_eq (box27141_13_gram65_run32_eq)

def box27141_13_gram65 : Tree 12 := .close 47 0x604360a2638286b182a7a287b165b684a86482648164a0648463a2634263a65386b1b481864153413250b465b165b684a364816484635263a65386b1b48154618641534132508640b41054108694a364806484638653b061506163416041
private theorem box27141_13_gram65_checked : box27141_13_gram65.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram65_run (by decide +kernel)

def box27141_13_gram61 : Tree 12 := .split 13 0x5261213086b998b1b05150413250b165b6915461526150616041 4 6 (-47874222614389) box27141_13_gram62 box27141_13_gram65
private theorem box27141_13_gram61_checked : box27141_13_gram61.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram61_run box27141_13_gram61_left_eq box27141_13_gram61_right_eq box27141_13_gram62_checked box27141_13_gram65_checked

def box27141_13_gram59 : Tree 12 := .split 4 0x639493a463a4a964 1 6 (131401637969664) box27141_13_gram60 box27141_13_gram61
private theorem box27141_13_gram59_checked : box27141_13_gram59.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram59_run box27141_13_gram59_left_eq box27141_13_gram59_right_eq box27141_13_gram60_checked box27141_13_gram61_checked

private def box27141_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram58_right.bind (run row27141Orientation.signs 32 0x21b882a7b296b165b6846184a864a2649264826484634263a653864163415341426021606340b465b68461846084a3648064846386b154b1b681b481546186406340b165b6846184608481648064846386b1b6408640b410b496b16586b480648463b06163418631b6406340b41054106310b06550616041))).map Grid.toRows)
private def box27141_13_gram66_run0 : Option (Grid 12) := box27141_13_gram66_run0Rows.map Grid.ofRows
private theorem box27141_13_gram66_run0_eq : (box27141_13_gram58_right.bind (run row27141Orientation.signs 32 0x21b882a7b296b165b6846184a864a2649264826484634263a653864163415341426021606340b465b68461846084a3648064846386b154b1b681b481546186406340b165b6846184608481648064846386b1b6408640b410b496b16586b480648463b06163418631b6406340b41054106310b06550616041)) = box27141_13_gram66_run0 := by decide +kernel

private def box27141_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram66_run0.bind (run row27141Orientation.signs 28 0x21b882a7b296b165b6846184a864a2649264826484634263a653864163415341426021606340b465b68461846084a3648064846386b154b1))).map Grid.toRows)
private def box27141_13_gram66_run32 : Option (Grid 12) := box27141_13_gram66_run32Rows.map Grid.ofRows
private theorem box27141_13_gram66_run32_eq : (box27141_13_gram66_run0.bind (run row27141Orientation.signs 28 0x21b882a7b296b165b6846184a864a2649264826484634263a653864163415341426021606340b465b68461846084a3648064846386b154b1)) = box27141_13_gram66_run32 := by decide +kernel

private theorem box27141_13_gram66_run : box27141_13_gram58_right.bind (run row27141Orientation.signs 60 0x21b882a7b296b165b6846184a864a2649264826484634263a653864163415341426021606340b465b68461846084a3648064846386b154b1b681b481546186406340b165b6846184608481648064846386b1b6408640b410b496b16586b480648463b06163418631b6406340b41054106310b06550616041) = box27141_13_gram66_run32 :=
  run_from_eq row27141Orientation.signs 32 28 0x21b882a7b296b165b6846184a864a2649264826484634263a653864163415341426021606340b465b68461846084a3648064846386b154b1b681b481546186406340b165b6846184608481648064846386b1b6408640b410b496b16586b480648463b06163418631b6406340b41054106310b06550616041 box27141_13_gram66_run0_eq (box27141_13_gram66_run32_eq)

def box27141_13_gram66 : Tree 12 := .close 60 0x21b882a7b296b165b6846184a864a2649264826484634263a653864163415341426021606340b465b68461846084a3648064846386b154b1b681b481546186406340b165b6846184608481648064846386b1b6408640b410b496b16586b480648463b06163418631b6406340b41054106310b06550616041
private theorem box27141_13_gram66_checked : box27141_13_gram66.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram66_run (by decide +kernel)

def box27141_13_gram58 : Tree 12 := .split 2 0x50415461 4 6 (-41143579110369) box27141_13_gram59 box27141_13_gram66
theorem box27141_13_gram58_checked : box27141_13_gram58.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram58_run box27141_13_gram58_left_eq box27141_13_gram58_right_eq box27141_13_gram59_checked box27141_13_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
