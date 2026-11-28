module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1577_left.bind (run row27686Orientation.signs 7 0x3210213032102130321021733271))).map Grid.toRows)
private def box27686_30_gram1578_run0 : Option (Grid 12) := box27686_30_gram1578_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1578_run0_eq : (box27686_30_gram1577_left.bind (run row27686Orientation.signs 7 0x3210213032102130321021733271)) = box27686_30_gram1578_run0 := by decide +kernel

private theorem box27686_30_gram1578_run : box27686_30_gram1577_left.bind (run row27686Orientation.signs 7 0x3210213032102130321021733271) = box27686_30_gram1578_run0 :=
  box27686_30_gram1578_run0_eq

private def box27686_30_gram1578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1578_run0 0 0 3 7 (92198149702507) false).map Grid.toRows)
private def box27686_30_gram1578_left : Option (Grid 12) := box27686_30_gram1578_leftRows.map Grid.ofRows
private theorem box27686_30_gram1578_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1578_run0 0 0 3 7 (92198149702507) false = box27686_30_gram1578_left := by decide +kernel

private def box27686_30_gram1578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1578_run0 0 0 3 7 (92198149702507) true).map Grid.toRows)
private def box27686_30_gram1578_right : Option (Grid 12) := box27686_30_gram1578_rightRows.map Grid.ofRows
private theorem box27686_30_gram1578_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1578_run0 0 0 3 7 (92198149702507) true = box27686_30_gram1578_right := by decide +kernel

private theorem box27686_30_gram1579_run : box27686_30_gram1578_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1578_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1578_left

private def box27686_30_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1578_left 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram1579_left : Option (Grid 12) := box27686_30_gram1579_leftRows.map Grid.ofRows
private theorem box27686_30_gram1579_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1578_left 0 0 1 10 (52331092921398) false = box27686_30_gram1579_left := by decide +kernel

private def box27686_30_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1578_left 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram1579_right : Option (Grid 12) := box27686_30_gram1579_rightRows.map Grid.ofRows
private theorem box27686_30_gram1579_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1578_left 0 0 1 10 (52331092921398) true = box27686_30_gram1579_right := by decide +kernel

private theorem box27686_30_gram1580_run : box27686_30_gram1579_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1579_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1579_left

private def box27686_30_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1579_left 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1580_left : Option (Grid 12) := box27686_30_gram1580_leftRows.map Grid.ofRows
private theorem box27686_30_gram1580_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1579_left 0 0 1 7 (-95592057053141) false = box27686_30_gram1580_left := by decide +kernel

private def box27686_30_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1579_left 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1580_right : Option (Grid 12) := box27686_30_gram1580_rightRows.map Grid.ofRows
private theorem box27686_30_gram1580_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1579_left 0 0 1 7 (-95592057053141) true = box27686_30_gram1580_right := by decide +kernel

private def box27686_30_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1580_left.bind (run row27686Orientation.signs 30 0x807487a1408184718031872184a08490983084a781a7807387a2a08282a1a271a251a0518431502182302130321082732173a4714371327187317031))).map Grid.toRows)
private def box27686_30_gram1581_run0 : Option (Grid 12) := box27686_30_gram1581_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1581_run0_eq : (box27686_30_gram1580_left.bind (run row27686Orientation.signs 30 0x807487a1408184718031872184a08490983084a781a7807387a2a08282a1a271a251a0518431502182302130321082732173a4714371327187317031)) = box27686_30_gram1581_run0 := by decide +kernel

private theorem box27686_30_gram1581_run : box27686_30_gram1580_left.bind (run row27686Orientation.signs 30 0x807487a1408184718031872184a08490983084a781a7807387a2a08282a1a271a251a0518431502182302130321082732173a4714371327187317031) = box27686_30_gram1581_run0 :=
  box27686_30_gram1581_run0_eq

def box27686_30_gram1581 : Tree 12 := .close 30 0x807487a1408184718031872184a08490983084a781a7807387a2a08282a1a271a251a0518431502182302130321082732173a4714371327187317031
private theorem box27686_30_gram1581_checked : box27686_30_gram1581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1580_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1581_run (by decide +kernel)

private def box27686_30_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1580_right.bind (run row27686Orientation.signs 4 0xa341a47184714371))).map Grid.toRows)
private def box27686_30_gram1582_run0 : Option (Grid 12) := box27686_30_gram1582_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1582_run0_eq : (box27686_30_gram1580_right.bind (run row27686Orientation.signs 4 0xa341a47184714371)) = box27686_30_gram1582_run0 := by decide +kernel

private theorem box27686_30_gram1582_run : box27686_30_gram1580_right.bind (run row27686Orientation.signs 4 0xa341a47184714371) = box27686_30_gram1582_run0 :=
  box27686_30_gram1582_run0_eq

private def box27686_30_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1582_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram1582_left : Option (Grid 12) := box27686_30_gram1582_leftRows.map Grid.ofRows
private theorem box27686_30_gram1582_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1582_run0 0 0 3 7 (80466550703160) false = box27686_30_gram1582_left := by decide +kernel

private def box27686_30_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1582_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram1582_right : Option (Grid 12) := box27686_30_gram1582_rightRows.map Grid.ofRows
private theorem box27686_30_gram1582_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1582_run0 0 0 3 7 (80466550703160) true = box27686_30_gram1582_right := by decide +kernel

private def box27686_30_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1582_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1583_run0 : Option (Grid 12) := box27686_30_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1583_run0_eq : (box27686_30_gram1582_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031)) = box27686_30_gram1583_run0 := by decide +kernel

private theorem box27686_30_gram1583_run : box27686_30_gram1582_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031) = box27686_30_gram1583_run0 :=
  box27686_30_gram1583_run0_eq

def box27686_30_gram1583 : Tree 12 := .close 10 0x87418490983084a78173807387a187a3a3717031
private theorem box27686_30_gram1583_checked : box27686_30_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1582_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1583_run (by decide +kernel)

private def box27686_30_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1582_right.bind (run row27686Orientation.signs 13 0x8741849098308173807387a1873282a1a2712130827332717031))).map Grid.toRows)
private def box27686_30_gram1584_run0 : Option (Grid 12) := box27686_30_gram1584_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1584_run0_eq : (box27686_30_gram1582_right.bind (run row27686Orientation.signs 13 0x8741849098308173807387a1873282a1a2712130827332717031)) = box27686_30_gram1584_run0 := by decide +kernel

private theorem box27686_30_gram1584_run : box27686_30_gram1582_right.bind (run row27686Orientation.signs 13 0x8741849098308173807387a1873282a1a2712130827332717031) = box27686_30_gram1584_run0 :=
  box27686_30_gram1584_run0_eq

def box27686_30_gram1584 : Tree 12 := .close 13 0x8741849098308173807387a1873282a1a2712130827332717031
private theorem box27686_30_gram1584_checked : box27686_30_gram1584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1582_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1584_run (by decide +kernel)

def box27686_30_gram1582 : Tree 12 := .split 4 0xa341a47184714371 3 7 (80466550703160) box27686_30_gram1583 box27686_30_gram1584
private theorem box27686_30_gram1582_checked : box27686_30_gram1582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1580_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1582_run box27686_30_gram1582_left_eq box27686_30_gram1582_right_eq box27686_30_gram1583_checked box27686_30_gram1584_checked

def box27686_30_gram1580 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1581 box27686_30_gram1582
private theorem box27686_30_gram1580_checked : box27686_30_gram1580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1579_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1580_run box27686_30_gram1580_left_eq box27686_30_gram1580_right_eq box27686_30_gram1581_checked box27686_30_gram1582_checked

private theorem box27686_30_gram1585_run : box27686_30_gram1579_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1579_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1579_right

private def box27686_30_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1579_right 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1585_left : Option (Grid 12) := box27686_30_gram1585_leftRows.map Grid.ofRows
private theorem box27686_30_gram1585_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1579_right 0 0 1 7 (-95592057053141) false = box27686_30_gram1585_left := by decide +kernel

private def box27686_30_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1579_right 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1585_right : Option (Grid 12) := box27686_30_gram1585_rightRows.map Grid.ofRows
private theorem box27686_30_gram1585_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1579_right 0 0 1 7 (-95592057053141) true = box27686_30_gram1585_right := by decide +kernel

private def box27686_30_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1585_left.bind (run row27686Orientation.signs 29 0x8174817387a184a0849084a78493a083a073807398328732703282a1a2719231a321213032108273a27121303210923021309173a47143713271))).map Grid.toRows)
private def box27686_30_gram1586_run0 : Option (Grid 12) := box27686_30_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1586_run0_eq : (box27686_30_gram1585_left.bind (run row27686Orientation.signs 29 0x8174817387a184a0849084a78493a083a073807398328732703282a1a2719231a321213032108273a27121303210923021309173a47143713271)) = box27686_30_gram1586_run0 := by decide +kernel

private theorem box27686_30_gram1586_run : box27686_30_gram1585_left.bind (run row27686Orientation.signs 29 0x8174817387a184a0849084a78493a083a073807398328732703282a1a2719231a321213032108273a27121303210923021309173a47143713271) = box27686_30_gram1586_run0 :=
  box27686_30_gram1586_run0_eq

def box27686_30_gram1586 : Tree 12 := .close 29 0x8174817387a184a0849084a78493a083a073807398328732703282a1a2719231a321213032108273a27121303210923021309173a47143713271
private theorem box27686_30_gram1586_checked : box27686_30_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1585_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1586_run (by decide +kernel)

private def box27686_30_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1585_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_30_gram1587_run0 : Option (Grid 12) := box27686_30_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1587_run0_eq : (box27686_30_gram1585_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_30_gram1587_run0 := by decide +kernel

private theorem box27686_30_gram1587_run : box27686_30_gram1585_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_30_gram1587_run0 :=
  box27686_30_gram1587_run0_eq

private def box27686_30_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1587_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram1587_left : Option (Grid 12) := box27686_30_gram1587_leftRows.map Grid.ofRows
private theorem box27686_30_gram1587_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1587_run0 0 0 3 7 (80466550703160) false = box27686_30_gram1587_left := by decide +kernel

private def box27686_30_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1587_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram1587_right : Option (Grid 12) := box27686_30_gram1587_rightRows.map Grid.ofRows
private theorem box27686_30_gram1587_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1587_run0 0 0 3 7 (80466550703160) true = box27686_30_gram1587_right := by decide +kernel

private def box27686_30_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1587_left.bind (run row27686Orientation.signs 10 0x81748490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1588_run0 : Option (Grid 12) := box27686_30_gram1588_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1588_run0_eq : (box27686_30_gram1587_left.bind (run row27686Orientation.signs 10 0x81748490983084a78173807387a187a3a3717031)) = box27686_30_gram1588_run0 := by decide +kernel

private theorem box27686_30_gram1588_run : box27686_30_gram1587_left.bind (run row27686Orientation.signs 10 0x81748490983084a78173807387a187a3a3717031) = box27686_30_gram1588_run0 :=
  box27686_30_gram1588_run0_eq

def box27686_30_gram1588 : Tree 12 := .close 10 0x81748490983084a78173807387a187a3a3717031
private theorem box27686_30_gram1588_checked : box27686_30_gram1588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1587_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1588_run (by decide +kernel)

private def box27686_30_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1587_right.bind (run row27686Orientation.signs 21 0x87418490983084a78173807387a1872182a1a2718273321021303210213032102130a273327187317031))).map Grid.toRows)
private def box27686_30_gram1589_run0 : Option (Grid 12) := box27686_30_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1589_run0_eq : (box27686_30_gram1587_right.bind (run row27686Orientation.signs 21 0x87418490983084a78173807387a1872182a1a2718273321021303210213032102130a273327187317031)) = box27686_30_gram1589_run0 := by decide +kernel

private theorem box27686_30_gram1589_run : box27686_30_gram1587_right.bind (run row27686Orientation.signs 21 0x87418490983084a78173807387a1872182a1a2718273321021303210213032102130a273327187317031) = box27686_30_gram1589_run0 :=
  box27686_30_gram1589_run0_eq

def box27686_30_gram1589 : Tree 12 := .close 21 0x87418490983084a78173807387a1872182a1a2718273321021303210213032102130a273327187317031
private theorem box27686_30_gram1589_checked : box27686_30_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1587_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1589_run (by decide +kernel)

def box27686_30_gram1587 : Tree 12 := .split 2 0xa4718471 3 7 (80466550703160) box27686_30_gram1588 box27686_30_gram1589
private theorem box27686_30_gram1587_checked : box27686_30_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1585_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1587_run box27686_30_gram1587_left_eq box27686_30_gram1587_right_eq box27686_30_gram1588_checked box27686_30_gram1589_checked

def box27686_30_gram1585 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1586 box27686_30_gram1587
private theorem box27686_30_gram1585_checked : box27686_30_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1579_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1585_run box27686_30_gram1585_left_eq box27686_30_gram1585_right_eq box27686_30_gram1586_checked box27686_30_gram1587_checked

def box27686_30_gram1579 : Tree 12 := .split 0 0x0 1 10 (52331092921398) box27686_30_gram1580 box27686_30_gram1585
private theorem box27686_30_gram1579_checked : box27686_30_gram1579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1578_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1579_run box27686_30_gram1579_left_eq box27686_30_gram1579_right_eq box27686_30_gram1580_checked box27686_30_gram1585_checked

private def box27686_30_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1578_right.bind (run row27686Orientation.signs 14 0x71a887a187318721713282a1a2713210827321303210a25121303271))).map Grid.toRows)
private def box27686_30_gram1590_run0 : Option (Grid 12) := box27686_30_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1590_run0_eq : (box27686_30_gram1578_right.bind (run row27686Orientation.signs 14 0x71a887a187318721713282a1a2713210827321303210a25121303271)) = box27686_30_gram1590_run0 := by decide +kernel

private theorem box27686_30_gram1590_run : box27686_30_gram1578_right.bind (run row27686Orientation.signs 14 0x71a887a187318721713282a1a2713210827321303210a25121303271) = box27686_30_gram1590_run0 :=
  box27686_30_gram1590_run0_eq

def box27686_30_gram1590 : Tree 12 := .close 14 0x71a887a187318721713282a1a2713210827321303210a25121303271
private theorem box27686_30_gram1590_checked : box27686_30_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1578_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1590_run (by decide +kernel)

def box27686_30_gram1578 : Tree 12 := .split 7 0x3210213032102130321021733271 3 7 (92198149702507) box27686_30_gram1579 box27686_30_gram1590
theorem box27686_30_gram1578_checked : box27686_30_gram1578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1577_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1578_run box27686_30_gram1578_left_eq box27686_30_gram1578_right_eq box27686_30_gram1579_checked box27686_30_gram1590_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
