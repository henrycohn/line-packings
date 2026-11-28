module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram256_run : box19941_30_gram218_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram218_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram218_right

private def box19941_30_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram218_right 0 0 4 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram256_left : Option (Grid 12) := box19941_30_gram256_leftRows.map Grid.ofRows
private theorem box19941_30_gram256_left_eq : splitChild? row19941Orientation.signs box19941_30_gram218_right 0 0 4 11 (97240534856990) false = box19941_30_gram256_left := by decide +kernel

private def box19941_30_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram218_right 0 0 4 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram256_right : Option (Grid 12) := box19941_30_gram256_rightRows.map Grid.ofRows
private theorem box19941_30_gram256_right_eq : splitChild? row19941Orientation.signs box19941_30_gram218_right 0 0 4 11 (97240534856990) true = box19941_30_gram256_right := by decide +kernel

private theorem box19941_30_gram257_run : box19941_30_gram256_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram256_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram256_left

private def box19941_30_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram256_left 0 0 1 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram257_left : Option (Grid 12) := box19941_30_gram257_leftRows.map Grid.ofRows
private theorem box19941_30_gram257_left_eq : splitChild? row19941Orientation.signs box19941_30_gram256_left 0 0 1 11 (52331092921398) false = box19941_30_gram257_left := by decide +kernel

private def box19941_30_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram256_left 0 0 1 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram257_right : Option (Grid 12) := box19941_30_gram257_rightRows.map Grid.ofRows
private theorem box19941_30_gram257_right_eq : splitChild? row19941Orientation.signs box19941_30_gram256_left 0 0 1 11 (52331092921398) true = box19941_30_gram257_right := by decide +kernel

private def box19941_30_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram257_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051))).map Grid.toRows)
private def box19941_30_gram258_run0 : Option (Grid 12) := box19941_30_gram258_run0Rows.map Grid.ofRows
private theorem box19941_30_gram258_run0_eq : (box19941_30_gram257_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051)) = box19941_30_gram258_run0 := by decide +kernel

private theorem box19941_30_gram258_run : box19941_30_gram257_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051) = box19941_30_gram258_run0 :=
  box19941_30_gram258_run0_eq

private def box19941_30_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram258_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram258_left : Option (Grid 12) := box19941_30_gram258_leftRows.map Grid.ofRows
private theorem box19941_30_gram258_left_eq : splitChild? row19941Orientation.signs box19941_30_gram258_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram258_left := by decide +kernel

private def box19941_30_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram258_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram258_right : Option (Grid 12) := box19941_30_gram258_rightRows.map Grid.ofRows
private theorem box19941_30_gram258_right_eq : splitChild? row19941Orientation.signs box19941_30_gram258_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram258_right := by decide +kernel

private def box19941_30_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram258_left.bind (run row19941Orientation.signs 2 0x43baa3b1))).map Grid.toRows)
private def box19941_30_gram259_run0 : Option (Grid 12) := box19941_30_gram259_run0Rows.map Grid.ofRows
private theorem box19941_30_gram259_run0_eq : (box19941_30_gram258_left.bind (run row19941Orientation.signs 2 0x43baa3b1)) = box19941_30_gram259_run0 := by decide +kernel

private theorem box19941_30_gram259_run : box19941_30_gram258_left.bind (run row19941Orientation.signs 2 0x43baa3b1) = box19941_30_gram259_run0 :=
  box19941_30_gram259_run0_eq

private def box19941_30_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram259_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram259_left : Option (Grid 12) := box19941_30_gram259_leftRows.map Grid.ofRows
private theorem box19941_30_gram259_left_eq : splitChild? row19941Orientation.signs box19941_30_gram259_run0 0 0 1 11 (41103732437500) false = box19941_30_gram259_left := by decide +kernel

private def box19941_30_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram259_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram259_right : Option (Grid 12) := box19941_30_gram259_rightRows.map Grid.ofRows
private theorem box19941_30_gram259_right_eq : splitChild? row19941Orientation.signs box19941_30_gram259_run0 0 0 1 11 (41103732437500) true = box19941_30_gram259_right := by decide +kernel

private def box19941_30_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram259_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram260_run0 : Option (Grid 12) := box19941_30_gram260_run0Rows.map Grid.ofRows
private theorem box19941_30_gram260_run0_eq : (box19941_30_gram259_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram260_run0 := by decide +kernel

private theorem box19941_30_gram260_run : box19941_30_gram259_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram260_run0 :=
  box19941_30_gram260_run0_eq

private def box19941_30_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram260_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram260_left : Option (Grid 12) := box19941_30_gram260_leftRows.map Grid.ofRows
private theorem box19941_30_gram260_left_eq : splitChild? row19941Orientation.signs box19941_30_gram260_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram260_left := by decide +kernel

private def box19941_30_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram260_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram260_right : Option (Grid 12) := box19941_30_gram260_rightRows.map Grid.ofRows
private theorem box19941_30_gram260_right_eq : splitChild? row19941Orientation.signs box19941_30_gram260_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram260_right := by decide +kernel

private def box19941_30_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram260_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram261_run0 : Option (Grid 12) := box19941_30_gram261_run0Rows.map Grid.ofRows
private theorem box19941_30_gram261_run0_eq : (box19941_30_gram260_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram261_run0 := by decide +kernel

private theorem box19941_30_gram261_run : box19941_30_gram260_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram261_run0 :=
  box19941_30_gram261_run0_eq

private def box19941_30_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram261_run0 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram261_left : Option (Grid 12) := box19941_30_gram261_leftRows.map Grid.ofRows
private theorem box19941_30_gram261_left_eq : splitChild? row19941Orientation.signs box19941_30_gram261_run0 0 0 4 11 (86013174373092) false = box19941_30_gram261_left := by decide +kernel

private def box19941_30_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram261_run0 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram261_right : Option (Grid 12) := box19941_30_gram261_rightRows.map Grid.ofRows
private theorem box19941_30_gram261_right_eq : splitChild? row19941Orientation.signs box19941_30_gram261_run0 0 0 4 11 (86013174373092) true = box19941_30_gram261_right := by decide +kernel

private def box19941_30_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram261_left.bind (run row19941Orientation.signs 7 0x605250413240425354b143b140b1))).map Grid.toRows)
private def box19941_30_gram262_run0 : Option (Grid 12) := box19941_30_gram262_run0Rows.map Grid.ofRows
private theorem box19941_30_gram262_run0_eq : (box19941_30_gram261_left.bind (run row19941Orientation.signs 7 0x605250413240425354b143b140b1)) = box19941_30_gram262_run0 := by decide +kernel

private theorem box19941_30_gram262_run : box19941_30_gram261_left.bind (run row19941Orientation.signs 7 0x605250413240425354b143b140b1) = box19941_30_gram262_run0 :=
  box19941_30_gram262_run0_eq

private def box19941_30_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram262_run0 0 0 1 11 (35490052195551) false).map Grid.toRows)
private def box19941_30_gram262_left : Option (Grid 12) := box19941_30_gram262_leftRows.map Grid.ofRows
private theorem box19941_30_gram262_left_eq : splitChild? row19941Orientation.signs box19941_30_gram262_run0 0 0 1 11 (35490052195551) false = box19941_30_gram262_left := by decide +kernel

private def box19941_30_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram262_run0 0 0 1 11 (35490052195551) true).map Grid.toRows)
private def box19941_30_gram262_right : Option (Grid 12) := box19941_30_gram262_rightRows.map Grid.ofRows
private theorem box19941_30_gram262_right_eq : splitChild? row19941Orientation.signs box19941_30_gram262_run0 0 0 1 11 (35490052195551) true = box19941_30_gram262_right := by decide +kernel

private def box19941_30_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram262_left.bind (run row19941Orientation.signs 19 0x53212130321032b521535362653221b032406320b210321021b5425354b153b143b140b1b031))).map Grid.toRows)
private def box19941_30_gram263_run0 : Option (Grid 12) := box19941_30_gram263_run0Rows.map Grid.ofRows
private theorem box19941_30_gram263_run0_eq : (box19941_30_gram262_left.bind (run row19941Orientation.signs 19 0x53212130321032b521535362653221b032406320b210321021b5425354b153b143b140b1b031)) = box19941_30_gram263_run0 := by decide +kernel

private theorem box19941_30_gram263_run : box19941_30_gram262_left.bind (run row19941Orientation.signs 19 0x53212130321032b521535362653221b032406320b210321021b5425354b153b143b140b1b031) = box19941_30_gram263_run0 :=
  box19941_30_gram263_run0_eq

def box19941_30_gram263 : Tree 12 := .close 19 0x53212130321032b521535362653221b032406320b210321021b5425354b153b143b140b1b031
private theorem box19941_30_gram263_checked : box19941_30_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram262_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram263_run (by decide +kernel)

private def box19941_30_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram262_right.bind (run row19941Orientation.signs 19 0x10535362653250b163515341504161b03240b65254b143b142b140b1b671b051b731b031b210))).map Grid.toRows)
private def box19941_30_gram264_run0 : Option (Grid 12) := box19941_30_gram264_run0Rows.map Grid.ofRows
private theorem box19941_30_gram264_run0_eq : (box19941_30_gram262_right.bind (run row19941Orientation.signs 19 0x10535362653250b163515341504161b03240b65254b143b142b140b1b671b051b731b031b210)) = box19941_30_gram264_run0 := by decide +kernel

private theorem box19941_30_gram264_run : box19941_30_gram262_right.bind (run row19941Orientation.signs 19 0x10535362653250b163515341504161b03240b65254b143b142b140b1b671b051b731b031b210) = box19941_30_gram264_run0 :=
  box19941_30_gram264_run0_eq

def box19941_30_gram264 : Tree 12 := .close 19 0x10535362653250b163515341504161b03240b65254b143b142b140b1b671b051b731b031b210
private theorem box19941_30_gram264_checked : box19941_30_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram262_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram264_run (by decide +kernel)

def box19941_30_gram262 : Tree 12 := .split 7 0x605250413240425354b143b140b1 1 11 (35490052195551) box19941_30_gram263 box19941_30_gram264
private theorem box19941_30_gram262_checked : box19941_30_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram261_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram262_run box19941_30_gram262_left_eq box19941_30_gram262_right_eq box19941_30_gram263_checked box19941_30_gram264_checked

private def box19941_30_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram261_right.bind (run row19941Orientation.signs 8 0x6320605250413240425354b143b140b1))).map Grid.toRows)
private def box19941_30_gram265_run0 : Option (Grid 12) := box19941_30_gram265_run0Rows.map Grid.ofRows
private theorem box19941_30_gram265_run0_eq : (box19941_30_gram261_right.bind (run row19941Orientation.signs 8 0x6320605250413240425354b143b140b1)) = box19941_30_gram265_run0 := by decide +kernel

private theorem box19941_30_gram265_run : box19941_30_gram261_right.bind (run row19941Orientation.signs 8 0x6320605250413240425354b143b140b1) = box19941_30_gram265_run0 :=
  box19941_30_gram265_run0_eq

private def box19941_30_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram265_run0 0 0 1 11 (35490052195551) false).map Grid.toRows)
private def box19941_30_gram265_left : Option (Grid 12) := box19941_30_gram265_leftRows.map Grid.ofRows
private theorem box19941_30_gram265_left_eq : splitChild? row19941Orientation.signs box19941_30_gram265_run0 0 0 1 11 (35490052195551) false = box19941_30_gram265_left := by decide +kernel

private def box19941_30_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram265_run0 0 0 1 11 (35490052195551) true).map Grid.toRows)
private def box19941_30_gram265_right : Option (Grid 12) := box19941_30_gram265_rightRows.map Grid.ofRows
private theorem box19941_30_gram265_right_eq : splitChild? row19941Orientation.signs box19941_30_gram265_run0 0 0 1 11 (35490052195551) true = box19941_30_gram265_right := by decide +kernel

private def box19941_30_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram265_left.bind (run row19941Orientation.signs 13 0x312032b52153536265323240425354b153b143b140b1b251b031))).map Grid.toRows)
private def box19941_30_gram266_run0 : Option (Grid 12) := box19941_30_gram266_run0Rows.map Grid.ofRows
private theorem box19941_30_gram266_run0_eq : (box19941_30_gram265_left.bind (run row19941Orientation.signs 13 0x312032b52153536265323240425354b153b143b140b1b251b031)) = box19941_30_gram266_run0 := by decide +kernel

private theorem box19941_30_gram266_run : box19941_30_gram265_left.bind (run row19941Orientation.signs 13 0x312032b52153536265323240425354b153b143b140b1b251b031) = box19941_30_gram266_run0 :=
  box19941_30_gram266_run0_eq

def box19941_30_gram266 : Tree 12 := .close 13 0x312032b52153536265323240425354b153b143b140b1b251b031
private theorem box19941_30_gram266_checked : box19941_30_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram265_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram266_run (by decide +kernel)

private def box19941_30_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram265_right.bind (run row19941Orientation.signs 11 0x10535362653250b153415041324042b554b140b1b051))).map Grid.toRows)
private def box19941_30_gram267_run0 : Option (Grid 12) := box19941_30_gram267_run0Rows.map Grid.ofRows
private theorem box19941_30_gram267_run0_eq : (box19941_30_gram265_right.bind (run row19941Orientation.signs 11 0x10535362653250b153415041324042b554b140b1b051)) = box19941_30_gram267_run0 := by decide +kernel

private theorem box19941_30_gram267_run : box19941_30_gram265_right.bind (run row19941Orientation.signs 11 0x10535362653250b153415041324042b554b140b1b051) = box19941_30_gram267_run0 :=
  box19941_30_gram267_run0_eq

def box19941_30_gram267 : Tree 12 := .close 11 0x10535362653250b153415041324042b554b140b1b051
private theorem box19941_30_gram267_checked : box19941_30_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram265_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram267_run (by decide +kernel)

def box19941_30_gram265 : Tree 12 := .split 8 0x6320605250413240425354b143b140b1 1 11 (35490052195551) box19941_30_gram266 box19941_30_gram267
private theorem box19941_30_gram265_checked : box19941_30_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram261_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram265_run box19941_30_gram265_left_eq box19941_30_gram265_right_eq box19941_30_gram266_checked box19941_30_gram267_checked

def box19941_30_gram261 : Tree 12 := .split 1 0xb031 4 11 (86013174373092) box19941_30_gram262 box19941_30_gram265
private theorem box19941_30_gram261_checked : box19941_30_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram260_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram261_run box19941_30_gram261_left_eq box19941_30_gram261_right_eq box19941_30_gram262_checked box19941_30_gram265_checked

private def box19941_30_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram260_right.bind (run row19941Orientation.signs 14 0x52b3b253536265323251532121b063203210b05221b0b253b031b210))).map Grid.toRows)
private def box19941_30_gram268_run0 : Option (Grid 12) := box19941_30_gram268_run0Rows.map Grid.ofRows
private theorem box19941_30_gram268_run0_eq : (box19941_30_gram260_right.bind (run row19941Orientation.signs 14 0x52b3b253536265323251532121b063203210b05221b0b253b031b210)) = box19941_30_gram268_run0 := by decide +kernel

private theorem box19941_30_gram268_run : box19941_30_gram260_right.bind (run row19941Orientation.signs 14 0x52b3b253536265323251532121b063203210b05221b0b253b031b210) = box19941_30_gram268_run0 :=
  box19941_30_gram268_run0_eq

def box19941_30_gram268 : Tree 12 := .close 14 0x52b3b253536265323251532121b063203210b05221b0b253b031b210
private theorem box19941_30_gram268_checked : box19941_30_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram260_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram268_run (by decide +kernel)

def box19941_30_gram260 : Tree 12 := .split 1 0xb031 3 11 (-108467895340889) box19941_30_gram261 box19941_30_gram268
private theorem box19941_30_gram260_checked : box19941_30_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram259_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram260_run box19941_30_gram260_left_eq box19941_30_gram260_right_eq box19941_30_gram261_checked box19941_30_gram268_checked

private def box19941_30_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram259_right.bind (run row19941Orientation.signs 19 0x43b553626532632032102153435121503240531043b150b1435142b550b454b140b1b051b031))).map Grid.toRows)
private def box19941_30_gram269_run0 : Option (Grid 12) := box19941_30_gram269_run0Rows.map Grid.ofRows
private theorem box19941_30_gram269_run0_eq : (box19941_30_gram259_right.bind (run row19941Orientation.signs 19 0x43b553626532632032102153435121503240531043b150b1435142b550b454b140b1b051b031)) = box19941_30_gram269_run0 := by decide +kernel

private theorem box19941_30_gram269_run : box19941_30_gram259_right.bind (run row19941Orientation.signs 19 0x43b553626532632032102153435121503240531043b150b1435142b550b454b140b1b051b031) = box19941_30_gram269_run0 :=
  box19941_30_gram269_run0_eq

def box19941_30_gram269 : Tree 12 := .close 19 0x43b553626532632032102153435121503240531043b150b1435142b550b454b140b1b051b031
private theorem box19941_30_gram269_checked : box19941_30_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram259_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram269_run (by decide +kernel)

def box19941_30_gram259 : Tree 12 := .split 2 0x43baa3b1 1 11 (41103732437500) box19941_30_gram260 box19941_30_gram269
private theorem box19941_30_gram259_checked : box19941_30_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram258_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram259_run box19941_30_gram259_left_eq box19941_30_gram259_right_eq box19941_30_gram260_checked box19941_30_gram269_checked

private def box19941_30_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram258_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231))).map Grid.toRows)
private def box19941_30_gram270_run0 : Option (Grid 12) := box19941_30_gram270_run0Rows.map Grid.ofRows
private theorem box19941_30_gram270_run0_eq : (box19941_30_gram258_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231)) = box19941_30_gram270_run0 := by decide +kernel

private theorem box19941_30_gram270_run : box19941_30_gram258_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231) = box19941_30_gram270_run0 :=
  box19941_30_gram270_run0_eq

def box19941_30_gram270 : Tree 12 := .close 5 0x52315321213032b5b231
private theorem box19941_30_gram270_checked : box19941_30_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram258_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram270_run (by decide +kernel)

def box19941_30_gram258 : Tree 12 := .split 4 0x42b5a1b4b251b051 3 11 (-97240534856991) box19941_30_gram259 box19941_30_gram270
private theorem box19941_30_gram258_checked : box19941_30_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram258_run box19941_30_gram258_left_eq box19941_30_gram258_right_eq box19941_30_gram259_checked box19941_30_gram270_checked

private def box19941_30_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram257_right.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_30_gram271_run0 : Option (Grid 12) := box19941_30_gram271_run0Rows.map Grid.ofRows
private theorem box19941_30_gram271_run0_eq : (box19941_30_gram257_right.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_30_gram271_run0 := by decide +kernel

private theorem box19941_30_gram271_run : box19941_30_gram257_right.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_30_gram271_run0 :=
  box19941_30_gram271_run0_eq

private def box19941_30_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram271_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram271_left : Option (Grid 12) := box19941_30_gram271_leftRows.map Grid.ofRows
private theorem box19941_30_gram271_left_eq : splitChild? row19941Orientation.signs box19941_30_gram271_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram271_left := by decide +kernel

private def box19941_30_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram271_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram271_right : Option (Grid 12) := box19941_30_gram271_rightRows.map Grid.ofRows
private theorem box19941_30_gram271_right_eq : splitChild? row19941Orientation.signs box19941_30_gram271_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram271_right := by decide +kernel

private theorem box19941_30_gram272_run : box19941_30_gram271_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram271_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram271_left

private def box19941_30_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram271_left 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram272_left : Option (Grid 12) := box19941_30_gram272_leftRows.map Grid.ofRows
private theorem box19941_30_gram272_left_eq : splitChild? row19941Orientation.signs box19941_30_gram271_left 0 0 1 11 (63558453405296) false = box19941_30_gram272_left := by decide +kernel

private def box19941_30_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram271_left 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram272_right : Option (Grid 12) := box19941_30_gram272_rightRows.map Grid.ofRows
private theorem box19941_30_gram272_right_eq : splitChild? row19941Orientation.signs box19941_30_gram271_left 0 0 1 11 (63558453405296) true = box19941_30_gram272_right := by decide +kernel

private def box19941_30_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram272_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_30_gram273_run0 : Option (Grid 12) := box19941_30_gram273_run0Rows.map Grid.ofRows
private theorem box19941_30_gram273_run0_eq : (box19941_30_gram272_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram273_run0 := by decide +kernel

private theorem box19941_30_gram273_run : box19941_30_gram272_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram273_run0 :=
  box19941_30_gram273_run0_eq

private def box19941_30_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram273_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram273_left : Option (Grid 12) := box19941_30_gram273_leftRows.map Grid.ofRows
private theorem box19941_30_gram273_left_eq : splitChild? row19941Orientation.signs box19941_30_gram273_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram273_left := by decide +kernel

private def box19941_30_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram273_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram273_right : Option (Grid 12) := box19941_30_gram273_rightRows.map Grid.ofRows
private theorem box19941_30_gram273_right_eq : splitChild? row19941Orientation.signs box19941_30_gram273_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram273_right := by decide +kernel

private def box19941_30_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram273_left.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_30_gram274_run0 : Option (Grid 12) := box19941_30_gram274_run0Rows.map Grid.ofRows
private theorem box19941_30_gram274_run0_eq : (box19941_30_gram273_left.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3)) = box19941_30_gram274_run0 := by decide +kernel

private theorem box19941_30_gram274_run : box19941_30_gram273_left.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3) = box19941_30_gram274_run0 :=
  box19941_30_gram274_run0_eq

def box19941_30_gram274 : Tree 12 := .close 13 0x53623210215353b121506520531050b1b031b073708187b381b3
private theorem box19941_30_gram274_checked : box19941_30_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram273_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram274_run (by decide +kernel)

private def box19941_30_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram273_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram275_run0 : Option (Grid 12) := box19941_30_gram275_run0Rows.map Grid.ofRows
private theorem box19941_30_gram275_run0_eq : (box19941_30_gram273_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram275_run0 := by decide +kernel

private theorem box19941_30_gram275_run : box19941_30_gram273_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram275_run0 :=
  box19941_30_gram275_run0_eq

def box19941_30_gram275 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram275_checked : box19941_30_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram273_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram275_run (by decide +kernel)

def box19941_30_gram273 : Tree 12 := .split 1 0xb051 3 11 (-108467895340889) box19941_30_gram274 box19941_30_gram275
private theorem box19941_30_gram273_checked : box19941_30_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram272_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram273_run box19941_30_gram273_left_eq box19941_30_gram273_right_eq box19941_30_gram274_checked box19941_30_gram275_checked

private def box19941_30_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram272_right.bind (run row19941Orientation.signs 3 0xa1b4a5b1b051))).map Grid.toRows)
private def box19941_30_gram276_run0 : Option (Grid 12) := box19941_30_gram276_run0Rows.map Grid.ofRows
private theorem box19941_30_gram276_run0_eq : (box19941_30_gram272_right.bind (run row19941Orientation.signs 3 0xa1b4a5b1b051)) = box19941_30_gram276_run0 := by decide +kernel

private theorem box19941_30_gram276_run : box19941_30_gram272_right.bind (run row19941Orientation.signs 3 0xa1b4a5b1b051) = box19941_30_gram276_run0 :=
  box19941_30_gram276_run0_eq

private def box19941_30_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram276_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram276_left : Option (Grid 12) := box19941_30_gram276_leftRows.map Grid.ofRows
private theorem box19941_30_gram276_left_eq : splitChild? row19941Orientation.signs box19941_30_gram276_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram276_left := by decide +kernel

private def box19941_30_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram276_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram276_right : Option (Grid 12) := box19941_30_gram276_rightRows.map Grid.ofRows
private theorem box19941_30_gram276_right_eq : splitChild? row19941Orientation.signs box19941_30_gram276_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram276_right := by decide +kernel

private def box19941_30_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram276_left.bind (run row19941Orientation.signs 21 0xb7a1b741b73174ba71bab7a4b741743074ba43b143b0b73040b1b0317031b073708171ba87b381b3b731))).map Grid.toRows)
private def box19941_30_gram277_run0 : Option (Grid 12) := box19941_30_gram277_run0Rows.map Grid.ofRows
private theorem box19941_30_gram277_run0_eq : (box19941_30_gram276_left.bind (run row19941Orientation.signs 21 0xb7a1b741b73174ba71bab7a4b741743074ba43b143b0b73040b1b0317031b073708171ba87b381b3b731)) = box19941_30_gram277_run0 := by decide +kernel

private theorem box19941_30_gram277_run : box19941_30_gram276_left.bind (run row19941Orientation.signs 21 0xb7a1b741b73174ba71bab7a4b741743074ba43b143b0b73040b1b0317031b073708171ba87b381b3b731) = box19941_30_gram277_run0 :=
  box19941_30_gram277_run0_eq

def box19941_30_gram277 : Tree 12 := .close 21 0xb7a1b741b73174ba71bab7a4b741743074ba43b143b0b73040b1b0317031b073708171ba87b381b3b731
private theorem box19941_30_gram277_checked : box19941_30_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram276_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram277_run (by decide +kernel)

private def box19941_30_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram276_right.bind (run row19941Orientation.signs 6 0x31baa3b5a1b5a5b3a3b153b1))).map Grid.toRows)
private def box19941_30_gram278_run0 : Option (Grid 12) := box19941_30_gram278_run0Rows.map Grid.ofRows
private theorem box19941_30_gram278_run0_eq : (box19941_30_gram276_right.bind (run row19941Orientation.signs 6 0x31baa3b5a1b5a5b3a3b153b1)) = box19941_30_gram278_run0 := by decide +kernel

private theorem box19941_30_gram278_run : box19941_30_gram276_right.bind (run row19941Orientation.signs 6 0x31baa3b5a1b5a5b3a3b153b1) = box19941_30_gram278_run0 :=
  box19941_30_gram278_run0_eq

def box19941_30_gram278 : Tree 12 := .close 6 0x31baa3b5a1b5a5b3a3b153b1
private theorem box19941_30_gram278_checked : box19941_30_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram276_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram278_run (by decide +kernel)

def box19941_30_gram276 : Tree 12 := .split 3 0xa1b4a5b1b051 3 11 (-108467895340889) box19941_30_gram277 box19941_30_gram278
private theorem box19941_30_gram276_checked : box19941_30_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram272_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram276_run box19941_30_gram276_left_eq box19941_30_gram276_right_eq box19941_30_gram277_checked box19941_30_gram278_checked

def box19941_30_gram272 : Tree 12 := .split 0 0x0 1 11 (63558453405296) box19941_30_gram273 box19941_30_gram276
private theorem box19941_30_gram272_checked : box19941_30_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram272_run box19941_30_gram272_left_eq box19941_30_gram272_right_eq box19941_30_gram273_checked box19941_30_gram276_checked

private def box19941_30_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram271_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1))).map Grid.toRows)
private def box19941_30_gram279_run0 : Option (Grid 12) := box19941_30_gram279_run0Rows.map Grid.ofRows
private theorem box19941_30_gram279_run0_eq : (box19941_30_gram271_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1)) = box19941_30_gram279_run0 := by decide +kernel

private theorem box19941_30_gram279_run : box19941_30_gram271_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1) = box19941_30_gram279_run0 :=
  box19941_30_gram279_run0_eq

def box19941_30_gram279 : Tree 12 := .close 4 0xb43143ba43b5a3b1
private theorem box19941_30_gram279_checked : box19941_30_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram271_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram279_run (by decide +kernel)

def box19941_30_gram271 : Tree 12 := .split 2 0xa1b454b1 3 11 (-97240534856991) box19941_30_gram272 box19941_30_gram279
private theorem box19941_30_gram271_checked : box19941_30_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram257_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram271_run box19941_30_gram271_left_eq box19941_30_gram271_right_eq box19941_30_gram272_checked box19941_30_gram279_checked

def box19941_30_gram257 : Tree 12 := .split 0 0x0 1 11 (52331092921398) box19941_30_gram258 box19941_30_gram271
private theorem box19941_30_gram257_checked : box19941_30_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram256_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram257_run box19941_30_gram257_left_eq box19941_30_gram257_right_eq box19941_30_gram258_checked box19941_30_gram271_checked

private theorem box19941_30_gram280_run : box19941_30_gram256_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram256_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram256_right

private def box19941_30_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram256_right 0 0 1 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram280_left : Option (Grid 12) := box19941_30_gram280_leftRows.map Grid.ofRows
private theorem box19941_30_gram280_left_eq : splitChild? row19941Orientation.signs box19941_30_gram256_right 0 0 1 11 (52331092921398) false = box19941_30_gram280_left := by decide +kernel

private def box19941_30_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram256_right 0 0 1 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram280_right : Option (Grid 12) := box19941_30_gram280_rightRows.map Grid.ofRows
private theorem box19941_30_gram280_right_eq : splitChild? row19941Orientation.signs box19941_30_gram256_right 0 0 1 11 (52331092921398) true = box19941_30_gram280_right := by decide +kernel

private def box19941_30_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram280_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_30_gram281_run0 : Option (Grid 12) := box19941_30_gram281_run0Rows.map Grid.ofRows
private theorem box19941_30_gram281_run0_eq : (box19941_30_gram280_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_30_gram281_run0 := by decide +kernel

private theorem box19941_30_gram281_run : box19941_30_gram280_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_30_gram281_run0 :=
  box19941_30_gram281_run0_eq

private def box19941_30_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram281_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram281_left : Option (Grid 12) := box19941_30_gram281_leftRows.map Grid.ofRows
private theorem box19941_30_gram281_left_eq : splitChild? row19941Orientation.signs box19941_30_gram281_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram281_left := by decide +kernel

private def box19941_30_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram281_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram281_right : Option (Grid 12) := box19941_30_gram281_rightRows.map Grid.ofRows
private theorem box19941_30_gram281_right_eq : splitChild? row19941Orientation.signs box19941_30_gram281_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram281_right := by decide +kernel

private theorem box19941_30_gram282_run : box19941_30_gram281_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram281_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram281_left

private def box19941_30_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram281_left 0 0 4 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram282_left : Option (Grid 12) := box19941_30_gram282_leftRows.map Grid.ofRows
private theorem box19941_30_gram282_left_eq : splitChild? row19941Orientation.signs box19941_30_gram281_left 0 0 4 11 (108467895340888) false = box19941_30_gram282_left := by decide +kernel

private def box19941_30_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram281_left 0 0 4 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram282_right : Option (Grid 12) := box19941_30_gram282_rightRows.map Grid.ofRows
private theorem box19941_30_gram282_right_eq : splitChild? row19941Orientation.signs box19941_30_gram281_left 0 0 4 11 (108467895340888) true = box19941_30_gram282_right := by decide +kernel

private def box19941_30_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram282_left.bind (run row19941Orientation.signs 4 0xb05243b7b7a1a1b4))).map Grid.toRows)
private def box19941_30_gram283_run0 : Option (Grid 12) := box19941_30_gram283_run0Rows.map Grid.ofRows
private theorem box19941_30_gram283_run0_eq : (box19941_30_gram282_left.bind (run row19941Orientation.signs 4 0xb05243b7b7a1a1b4)) = box19941_30_gram283_run0 := by decide +kernel

private theorem box19941_30_gram283_run : box19941_30_gram282_left.bind (run row19941Orientation.signs 4 0xb05243b7b7a1a1b4) = box19941_30_gram283_run0 :=
  box19941_30_gram283_run0_eq

private def box19941_30_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram283_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram283_left : Option (Grid 12) := box19941_30_gram283_leftRows.map Grid.ofRows
private theorem box19941_30_gram283_left_eq : splitChild? row19941Orientation.signs box19941_30_gram283_run0 0 0 1 11 (41103732437500) false = box19941_30_gram283_left := by decide +kernel

private def box19941_30_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram283_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram283_right : Option (Grid 12) := box19941_30_gram283_rightRows.map Grid.ofRows
private theorem box19941_30_gram283_right_eq : splitChild? row19941Orientation.signs box19941_30_gram283_run0 0 0 1 11 (41103732437500) true = box19941_30_gram283_right := by decide +kernel

private def box19941_30_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram283_left.bind (run row19941Orientation.signs 12 0x657132406320612071b34253605254b143b150b140b1b031))).map Grid.toRows)
private def box19941_30_gram284_run0 : Option (Grid 12) := box19941_30_gram284_run0Rows.map Grid.ofRows
private theorem box19941_30_gram284_run0_eq : (box19941_30_gram283_left.bind (run row19941Orientation.signs 12 0x657132406320612071b34253605254b143b150b140b1b031)) = box19941_30_gram284_run0 := by decide +kernel

private theorem box19941_30_gram284_run : box19941_30_gram283_left.bind (run row19941Orientation.signs 12 0x657132406320612071b34253605254b143b150b140b1b031) = box19941_30_gram284_run0 :=
  box19941_30_gram284_run0_eq

private def box19941_30_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram284_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram284_left : Option (Grid 12) := box19941_30_gram284_leftRows.map Grid.ofRows
private theorem box19941_30_gram284_left_eq : splitChild? row19941Orientation.signs box19941_30_gram284_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram284_left := by decide +kernel

private def box19941_30_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram284_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram284_right : Option (Grid 12) := box19941_30_gram284_rightRows.map Grid.ofRows
private theorem box19941_30_gram284_right_eq : splitChild? row19941Orientation.signs box19941_30_gram284_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram284_right := by decide +kernel

private theorem box19941_30_gram285_run : box19941_30_gram284_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram284_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram284_left

private def box19941_30_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram284_left 0 0 1 11 (35490052195551) false).map Grid.toRows)
private def box19941_30_gram285_left : Option (Grid 12) := box19941_30_gram285_leftRows.map Grid.ofRows
private theorem box19941_30_gram285_left_eq : splitChild? row19941Orientation.signs box19941_30_gram284_left 0 0 1 11 (35490052195551) false = box19941_30_gram285_left := by decide +kernel

private def box19941_30_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram284_left 0 0 1 11 (35490052195551) true).map Grid.toRows)
private def box19941_30_gram285_right : Option (Grid 12) := box19941_30_gram285_rightRows.map Grid.ofRows
private theorem box19941_30_gram285_right_eq : splitChild? row19941Orientation.signs box19941_30_gram284_left 0 0 1 11 (35490052195551) true = box19941_30_gram285_right := by decide +kernel

private def box19941_30_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram285_left.bind (run row19941Orientation.signs 12 0x312032b52153536265323240b210425354b153b140b1b031))).map Grid.toRows)
private def box19941_30_gram286_run0 : Option (Grid 12) := box19941_30_gram286_run0Rows.map Grid.ofRows
private theorem box19941_30_gram286_run0_eq : (box19941_30_gram285_left.bind (run row19941Orientation.signs 12 0x312032b52153536265323240b210425354b153b140b1b031)) = box19941_30_gram286_run0 := by decide +kernel

private theorem box19941_30_gram286_run : box19941_30_gram285_left.bind (run row19941Orientation.signs 12 0x312032b52153536265323240b210425354b153b140b1b031) = box19941_30_gram286_run0 :=
  box19941_30_gram286_run0_eq

def box19941_30_gram286 : Tree 12 := .close 12 0x312032b52153536265323240b210425354b153b140b1b031
private theorem box19941_30_gram286_checked : box19941_30_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram285_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram286_run (by decide +kernel)

private def box19941_30_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram285_right.bind (run row19941Orientation.signs 11 0x10535362653250b153415041324054b143b140b1b051))).map Grid.toRows)
private def box19941_30_gram287_run0 : Option (Grid 12) := box19941_30_gram287_run0Rows.map Grid.ofRows
private theorem box19941_30_gram287_run0_eq : (box19941_30_gram285_right.bind (run row19941Orientation.signs 11 0x10535362653250b153415041324054b143b140b1b051)) = box19941_30_gram287_run0 := by decide +kernel

private theorem box19941_30_gram287_run : box19941_30_gram285_right.bind (run row19941Orientation.signs 11 0x10535362653250b153415041324054b143b140b1b051) = box19941_30_gram287_run0 :=
  box19941_30_gram287_run0_eq

def box19941_30_gram287 : Tree 12 := .close 11 0x10535362653250b153415041324054b143b140b1b051
private theorem box19941_30_gram287_checked : box19941_30_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram285_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram287_run (by decide +kernel)

def box19941_30_gram285 : Tree 12 := .split 0 0x0 1 11 (35490052195551) box19941_30_gram286 box19941_30_gram287
private theorem box19941_30_gram285_checked : box19941_30_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram285_run box19941_30_gram285_left_eq box19941_30_gram285_right_eq box19941_30_gram286_checked box19941_30_gram287_checked

private def box19941_30_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram284_right.bind (run row19941Orientation.signs 18 0x215353623251532121b0b2535362b0526532324053b4b2534253b24353b143b140b1b031))).map Grid.toRows)
private def box19941_30_gram288_run0 : Option (Grid 12) := box19941_30_gram288_run0Rows.map Grid.ofRows
private theorem box19941_30_gram288_run0_eq : (box19941_30_gram284_right.bind (run row19941Orientation.signs 18 0x215353623251532121b0b2535362b0526532324053b4b2534253b24353b143b140b1b031)) = box19941_30_gram288_run0 := by decide +kernel

private theorem box19941_30_gram288_run : box19941_30_gram284_right.bind (run row19941Orientation.signs 18 0x215353623251532121b0b2535362b0526532324053b4b2534253b24353b143b140b1b031) = box19941_30_gram288_run0 :=
  box19941_30_gram288_run0_eq

def box19941_30_gram288 : Tree 12 := .close 18 0x215353623251532121b0b2535362b0526532324053b4b2534253b24353b143b140b1b031
private theorem box19941_30_gram288_checked : box19941_30_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram288_run (by decide +kernel)

def box19941_30_gram284 : Tree 12 := .split 12 0x657132406320612071b34253605254b143b150b140b1b031 3 11 (-108467895340889) box19941_30_gram285 box19941_30_gram288
private theorem box19941_30_gram284_checked : box19941_30_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram283_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram284_run box19941_30_gram284_left_eq box19941_30_gram284_right_eq box19941_30_gram285_checked box19941_30_gram288_checked

private def box19941_30_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram283_right.bind (run row19941Orientation.signs 14 0xb4535362653253416370324042b570b354b143b170b140b1b051b031))).map Grid.toRows)
private def box19941_30_gram289_run0 : Option (Grid 12) := box19941_30_gram289_run0Rows.map Grid.ofRows
private theorem box19941_30_gram289_run0_eq : (box19941_30_gram283_right.bind (run row19941Orientation.signs 14 0xb4535362653253416370324042b570b354b143b170b140b1b051b031)) = box19941_30_gram289_run0 := by decide +kernel

private theorem box19941_30_gram289_run : box19941_30_gram283_right.bind (run row19941Orientation.signs 14 0xb4535362653253416370324042b570b354b143b170b140b1b051b031) = box19941_30_gram289_run0 :=
  box19941_30_gram289_run0_eq

def box19941_30_gram289 : Tree 12 := .close 14 0xb4535362653253416370324042b570b354b143b170b140b1b051b031
private theorem box19941_30_gram289_checked : box19941_30_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram283_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram289_run (by decide +kernel)

def box19941_30_gram283 : Tree 12 := .split 4 0xb05243b7b7a1a1b4 1 11 (41103732437500) box19941_30_gram284 box19941_30_gram289
private theorem box19941_30_gram283_checked : box19941_30_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram282_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram283_run box19941_30_gram283_left_eq box19941_30_gram283_right_eq box19941_30_gram284_checked box19941_30_gram289_checked

private def box19941_30_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram282_right.bind (run row19941Orientation.signs 16 0x63206052504140b1b07370b1b073b05270b1657143b771b3b073b7a1a1b454b1))).map Grid.toRows)
private def box19941_30_gram290_run0 : Option (Grid 12) := box19941_30_gram290_run0Rows.map Grid.ofRows
private theorem box19941_30_gram290_run0_eq : (box19941_30_gram282_right.bind (run row19941Orientation.signs 16 0x63206052504140b1b07370b1b073b05270b1657143b771b3b073b7a1a1b454b1)) = box19941_30_gram290_run0 := by decide +kernel

private theorem box19941_30_gram290_run : box19941_30_gram282_right.bind (run row19941Orientation.signs 16 0x63206052504140b1b07370b1b073b05270b1657143b771b3b073b7a1a1b454b1) = box19941_30_gram290_run0 :=
  box19941_30_gram290_run0_eq

private def box19941_30_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram290_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram290_left : Option (Grid 12) := box19941_30_gram290_leftRows.map Grid.ofRows
private theorem box19941_30_gram290_left_eq : splitChild? row19941Orientation.signs box19941_30_gram290_run0 0 0 1 11 (41103732437500) false = box19941_30_gram290_left := by decide +kernel

private def box19941_30_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram290_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram290_right : Option (Grid 12) := box19941_30_gram290_rightRows.map Grid.ofRows
private theorem box19941_30_gram290_right_eq : splitChild? row19941Orientation.signs box19941_30_gram290_run0 0 0 1 11 (41103732437500) true = box19941_30_gram290_right := by decide +kernel

private def box19941_30_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram290_left.bind (run row19941Orientation.signs 12 0x43b553623210215353626532324042b554b143b140b1b031))).map Grid.toRows)
private def box19941_30_gram291_run0 : Option (Grid 12) := box19941_30_gram291_run0Rows.map Grid.ofRows
private theorem box19941_30_gram291_run0_eq : (box19941_30_gram290_left.bind (run row19941Orientation.signs 12 0x43b553623210215353626532324042b554b143b140b1b031)) = box19941_30_gram291_run0 := by decide +kernel

private theorem box19941_30_gram291_run : box19941_30_gram290_left.bind (run row19941Orientation.signs 12 0x43b553623210215353626532324042b554b143b140b1b031) = box19941_30_gram291_run0 :=
  box19941_30_gram291_run0_eq

def box19941_30_gram291 : Tree 12 := .close 12 0x43b553623210215353626532324042b554b143b140b1b031
private theorem box19941_30_gram291_checked : box19941_30_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram290_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram291_run (by decide +kernel)

private def box19941_30_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram290_right.bind (run row19941Orientation.signs 9 0xb45353626532324042b554b143b140b1b051))).map Grid.toRows)
private def box19941_30_gram292_run0 : Option (Grid 12) := box19941_30_gram292_run0Rows.map Grid.ofRows
private theorem box19941_30_gram292_run0_eq : (box19941_30_gram290_right.bind (run row19941Orientation.signs 9 0xb45353626532324042b554b143b140b1b051)) = box19941_30_gram292_run0 := by decide +kernel

private theorem box19941_30_gram292_run : box19941_30_gram290_right.bind (run row19941Orientation.signs 9 0xb45353626532324042b554b143b140b1b051) = box19941_30_gram292_run0 :=
  box19941_30_gram292_run0_eq

def box19941_30_gram292 : Tree 12 := .close 9 0xb45353626532324042b554b143b140b1b051
private theorem box19941_30_gram292_checked : box19941_30_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram290_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram292_run (by decide +kernel)

def box19941_30_gram290 : Tree 12 := .split 16 0x63206052504140b1b07370b1b073b05270b1657143b771b3b073b7a1a1b454b1 1 11 (41103732437500) box19941_30_gram291 box19941_30_gram292
private theorem box19941_30_gram290_checked : box19941_30_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram282_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram290_run box19941_30_gram290_left_eq box19941_30_gram290_right_eq box19941_30_gram291_checked box19941_30_gram292_checked

def box19941_30_gram282 : Tree 12 := .split 0 0x0 4 11 (108467895340888) box19941_30_gram283 box19941_30_gram290
private theorem box19941_30_gram282_checked : box19941_30_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram281_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram282_run box19941_30_gram282_left_eq box19941_30_gram282_right_eq box19941_30_gram283_checked box19941_30_gram290_checked

private def box19941_30_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram281_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231))).map Grid.toRows)
private def box19941_30_gram293_run0 : Option (Grid 12) := box19941_30_gram293_run0Rows.map Grid.ofRows
private theorem box19941_30_gram293_run0_eq : (box19941_30_gram281_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231)) = box19941_30_gram293_run0 := by decide +kernel

private theorem box19941_30_gram293_run : box19941_30_gram281_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231) = box19941_30_gram293_run0 :=
  box19941_30_gram293_run0_eq

def box19941_30_gram293 : Tree 12 := .close 5 0x52315321213032b5b231
private theorem box19941_30_gram293_checked : box19941_30_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram293_run (by decide +kernel)

def box19941_30_gram281 : Tree 12 := .split 1 0xb251 3 11 (-97240534856991) box19941_30_gram282 box19941_30_gram293
private theorem box19941_30_gram281_checked : box19941_30_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram280_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram281_run box19941_30_gram281_left_eq box19941_30_gram281_right_eq box19941_30_gram282_checked box19941_30_gram293_checked

private def box19941_30_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram280_right.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_30_gram294_run0 : Option (Grid 12) := box19941_30_gram294_run0Rows.map Grid.ofRows
private theorem box19941_30_gram294_run0_eq : (box19941_30_gram280_right.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_30_gram294_run0 := by decide +kernel

private theorem box19941_30_gram294_run : box19941_30_gram280_right.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_30_gram294_run0 :=
  box19941_30_gram294_run0_eq

private def box19941_30_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram294_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram294_left : Option (Grid 12) := box19941_30_gram294_leftRows.map Grid.ofRows
private theorem box19941_30_gram294_left_eq : splitChild? row19941Orientation.signs box19941_30_gram294_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram294_left := by decide +kernel

private def box19941_30_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram294_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram294_right : Option (Grid 12) := box19941_30_gram294_rightRows.map Grid.ofRows
private theorem box19941_30_gram294_right_eq : splitChild? row19941Orientation.signs box19941_30_gram294_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram294_right := by decide +kernel

private def box19941_30_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram294_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_30_gram295_run0 : Option (Grid 12) := box19941_30_gram295_run0Rows.map Grid.ofRows
private theorem box19941_30_gram295_run0_eq : (box19941_30_gram294_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_30_gram295_run0 := by decide +kernel

private theorem box19941_30_gram295_run : box19941_30_gram294_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_30_gram295_run0 :=
  box19941_30_gram295_run0_eq

private def box19941_30_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram295_run0 0 0 4 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram295_left : Option (Grid 12) := box19941_30_gram295_leftRows.map Grid.ofRows
private theorem box19941_30_gram295_left_eq : splitChild? row19941Orientation.signs box19941_30_gram295_run0 0 0 4 11 (108467895340888) false = box19941_30_gram295_left := by decide +kernel

private def box19941_30_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram295_run0 0 0 4 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram295_right : Option (Grid 12) := box19941_30_gram295_rightRows.map Grid.ofRows
private theorem box19941_30_gram295_right_eq : splitChild? row19941Orientation.signs box19941_30_gram295_run0 0 0 4 11 (108467895340888) true = box19941_30_gram295_right := by decide +kernel

private theorem box19941_30_gram296_run : box19941_30_gram295_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram295_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram295_left

private def box19941_30_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram295_left 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram296_left : Option (Grid 12) := box19941_30_gram296_leftRows.map Grid.ofRows
private theorem box19941_30_gram296_left_eq : splitChild? row19941Orientation.signs box19941_30_gram295_left 0 0 1 11 (63558453405296) false = box19941_30_gram296_left := by decide +kernel

private def box19941_30_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram295_left 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram296_right : Option (Grid 12) := box19941_30_gram296_rightRows.map Grid.ofRows
private theorem box19941_30_gram296_right_eq : splitChild? row19941Orientation.signs box19941_30_gram295_left 0 0 1 11 (63558453405296) true = box19941_30_gram296_right := by decide +kernel

private def box19941_30_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram296_left.bind (run row19941Orientation.signs 7 0x10b550b4b07370b1b7a1a1b4b051))).map Grid.toRows)
private def box19941_30_gram297_run0 : Option (Grid 12) := box19941_30_gram297_run0Rows.map Grid.ofRows
private theorem box19941_30_gram297_run0_eq : (box19941_30_gram296_left.bind (run row19941Orientation.signs 7 0x10b550b4b07370b1b7a1a1b4b051)) = box19941_30_gram297_run0 := by decide +kernel

private theorem box19941_30_gram297_run : box19941_30_gram296_left.bind (run row19941Orientation.signs 7 0x10b550b4b07370b1b7a1a1b4b051) = box19941_30_gram297_run0 :=
  box19941_30_gram297_run0_eq

def box19941_30_gram297 : Tree 12 := .close 7 0x10b550b4b07370b1b7a1a1b4b051
private theorem box19941_30_gram297_checked : box19941_30_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram296_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram297_run (by decide +kernel)

private def box19941_30_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram296_right.bind (run row19941Orientation.signs 12 0xa7b1b7a1b74174ba71bab75475ba74baa5b4a1b454b1b731))).map Grid.toRows)
private def box19941_30_gram298_run0 : Option (Grid 12) := box19941_30_gram298_run0Rows.map Grid.ofRows
private theorem box19941_30_gram298_run0_eq : (box19941_30_gram296_right.bind (run row19941Orientation.signs 12 0xa7b1b7a1b74174ba71bab75475ba74baa5b4a1b454b1b731)) = box19941_30_gram298_run0 := by decide +kernel

private theorem box19941_30_gram298_run : box19941_30_gram296_right.bind (run row19941Orientation.signs 12 0xa7b1b7a1b74174ba71bab75475ba74baa5b4a1b454b1b731) = box19941_30_gram298_run0 :=
  box19941_30_gram298_run0_eq

def box19941_30_gram298 : Tree 12 := .close 12 0xa7b1b7a1b74174ba71bab75475ba74baa5b4a1b454b1b731
private theorem box19941_30_gram298_checked : box19941_30_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram296_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram298_run (by decide +kernel)

def box19941_30_gram296 : Tree 12 := .split 0 0x0 1 11 (63558453405296) box19941_30_gram297 box19941_30_gram298
private theorem box19941_30_gram296_checked : box19941_30_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram295_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram296_run box19941_30_gram296_left_eq box19941_30_gram296_right_eq box19941_30_gram297_checked box19941_30_gram298_checked

private def box19941_30_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram295_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_30_gram299_run0 : Option (Grid 12) := box19941_30_gram299_run0Rows.map Grid.ofRows
private theorem box19941_30_gram299_run0_eq : (box19941_30_gram295_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_30_gram299_run0 := by decide +kernel

private theorem box19941_30_gram299_run : box19941_30_gram295_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_30_gram299_run0 :=
  box19941_30_gram299_run0_eq

private def box19941_30_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram299_run0 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram299_left : Option (Grid 12) := box19941_30_gram299_leftRows.map Grid.ofRows
private theorem box19941_30_gram299_left_eq : splitChild? row19941Orientation.signs box19941_30_gram299_run0 0 0 1 11 (63558453405296) false = box19941_30_gram299_left := by decide +kernel

private def box19941_30_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram299_run0 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram299_right : Option (Grid 12) := box19941_30_gram299_rightRows.map Grid.ofRows
private theorem box19941_30_gram299_right_eq : splitChild? row19941Orientation.signs box19941_30_gram299_run0 0 0 1 11 (63558453405296) true = box19941_30_gram299_right := by decide +kernel

private def box19941_30_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram299_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1))).map Grid.toRows)
private def box19941_30_gram300_run0 : Option (Grid 12) := box19941_30_gram300_run0Rows.map Grid.ofRows
private theorem box19941_30_gram300_run0_eq : (box19941_30_gram299_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1)) = box19941_30_gram300_run0 := by decide +kernel

private theorem box19941_30_gram300_run : box19941_30_gram299_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1) = box19941_30_gram300_run0 :=
  box19941_30_gram300_run0_eq

def box19941_30_gram300 : Tree 12 := .close 6 0xb47575b475a474b154b1b7a1
private theorem box19941_30_gram300_checked : box19941_30_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram299_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram300_run (by decide +kernel)

private def box19941_30_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram299_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_30_gram301_run0 : Option (Grid 12) := box19941_30_gram301_run0Rows.map Grid.ofRows
private theorem box19941_30_gram301_run0_eq : (box19941_30_gram299_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731)) = box19941_30_gram301_run0 := by decide +kernel

private theorem box19941_30_gram301_run : box19941_30_gram299_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731) = box19941_30_gram301_run0 :=
  box19941_30_gram301_run0_eq

def box19941_30_gram301 : Tree 12 := .close 6 0xb7a1b74174ba71baa1b4b731
private theorem box19941_30_gram301_checked : box19941_30_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram299_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram301_run (by decide +kernel)

def box19941_30_gram299 : Tree 12 := .split 2 0x74baa1b4 1 11 (63558453405296) box19941_30_gram300 box19941_30_gram301
private theorem box19941_30_gram299_checked : box19941_30_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram295_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram299_run box19941_30_gram299_left_eq box19941_30_gram299_right_eq box19941_30_gram300_checked box19941_30_gram301_checked

def box19941_30_gram295 : Tree 12 := .split 1 0xb731 4 11 (108467895340888) box19941_30_gram296 box19941_30_gram299
private theorem box19941_30_gram295_checked : box19941_30_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram294_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram295_run box19941_30_gram295_left_eq box19941_30_gram295_right_eq box19941_30_gram296_checked box19941_30_gram299_checked

private def box19941_30_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram294_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1))).map Grid.toRows)
private def box19941_30_gram302_run0 : Option (Grid 12) := box19941_30_gram302_run0Rows.map Grid.ofRows
private theorem box19941_30_gram302_run0_eq : (box19941_30_gram294_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1)) = box19941_30_gram302_run0 := by decide +kernel

private theorem box19941_30_gram302_run : box19941_30_gram294_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1) = box19941_30_gram302_run0 :=
  box19941_30_gram302_run0_eq

def box19941_30_gram302 : Tree 12 := .close 4 0xb43143ba43b5a3b1
private theorem box19941_30_gram302_checked : box19941_30_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram294_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram302_run (by decide +kernel)

def box19941_30_gram294 : Tree 12 := .split 2 0xa1b454b1 3 11 (-97240534856991) box19941_30_gram295 box19941_30_gram302
private theorem box19941_30_gram294_checked : box19941_30_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram280_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram294_run box19941_30_gram294_left_eq box19941_30_gram294_right_eq box19941_30_gram295_checked box19941_30_gram302_checked

def box19941_30_gram280 : Tree 12 := .split 0 0x0 1 11 (52331092921398) box19941_30_gram281 box19941_30_gram294
private theorem box19941_30_gram280_checked : box19941_30_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram256_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram280_run box19941_30_gram280_left_eq box19941_30_gram280_right_eq box19941_30_gram281_checked box19941_30_gram294_checked

def box19941_30_gram256 : Tree 12 := .split 0 0x0 4 11 (97240534856990) box19941_30_gram257 box19941_30_gram280
theorem box19941_30_gram256_checked : box19941_30_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram218_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram256_run box19941_30_gram256_left_eq box19941_30_gram256_right_eq box19941_30_gram257_checked box19941_30_gram280_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
