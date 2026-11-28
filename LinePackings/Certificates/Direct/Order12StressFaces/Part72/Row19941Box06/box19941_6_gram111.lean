module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_6_gram111_run : box19941_6_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram1_right

private def box19941_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram1_right 0 0 4 11 (110954586984710) false).map Grid.toRows)
private def box19941_6_gram111_left : Option (Grid 12) := box19941_6_gram111_leftRows.map Grid.ofRows
private theorem box19941_6_gram111_left_eq : splitChild? row19941Orientation.signs box19941_6_gram1_right 0 0 4 11 (110954586984710) false = box19941_6_gram111_left := by decide +kernel

private def box19941_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram1_right 0 0 4 11 (110954586984710) true).map Grid.toRows)
private def box19941_6_gram111_right : Option (Grid 12) := box19941_6_gram111_rightRows.map Grid.ofRows
private theorem box19941_6_gram111_right_eq : splitChild? row19941Orientation.signs box19941_6_gram1_right 0 0 4 11 (110954586984710) true = box19941_6_gram111_right := by decide +kernel

private theorem box19941_6_gram112_run : box19941_6_gram111_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram111_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram111_left

private def box19941_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram111_left 0 0 1 11 (63891426070676) false).map Grid.toRows)
private def box19941_6_gram112_left : Option (Grid 12) := box19941_6_gram112_leftRows.map Grid.ofRows
private theorem box19941_6_gram112_left_eq : splitChild? row19941Orientation.signs box19941_6_gram111_left 0 0 1 11 (63891426070676) false = box19941_6_gram112_left := by decide +kernel

private def box19941_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram111_left 0 0 1 11 (63891426070676) true).map Grid.toRows)
private def box19941_6_gram112_right : Option (Grid 12) := box19941_6_gram112_rightRows.map Grid.ofRows
private theorem box19941_6_gram112_right_eq : splitChild? row19941Orientation.signs box19941_6_gram111_left 0 0 1 11 (63891426070676) true = box19941_6_gram112_right := by decide +kernel

private theorem box19941_6_gram113_run : box19941_6_gram112_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram112_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram112_left

private def box19941_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram112_left 0 0 4 11 (63891426070676) false).map Grid.toRows)
private def box19941_6_gram113_left : Option (Grid 12) := box19941_6_gram113_leftRows.map Grid.ofRows
private theorem box19941_6_gram113_left_eq : splitChild? row19941Orientation.signs box19941_6_gram112_left 0 0 4 11 (63891426070676) false = box19941_6_gram113_left := by decide +kernel

private def box19941_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram112_left 0 0 4 11 (63891426070676) true).map Grid.toRows)
private def box19941_6_gram113_right : Option (Grid 12) := box19941_6_gram113_rightRows.map Grid.ofRows
private theorem box19941_6_gram113_right_eq : splitChild? row19941Orientation.signs box19941_6_gram112_left 0 0 4 11 (63891426070676) true = box19941_6_gram113_right := by decide +kernel

private theorem box19941_6_gram114_run : box19941_6_gram113_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram113_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram113_left

private def box19941_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram113_left 0 0 1 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram114_left : Option (Grid 12) := box19941_6_gram114_leftRows.map Grid.ofRows
private theorem box19941_6_gram114_left_eq : splitChild? row19941Orientation.signs box19941_6_gram113_left 0 0 1 11 (40359845613659) false = box19941_6_gram114_left := by decide +kernel

private def box19941_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram113_left 0 0 1 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram114_right : Option (Grid 12) := box19941_6_gram114_rightRows.map Grid.ofRows
private theorem box19941_6_gram114_right_eq : splitChild? row19941Orientation.signs box19941_6_gram113_left 0 0 1 11 (40359845613659) true = box19941_6_gram114_right := by decide +kernel

private def box19941_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram114_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_6_gram115_run0 : Option (Grid 12) := box19941_6_gram115_run0Rows.map Grid.ofRows
private theorem box19941_6_gram115_run0_eq : (box19941_6_gram114_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_6_gram115_run0 := by decide +kernel

private theorem box19941_6_gram115_run : box19941_6_gram114_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_6_gram115_run0 :=
  box19941_6_gram115_run0_eq

def box19941_6_gram115 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_6_gram115_checked : box19941_6_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram114_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram115_run (by decide +kernel)

private def box19941_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram114_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231))).map Grid.toRows)
private def box19941_6_gram116_run0 : Option (Grid 12) := box19941_6_gram116_run0Rows.map Grid.ofRows
private theorem box19941_6_gram116_run0_eq : (box19941_6_gram114_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231)) = box19941_6_gram116_run0 := by decide +kernel

private theorem box19941_6_gram116_run : box19941_6_gram114_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231) = box19941_6_gram116_run0 :=
  box19941_6_gram116_run0_eq

def box19941_6_gram116 : Tree 12 := .close 5 0x20b1b031b352b051b231
private theorem box19941_6_gram116_checked : box19941_6_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram116_run (by decide +kernel)

def box19941_6_gram114 : Tree 12 := .split 0 0x0 1 11 (40359845613659) box19941_6_gram115 box19941_6_gram116
private theorem box19941_6_gram114_checked : box19941_6_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram114_run box19941_6_gram114_left_eq box19941_6_gram114_right_eq box19941_6_gram115_checked box19941_6_gram116_checked

private theorem box19941_6_gram117_run : box19941_6_gram113_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram113_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram113_right

private def box19941_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram113_right 0 0 1 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram117_left : Option (Grid 12) := box19941_6_gram117_leftRows.map Grid.ofRows
private theorem box19941_6_gram117_left_eq : splitChild? row19941Orientation.signs box19941_6_gram113_right 0 0 1 11 (40359845613659) false = box19941_6_gram117_left := by decide +kernel

private def box19941_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram113_right 0 0 1 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram117_right : Option (Grid 12) := box19941_6_gram117_rightRows.map Grid.ofRows
private theorem box19941_6_gram117_right_eq : splitChild? row19941Orientation.signs box19941_6_gram113_right 0 0 1 11 (40359845613659) true = box19941_6_gram117_right := by decide +kernel

private def box19941_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram117_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_6_gram118_run0 : Option (Grid 12) := box19941_6_gram118_run0Rows.map Grid.ofRows
private theorem box19941_6_gram118_run0_eq : (box19941_6_gram117_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_6_gram118_run0 := by decide +kernel

private theorem box19941_6_gram118_run : box19941_6_gram117_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_6_gram118_run0 :=
  box19941_6_gram118_run0_eq

def box19941_6_gram118 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_6_gram118_checked : box19941_6_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram118_run (by decide +kernel)

private def box19941_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram117_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231))).map Grid.toRows)
private def box19941_6_gram119_run0 : Option (Grid 12) := box19941_6_gram119_run0Rows.map Grid.ofRows
private theorem box19941_6_gram119_run0_eq : (box19941_6_gram117_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231)) = box19941_6_gram119_run0 := by decide +kernel

private theorem box19941_6_gram119_run : box19941_6_gram117_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231) = box19941_6_gram119_run0 :=
  box19941_6_gram119_run0_eq

def box19941_6_gram119 : Tree 12 := .close 5 0x20b1b031b352b051b231
private theorem box19941_6_gram119_checked : box19941_6_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram119_run (by decide +kernel)

def box19941_6_gram117 : Tree 12 := .split 0 0x0 1 11 (40359845613659) box19941_6_gram118 box19941_6_gram119
private theorem box19941_6_gram117_checked : box19941_6_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram117_run box19941_6_gram117_left_eq box19941_6_gram117_right_eq box19941_6_gram118_checked box19941_6_gram119_checked

def box19941_6_gram113 : Tree 12 := .split 0 0x0 4 11 (63891426070676) box19941_6_gram114 box19941_6_gram117
private theorem box19941_6_gram113_checked : box19941_6_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram112_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram113_run box19941_6_gram113_left_eq box19941_6_gram113_right_eq box19941_6_gram114_checked box19941_6_gram117_checked

private theorem box19941_6_gram120_run : box19941_6_gram112_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram112_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram112_right

private def box19941_6_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram112_right 0 0 3 11 (-63891426070676) false).map Grid.toRows)
private def box19941_6_gram120_left : Option (Grid 12) := box19941_6_gram120_leftRows.map Grid.ofRows
private theorem box19941_6_gram120_left_eq : splitChild? row19941Orientation.signs box19941_6_gram112_right 0 0 3 11 (-63891426070676) false = box19941_6_gram120_left := by decide +kernel

private def box19941_6_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram112_right 0 0 3 11 (-63891426070676) true).map Grid.toRows)
private def box19941_6_gram120_right : Option (Grid 12) := box19941_6_gram120_rightRows.map Grid.ofRows
private theorem box19941_6_gram120_right_eq : splitChild? row19941Orientation.signs box19941_6_gram112_right 0 0 3 11 (-63891426070676) true = box19941_6_gram120_right := by decide +kernel

private theorem box19941_6_gram121_run : box19941_6_gram120_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram120_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram120_left

private def box19941_6_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram120_left 0 0 4 11 (63891426070676) false).map Grid.toRows)
private def box19941_6_gram121_left : Option (Grid 12) := box19941_6_gram121_leftRows.map Grid.ofRows
private theorem box19941_6_gram121_left_eq : splitChild? row19941Orientation.signs box19941_6_gram120_left 0 0 4 11 (63891426070676) false = box19941_6_gram121_left := by decide +kernel

private def box19941_6_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram120_left 0 0 4 11 (63891426070676) true).map Grid.toRows)
private def box19941_6_gram121_right : Option (Grid 12) := box19941_6_gram121_rightRows.map Grid.ofRows
private theorem box19941_6_gram121_right_eq : splitChild? row19941Orientation.signs box19941_6_gram120_left 0 0 4 11 (63891426070676) true = box19941_6_gram121_right := by decide +kernel

private theorem box19941_6_gram122_run : box19941_6_gram121_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram121_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram121_left

private def box19941_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram121_left 0 0 1 11 (87423006527693) false).map Grid.toRows)
private def box19941_6_gram122_left : Option (Grid 12) := box19941_6_gram122_leftRows.map Grid.ofRows
private theorem box19941_6_gram122_left_eq : splitChild? row19941Orientation.signs box19941_6_gram121_left 0 0 1 11 (87423006527693) false = box19941_6_gram122_left := by decide +kernel

private def box19941_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram121_left 0 0 1 11 (87423006527693) true).map Grid.toRows)
private def box19941_6_gram122_right : Option (Grid 12) := box19941_6_gram122_rightRows.map Grid.ofRows
private theorem box19941_6_gram122_right_eq : splitChild? row19941Orientation.signs box19941_6_gram121_left 0 0 1 11 (87423006527693) true = box19941_6_gram122_right := by decide +kernel

private def box19941_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram122_left.bind (run row19941Orientation.signs 12 0xb2312130321021b3b2535362b2512130321021b5b253b251))).map Grid.toRows)
private def box19941_6_gram123_run0 : Option (Grid 12) := box19941_6_gram123_run0Rows.map Grid.ofRows
private theorem box19941_6_gram123_run0_eq : (box19941_6_gram122_left.bind (run row19941Orientation.signs 12 0xb2312130321021b3b2535362b2512130321021b5b253b251)) = box19941_6_gram123_run0 := by decide +kernel

private theorem box19941_6_gram123_run : box19941_6_gram122_left.bind (run row19941Orientation.signs 12 0xb2312130321021b3b2535362b2512130321021b5b253b251) = box19941_6_gram123_run0 :=
  box19941_6_gram123_run0_eq

def box19941_6_gram123 : Tree 12 := .close 12 0xb2312130321021b3b2535362b2512130321021b5b253b251
private theorem box19941_6_gram123_checked : box19941_6_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram122_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram123_run (by decide +kernel)

private def box19941_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram122_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_6_gram124_run0 : Option (Grid 12) := box19941_6_gram124_run0Rows.map Grid.ofRows
private theorem box19941_6_gram124_run0_eq : (box19941_6_gram122_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_6_gram124_run0 := by decide +kernel

private theorem box19941_6_gram124_run : box19941_6_gram122_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_6_gram124_run0 :=
  box19941_6_gram124_run0_eq

private def box19941_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram124_run0 0 0 3 11 (-87423006527693) false).map Grid.toRows)
private def box19941_6_gram124_left : Option (Grid 12) := box19941_6_gram124_leftRows.map Grid.ofRows
private theorem box19941_6_gram124_left_eq : splitChild? row19941Orientation.signs box19941_6_gram124_run0 0 0 3 11 (-87423006527693) false = box19941_6_gram124_left := by decide +kernel

private def box19941_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram124_run0 0 0 3 11 (-87423006527693) true).map Grid.toRows)
private def box19941_6_gram124_right : Option (Grid 12) := box19941_6_gram124_rightRows.map Grid.ofRows
private theorem box19941_6_gram124_right_eq : splitChild? row19941Orientation.signs box19941_6_gram124_run0 0 0 3 11 (-87423006527693) true = box19941_6_gram124_right := by decide +kernel

private def box19941_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram124_left.bind (run row19941Orientation.signs 3 0xa2b372b3b731))).map Grid.toRows)
private def box19941_6_gram125_run0 : Option (Grid 12) := box19941_6_gram125_run0Rows.map Grid.ofRows
private theorem box19941_6_gram125_run0_eq : (box19941_6_gram124_left.bind (run row19941Orientation.signs 3 0xa2b372b3b731)) = box19941_6_gram125_run0 := by decide +kernel

private theorem box19941_6_gram125_run : box19941_6_gram124_left.bind (run row19941Orientation.signs 3 0xa2b372b3b731) = box19941_6_gram125_run0 :=
  box19941_6_gram125_run0_eq

private def box19941_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram125_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram125_left : Option (Grid 12) := box19941_6_gram125_leftRows.map Grid.ofRows
private theorem box19941_6_gram125_left_eq : splitChild? row19941Orientation.signs box19941_6_gram125_run0 0 0 4 11 (40359845613659) false = box19941_6_gram125_left := by decide +kernel

private def box19941_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram125_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram125_right : Option (Grid 12) := box19941_6_gram125_rightRows.map Grid.ofRows
private theorem box19941_6_gram125_right_eq : splitChild? row19941Orientation.signs box19941_6_gram125_run0 0 0 4 11 (40359845613659) true = box19941_6_gram125_right := by decide +kernel

private def box19941_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram125_left.bind (run row19941Orientation.signs 19 0x5362635265a7a6536532632075bab754a5b374536052a5325041403175ba43baa5b4a3b454b1))).map Grid.toRows)
private def box19941_6_gram126_run0 : Option (Grid 12) := box19941_6_gram126_run0Rows.map Grid.ofRows
private theorem box19941_6_gram126_run0_eq : (box19941_6_gram125_left.bind (run row19941Orientation.signs 19 0x5362635265a7a6536532632075bab754a5b374536052a5325041403175ba43baa5b4a3b454b1)) = box19941_6_gram126_run0 := by decide +kernel

private theorem box19941_6_gram126_run : box19941_6_gram125_left.bind (run row19941Orientation.signs 19 0x5362635265a7a6536532632075bab754a5b374536052a5325041403175ba43baa5b4a3b454b1) = box19941_6_gram126_run0 :=
  box19941_6_gram126_run0_eq

def box19941_6_gram126 : Tree 12 := .close 19 0x5362635265a7a6536532632075bab754a5b374536052a5325041403175ba43baa5b4a3b454b1
private theorem box19941_6_gram126_checked : box19941_6_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram126_run (by decide +kernel)

private def box19941_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram125_right.bind (run row19941Orientation.signs 32 0xb6a3b653a362653263b0b632b620637560b4b62060b46532b680b6a7637575b48694a632653264b0b730632074bab6a7a276b073a6536052653250b184b0b730632070b3b073605250b170b4b754b0737051a34175ba74a5b754a5b3435175ba74baa5b4a1b454b1))).map Grid.toRows)
private def box19941_6_gram127_run0 : Option (Grid 12) := box19941_6_gram127_run0Rows.map Grid.ofRows
private theorem box19941_6_gram127_run0_eq : (box19941_6_gram125_right.bind (run row19941Orientation.signs 32 0xb6a3b653a362653263b0b632b620637560b4b62060b46532b680b6a7637575b48694a632653264b0b730632074bab6a7a276b073a6536052653250b184b0b730632070b3b073605250b170b4b754b0737051a34175ba74a5b754a5b3435175ba74baa5b4a1b454b1)) = box19941_6_gram127_run0 := by decide +kernel

private def box19941_6_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram127_run0.bind (run row19941Orientation.signs 20 0xb6a3b653a362653263b0b632b620637560b4b62060b46532b680b6a7637575b48694a632653264b0))).map Grid.toRows)
private def box19941_6_gram127_run32 : Option (Grid 12) := box19941_6_gram127_run32Rows.map Grid.ofRows
private theorem box19941_6_gram127_run32_eq : (box19941_6_gram127_run0.bind (run row19941Orientation.signs 20 0xb6a3b653a362653263b0b632b620637560b4b62060b46532b680b6a7637575b48694a632653264b0)) = box19941_6_gram127_run32 := by decide +kernel

private theorem box19941_6_gram127_run : box19941_6_gram125_right.bind (run row19941Orientation.signs 52 0xb6a3b653a362653263b0b632b620637560b4b62060b46532b680b6a7637575b48694a632653264b0b730632074bab6a7a276b073a6536052653250b184b0b730632070b3b073605250b170b4b754b0737051a34175ba74a5b754a5b3435175ba74baa5b4a1b454b1) = box19941_6_gram127_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb6a3b653a362653263b0b632b620637560b4b62060b46532b680b6a7637575b48694a632653264b0b730632074bab6a7a276b073a6536052653250b184b0b730632070b3b073605250b170b4b754b0737051a34175ba74a5b754a5b3435175ba74baa5b4a1b454b1 box19941_6_gram127_run0_eq (box19941_6_gram127_run32_eq)

def box19941_6_gram127 : Tree 12 := .close 52 0xb6a3b653a362653263b0b632b620637560b4b62060b46532b680b6a7637575b48694a632653264b0b730632074bab6a7a276b073a6536052653250b184b0b730632070b3b073605250b170b4b754b0737051a34175ba74a5b754a5b3435175ba74baa5b4a1b454b1
private theorem box19941_6_gram127_checked : box19941_6_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram125_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram127_run (by decide +kernel)

def box19941_6_gram125 : Tree 12 := .split 3 0xa2b372b3b731 4 11 (40359845613659) box19941_6_gram126 box19941_6_gram127
private theorem box19941_6_gram125_checked : box19941_6_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram124_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram125_run box19941_6_gram125_left_eq box19941_6_gram125_right_eq box19941_6_gram126_checked box19941_6_gram127_checked

private def box19941_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram124_right.bind (run row19941Orientation.signs 6 0x704343b143b0b08340b1b031))).map Grid.toRows)
private def box19941_6_gram128_run0 : Option (Grid 12) := box19941_6_gram128_run0Rows.map Grid.ofRows
private theorem box19941_6_gram128_run0_eq : (box19941_6_gram124_right.bind (run row19941Orientation.signs 6 0x704343b143b0b08340b1b031)) = box19941_6_gram128_run0 := by decide +kernel

private theorem box19941_6_gram128_run : box19941_6_gram124_right.bind (run row19941Orientation.signs 6 0x704343b143b0b08340b1b031) = box19941_6_gram128_run0 :=
  box19941_6_gram128_run0_eq

def box19941_6_gram128 : Tree 12 := .close 6 0x704343b143b0b08340b1b031
private theorem box19941_6_gram128_checked : box19941_6_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram124_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram128_run (by decide +kernel)

def box19941_6_gram124 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-87423006527693) box19941_6_gram125 box19941_6_gram128
private theorem box19941_6_gram124_checked : box19941_6_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram122_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram124_run box19941_6_gram124_left_eq box19941_6_gram124_right_eq box19941_6_gram125_checked box19941_6_gram128_checked

def box19941_6_gram122 : Tree 12 := .split 0 0x0 1 11 (87423006527693) box19941_6_gram123 box19941_6_gram124
private theorem box19941_6_gram122_checked : box19941_6_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram121_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram122_run box19941_6_gram122_left_eq box19941_6_gram122_right_eq box19941_6_gram123_checked box19941_6_gram124_checked

private theorem box19941_6_gram129_run : box19941_6_gram121_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram121_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram121_right

private def box19941_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram121_right 0 0 1 11 (87423006527693) false).map Grid.toRows)
private def box19941_6_gram129_left : Option (Grid 12) := box19941_6_gram129_leftRows.map Grid.ofRows
private theorem box19941_6_gram129_left_eq : splitChild? row19941Orientation.signs box19941_6_gram121_right 0 0 1 11 (87423006527693) false = box19941_6_gram129_left := by decide +kernel

private def box19941_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram121_right 0 0 1 11 (87423006527693) true).map Grid.toRows)
private def box19941_6_gram129_right : Option (Grid 12) := box19941_6_gram129_rightRows.map Grid.ofRows
private theorem box19941_6_gram129_right_eq : splitChild? row19941Orientation.signs box19941_6_gram121_right 0 0 1 11 (87423006527693) true = box19941_6_gram129_right := by decide +kernel

private def box19941_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram129_left.bind (run row19941Orientation.signs 12 0xb2312130321021b3b2535362b2512130321021b5b253b251))).map Grid.toRows)
private def box19941_6_gram130_run0 : Option (Grid 12) := box19941_6_gram130_run0Rows.map Grid.ofRows
private theorem box19941_6_gram130_run0_eq : (box19941_6_gram129_left.bind (run row19941Orientation.signs 12 0xb2312130321021b3b2535362b2512130321021b5b253b251)) = box19941_6_gram130_run0 := by decide +kernel

private theorem box19941_6_gram130_run : box19941_6_gram129_left.bind (run row19941Orientation.signs 12 0xb2312130321021b3b2535362b2512130321021b5b253b251) = box19941_6_gram130_run0 :=
  box19941_6_gram130_run0_eq

def box19941_6_gram130 : Tree 12 := .close 12 0xb2312130321021b3b2535362b2512130321021b5b253b251
private theorem box19941_6_gram130_checked : box19941_6_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram129_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram130_run (by decide +kernel)

private def box19941_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram129_right.bind (run row19941Orientation.signs 9 0x74baa5b1b721a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_6_gram131_run0 : Option (Grid 12) := box19941_6_gram131_run0Rows.map Grid.ofRows
private theorem box19941_6_gram131_run0_eq : (box19941_6_gram129_right.bind (run row19941Orientation.signs 9 0x74baa5b1b721a2b5a1b4b25354b1b251b051)) = box19941_6_gram131_run0 := by decide +kernel

private theorem box19941_6_gram131_run : box19941_6_gram129_right.bind (run row19941Orientation.signs 9 0x74baa5b1b721a2b5a1b4b25354b1b251b051) = box19941_6_gram131_run0 :=
  box19941_6_gram131_run0_eq

private def box19941_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram131_run0 0 0 3 11 (-87423006527693) false).map Grid.toRows)
private def box19941_6_gram131_left : Option (Grid 12) := box19941_6_gram131_leftRows.map Grid.ofRows
private theorem box19941_6_gram131_left_eq : splitChild? row19941Orientation.signs box19941_6_gram131_run0 0 0 3 11 (-87423006527693) false = box19941_6_gram131_left := by decide +kernel

private def box19941_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram131_run0 0 0 3 11 (-87423006527693) true).map Grid.toRows)
private def box19941_6_gram131_right : Option (Grid 12) := box19941_6_gram131_rightRows.map Grid.ofRows
private theorem box19941_6_gram131_right_eq : splitChild? row19941Orientation.signs box19941_6_gram131_run0 0 0 3 11 (-87423006527693) true = box19941_6_gram131_right := by decide +kernel

private def box19941_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram131_left.bind (run row19941Orientation.signs 32 0xba63b653a65363b2a362a632653263b0a3b7b6a7637575b460b3b632b671b471b74174ba61b261526532b671b741632074bab6a7a2b3a653b2536052653250b1b741632074baa3b7a5b3b073605250b1b74174baa3b770b4b73070b4b07374ba70b4b073b74174ba70b4b731))).map Grid.toRows)
private def box19941_6_gram132_run0 : Option (Grid 12) := box19941_6_gram132_run0Rows.map Grid.ofRows
private theorem box19941_6_gram132_run0_eq : (box19941_6_gram131_left.bind (run row19941Orientation.signs 32 0xba63b653a65363b2a362a632653263b0a3b7b6a7637575b460b3b632b671b471b74174ba61b261526532b671b741632074bab6a7a2b3a653b2536052653250b1b741632074baa3b7a5b3b073605250b1b74174baa3b770b4b73070b4b07374ba70b4b073b74174ba70b4b731)) = box19941_6_gram132_run0 := by decide +kernel

private def box19941_6_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram132_run0.bind (run row19941Orientation.signs 22 0xba63b653a65363b2a362a632653263b0a3b7b6a7637575b460b3b632b671b471b74174ba61b261526532b671))).map Grid.toRows)
private def box19941_6_gram132_run32 : Option (Grid 12) := box19941_6_gram132_run32Rows.map Grid.ofRows
private theorem box19941_6_gram132_run32_eq : (box19941_6_gram132_run0.bind (run row19941Orientation.signs 22 0xba63b653a65363b2a362a632653263b0a3b7b6a7637575b460b3b632b671b471b74174ba61b261526532b671)) = box19941_6_gram132_run32 := by decide +kernel

private theorem box19941_6_gram132_run : box19941_6_gram131_left.bind (run row19941Orientation.signs 54 0xba63b653a65363b2a362a632653263b0a3b7b6a7637575b460b3b632b671b471b74174ba61b261526532b671b741632074bab6a7a2b3a653b2536052653250b1b741632074baa3b7a5b3b073605250b1b74174baa3b770b4b73070b4b07374ba70b4b073b74174ba70b4b731) = box19941_6_gram132_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0xba63b653a65363b2a362a632653263b0a3b7b6a7637575b460b3b632b671b471b74174ba61b261526532b671b741632074bab6a7a2b3a653b2536052653250b1b741632074baa3b7a5b3b073605250b1b74174baa3b770b4b73070b4b07374ba70b4b073b74174ba70b4b731 box19941_6_gram132_run0_eq (box19941_6_gram132_run32_eq)

def box19941_6_gram132 : Tree 12 := .close 54 0xba63b653a65363b2a362a632653263b0a3b7b6a7637575b460b3b632b671b471b74174ba61b261526532b671b741632074bab6a7a2b3a653b2536052653250b1b741632074baa3b7a5b3b073605250b1b74174baa3b770b4b73070b4b07374ba70b4b073b74174ba70b4b731
private theorem box19941_6_gram132_checked : box19941_6_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram132_run (by decide +kernel)

private def box19941_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram131_right.bind (run row19941Orientation.signs 32 0x307663a56375a354a5b375b370b360b35362b6526052b63275326532703243b172b132b1b671b251a341b231502143b0b73021306320321021b570b4b083b253b031))).map Grid.toRows)
private def box19941_6_gram133_run0 : Option (Grid 12) := box19941_6_gram133_run0Rows.map Grid.ofRows
private theorem box19941_6_gram133_run0_eq : (box19941_6_gram131_right.bind (run row19941Orientation.signs 32 0x307663a56375a354a5b375b370b360b35362b6526052b63275326532703243b172b132b1b671b251a341b231502143b0b73021306320321021b570b4b083b253b031)) = box19941_6_gram133_run0 := by decide +kernel

private def box19941_6_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram133_run0.bind (run row19941Orientation.signs 1 0x3076))).map Grid.toRows)
private def box19941_6_gram133_run32 : Option (Grid 12) := box19941_6_gram133_run32Rows.map Grid.ofRows
private theorem box19941_6_gram133_run32_eq : (box19941_6_gram133_run0.bind (run row19941Orientation.signs 1 0x3076)) = box19941_6_gram133_run32 := by decide +kernel

private theorem box19941_6_gram133_run : box19941_6_gram131_right.bind (run row19941Orientation.signs 33 0x307663a56375a354a5b375b370b360b35362b6526052b63275326532703243b172b132b1b671b251a341b231502143b0b73021306320321021b570b4b083b253b031) = box19941_6_gram133_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x307663a56375a354a5b375b370b360b35362b6526052b63275326532703243b172b132b1b671b251a341b231502143b0b73021306320321021b570b4b083b253b031 box19941_6_gram133_run0_eq (box19941_6_gram133_run32_eq)

def box19941_6_gram133 : Tree 12 := .close 33 0x307663a56375a354a5b375b370b360b35362b6526052b63275326532703243b172b132b1b671b251a341b231502143b0b73021306320321021b570b4b083b253b031
private theorem box19941_6_gram133_checked : box19941_6_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram133_run (by decide +kernel)

def box19941_6_gram131 : Tree 12 := .split 9 0x74baa5b1b721a2b5a1b4b25354b1b251b051 3 11 (-87423006527693) box19941_6_gram132 box19941_6_gram133
private theorem box19941_6_gram131_checked : box19941_6_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram131_run box19941_6_gram131_left_eq box19941_6_gram131_right_eq box19941_6_gram132_checked box19941_6_gram133_checked

def box19941_6_gram129 : Tree 12 := .split 0 0x0 1 11 (87423006527693) box19941_6_gram130 box19941_6_gram131
private theorem box19941_6_gram129_checked : box19941_6_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram121_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram129_run box19941_6_gram129_left_eq box19941_6_gram129_right_eq box19941_6_gram130_checked box19941_6_gram131_checked

def box19941_6_gram121 : Tree 12 := .split 0 0x0 4 11 (63891426070676) box19941_6_gram122 box19941_6_gram129
private theorem box19941_6_gram121_checked : box19941_6_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram121_run box19941_6_gram121_left_eq box19941_6_gram121_right_eq box19941_6_gram122_checked box19941_6_gram129_checked

private def box19941_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram120_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_6_gram134_run0 : Option (Grid 12) := box19941_6_gram134_run0Rows.map Grid.ofRows
private theorem box19941_6_gram134_run0_eq : (box19941_6_gram120_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_6_gram134_run0 := by decide +kernel

private theorem box19941_6_gram134_run : box19941_6_gram120_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_6_gram134_run0 :=
  box19941_6_gram134_run0_eq

def box19941_6_gram134 : Tree 12 := .close 2 0xb352b231
private theorem box19941_6_gram134_checked : box19941_6_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram134_run (by decide +kernel)

def box19941_6_gram120 : Tree 12 := .split 0 0x0 3 11 (-63891426070676) box19941_6_gram121 box19941_6_gram134
private theorem box19941_6_gram120_checked : box19941_6_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram120_run box19941_6_gram120_left_eq box19941_6_gram120_right_eq box19941_6_gram121_checked box19941_6_gram134_checked

def box19941_6_gram112 : Tree 12 := .split 0 0x0 1 11 (63891426070676) box19941_6_gram113 box19941_6_gram120
private theorem box19941_6_gram112_checked : box19941_6_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram111_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram112_run box19941_6_gram112_left_eq box19941_6_gram112_right_eq box19941_6_gram113_checked box19941_6_gram120_checked

private theorem box19941_6_gram135_run : box19941_6_gram111_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram111_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram111_right

private def box19941_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram111_right 0 0 1 11 (63891426070676) false).map Grid.toRows)
private def box19941_6_gram135_left : Option (Grid 12) := box19941_6_gram135_leftRows.map Grid.ofRows
private theorem box19941_6_gram135_left_eq : splitChild? row19941Orientation.signs box19941_6_gram111_right 0 0 1 11 (63891426070676) false = box19941_6_gram135_left := by decide +kernel

private def box19941_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram111_right 0 0 1 11 (63891426070676) true).map Grid.toRows)
private def box19941_6_gram135_right : Option (Grid 12) := box19941_6_gram135_rightRows.map Grid.ofRows
private theorem box19941_6_gram135_right_eq : splitChild? row19941Orientation.signs box19941_6_gram111_right 0 0 1 11 (63891426070676) true = box19941_6_gram135_right := by decide +kernel

private theorem box19941_6_gram136_run : box19941_6_gram135_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram135_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram135_left

private def box19941_6_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram135_left 0 0 4 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram136_left : Option (Grid 12) := box19941_6_gram136_leftRows.map Grid.ofRows
private theorem box19941_6_gram136_left_eq : splitChild? row19941Orientation.signs box19941_6_gram135_left 0 0 4 11 (158017747898744) false = box19941_6_gram136_left := by decide +kernel

private def box19941_6_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram135_left 0 0 4 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram136_right : Option (Grid 12) := box19941_6_gram136_rightRows.map Grid.ofRows
private theorem box19941_6_gram136_right_eq : splitChild? row19941Orientation.signs box19941_6_gram135_left 0 0 4 11 (158017747898744) true = box19941_6_gram136_right := by decide +kernel

private theorem box19941_6_gram137_run : box19941_6_gram136_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram136_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram136_left

private def box19941_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram136_left 0 0 1 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram137_left : Option (Grid 12) := box19941_6_gram137_leftRows.map Grid.ofRows
private theorem box19941_6_gram137_left_eq : splitChild? row19941Orientation.signs box19941_6_gram136_left 0 0 1 11 (40359845613659) false = box19941_6_gram137_left := by decide +kernel

private def box19941_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram136_left 0 0 1 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram137_right : Option (Grid 12) := box19941_6_gram137_rightRows.map Grid.ofRows
private theorem box19941_6_gram137_right_eq : splitChild? row19941Orientation.signs box19941_6_gram136_left 0 0 1 11 (40359845613659) true = box19941_6_gram137_right := by decide +kernel

private def box19941_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram137_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_6_gram138_run0 : Option (Grid 12) := box19941_6_gram138_run0Rows.map Grid.ofRows
private theorem box19941_6_gram138_run0_eq : (box19941_6_gram137_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_6_gram138_run0 := by decide +kernel

private theorem box19941_6_gram138_run : box19941_6_gram137_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_6_gram138_run0 :=
  box19941_6_gram138_run0_eq

def box19941_6_gram138 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_6_gram138_checked : box19941_6_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram138_run (by decide +kernel)

private def box19941_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram137_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231))).map Grid.toRows)
private def box19941_6_gram139_run0 : Option (Grid 12) := box19941_6_gram139_run0Rows.map Grid.ofRows
private theorem box19941_6_gram139_run0_eq : (box19941_6_gram137_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231)) = box19941_6_gram139_run0 := by decide +kernel

private theorem box19941_6_gram139_run : box19941_6_gram137_right.bind (run row19941Orientation.signs 5 0x20b1b031b352b051b231) = box19941_6_gram139_run0 :=
  box19941_6_gram139_run0_eq

def box19941_6_gram139 : Tree 12 := .close 5 0x20b1b031b352b051b231
private theorem box19941_6_gram139_checked : box19941_6_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram139_run (by decide +kernel)

def box19941_6_gram137 : Tree 12 := .split 0 0x0 1 11 (40359845613659) box19941_6_gram138 box19941_6_gram139
private theorem box19941_6_gram137_checked : box19941_6_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram136_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram137_run box19941_6_gram137_left_eq box19941_6_gram137_right_eq box19941_6_gram138_checked box19941_6_gram139_checked

private def box19941_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram136_right.bind (run row19941Orientation.signs 2 0xb1a454b1))).map Grid.toRows)
private def box19941_6_gram140_run0 : Option (Grid 12) := box19941_6_gram140_run0Rows.map Grid.ofRows
private theorem box19941_6_gram140_run0_eq : (box19941_6_gram136_right.bind (run row19941Orientation.signs 2 0xb1a454b1)) = box19941_6_gram140_run0 := by decide +kernel

private theorem box19941_6_gram140_run : box19941_6_gram136_right.bind (run row19941Orientation.signs 2 0xb1a454b1) = box19941_6_gram140_run0 :=
  box19941_6_gram140_run0_eq

private def box19941_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram140_run0 0 0 4 11 (181549328355761) false).map Grid.toRows)
private def box19941_6_gram140_left : Option (Grid 12) := box19941_6_gram140_leftRows.map Grid.ofRows
private theorem box19941_6_gram140_left_eq : splitChild? row19941Orientation.signs box19941_6_gram140_run0 0 0 4 11 (181549328355761) false = box19941_6_gram140_left := by decide +kernel

private def box19941_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram140_run0 0 0 4 11 (181549328355761) true).map Grid.toRows)
private def box19941_6_gram140_right : Option (Grid 12) := box19941_6_gram140_rightRows.map Grid.ofRows
private theorem box19941_6_gram140_right_eq : splitChild? row19941Orientation.signs box19941_6_gram140_run0 0 0 4 11 (181549328355761) true = box19941_6_gram140_right := by decide +kernel

private def box19941_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram140_left.bind (run row19941Orientation.signs 13 0xa17575b4b7a4715375a1a571745175ba74baa5b1b7a1a5b4a1b4))).map Grid.toRows)
private def box19941_6_gram141_run0 : Option (Grid 12) := box19941_6_gram141_run0Rows.map Grid.ofRows
private theorem box19941_6_gram141_run0_eq : (box19941_6_gram140_left.bind (run row19941Orientation.signs 13 0xa17575b4b7a4715375a1a571745175ba74baa5b1b7a1a5b4a1b4)) = box19941_6_gram141_run0 := by decide +kernel

private theorem box19941_6_gram141_run : box19941_6_gram140_left.bind (run row19941Orientation.signs 13 0xa17575b4b7a4715375a1a571745175ba74baa5b1b7a1a5b4a1b4) = box19941_6_gram141_run0 :=
  box19941_6_gram141_run0_eq

def box19941_6_gram141 : Tree 12 := .close 13 0xa17575b4b7a4715375a1a571745175ba74baa5b1b7a1a5b4a1b4
private theorem box19941_6_gram141_checked : box19941_6_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram140_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram141_run (by decide +kernel)

private def box19941_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram140_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_6_gram142_run0 : Option (Grid 12) := box19941_6_gram142_run0Rows.map Grid.ofRows
private theorem box19941_6_gram142_run0_eq : (box19941_6_gram140_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_6_gram142_run0 := by decide +kernel

private theorem box19941_6_gram142_run : box19941_6_gram140_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_6_gram142_run0 :=
  box19941_6_gram142_run0_eq

def box19941_6_gram142 : Tree 12 := .close 1 0xb084
private theorem box19941_6_gram142_checked : box19941_6_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram140_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram142_run (by decide +kernel)

def box19941_6_gram140 : Tree 12 := .split 2 0xb1a454b1 4 11 (181549328355761) box19941_6_gram141 box19941_6_gram142
private theorem box19941_6_gram140_checked : box19941_6_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram140_run box19941_6_gram140_left_eq box19941_6_gram140_right_eq box19941_6_gram141_checked box19941_6_gram142_checked

def box19941_6_gram136 : Tree 12 := .split 0 0x0 4 11 (158017747898744) box19941_6_gram137 box19941_6_gram140
private theorem box19941_6_gram136_checked : box19941_6_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram135_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram136_run box19941_6_gram136_left_eq box19941_6_gram136_right_eq box19941_6_gram137_checked box19941_6_gram140_checked

private theorem box19941_6_gram143_run : box19941_6_gram135_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram135_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram135_right

private def box19941_6_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram135_right 0 0 3 11 (-63891426070676) false).map Grid.toRows)
private def box19941_6_gram143_left : Option (Grid 12) := box19941_6_gram143_leftRows.map Grid.ofRows
private theorem box19941_6_gram143_left_eq : splitChild? row19941Orientation.signs box19941_6_gram135_right 0 0 3 11 (-63891426070676) false = box19941_6_gram143_left := by decide +kernel

private def box19941_6_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram135_right 0 0 3 11 (-63891426070676) true).map Grid.toRows)
private def box19941_6_gram143_right : Option (Grid 12) := box19941_6_gram143_rightRows.map Grid.ofRows
private theorem box19941_6_gram143_right_eq : splitChild? row19941Orientation.signs box19941_6_gram135_right 0 0 3 11 (-63891426070676) true = box19941_6_gram143_right := by decide +kernel

private theorem box19941_6_gram144_run : box19941_6_gram143_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram143_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram143_left

private def box19941_6_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram143_left 0 0 4 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram144_left : Option (Grid 12) := box19941_6_gram144_leftRows.map Grid.ofRows
private theorem box19941_6_gram144_left_eq : splitChild? row19941Orientation.signs box19941_6_gram143_left 0 0 4 11 (158017747898744) false = box19941_6_gram144_left := by decide +kernel

private def box19941_6_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram143_left 0 0 4 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram144_right : Option (Grid 12) := box19941_6_gram144_rightRows.map Grid.ofRows
private theorem box19941_6_gram144_right_eq : splitChild? row19941Orientation.signs box19941_6_gram143_left 0 0 4 11 (158017747898744) true = box19941_6_gram144_right := by decide +kernel

private theorem box19941_6_gram145_run : box19941_6_gram144_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram144_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram144_left

private def box19941_6_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram144_left 0 0 1 11 (87423006527693) false).map Grid.toRows)
private def box19941_6_gram145_left : Option (Grid 12) := box19941_6_gram145_leftRows.map Grid.ofRows
private theorem box19941_6_gram145_left_eq : splitChild? row19941Orientation.signs box19941_6_gram144_left 0 0 1 11 (87423006527693) false = box19941_6_gram145_left := by decide +kernel

private def box19941_6_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram144_left 0 0 1 11 (87423006527693) true).map Grid.toRows)
private def box19941_6_gram145_right : Option (Grid 12) := box19941_6_gram145_rightRows.map Grid.ofRows
private theorem box19941_6_gram145_right_eq : splitChild? row19941Orientation.signs box19941_6_gram144_left 0 0 1 11 (87423006527693) true = box19941_6_gram145_right := by decide +kernel

private def box19941_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram145_left.bind (run row19941Orientation.signs 23 0xb031b321b02121303210b1a721b3b073b2535362703272b1b251b0517231b721b3212130321021b5a1b4b253b251))).map Grid.toRows)
private def box19941_6_gram146_run0 : Option (Grid 12) := box19941_6_gram146_run0Rows.map Grid.ofRows
private theorem box19941_6_gram146_run0_eq : (box19941_6_gram145_left.bind (run row19941Orientation.signs 23 0xb031b321b02121303210b1a721b3b073b2535362703272b1b251b0517231b721b3212130321021b5a1b4b253b251)) = box19941_6_gram146_run0 := by decide +kernel

private theorem box19941_6_gram146_run : box19941_6_gram145_left.bind (run row19941Orientation.signs 23 0xb031b321b02121303210b1a721b3b073b2535362703272b1b251b0517231b721b3212130321021b5a1b4b253b251) = box19941_6_gram146_run0 :=
  box19941_6_gram146_run0_eq

def box19941_6_gram146 : Tree 12 := .close 23 0xb031b321b02121303210b1a721b3b073b2535362703272b1b251b0517231b721b3212130321021b5a1b4b253b251
private theorem box19941_6_gram146_checked : box19941_6_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram146_run (by decide +kernel)

private def box19941_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram145_right.bind (run row19941Orientation.signs 13 0xb1a771b575b4b7a474b1b7a1b74174bab721a1b4b25354b1b251))).map Grid.toRows)
private def box19941_6_gram147_run0 : Option (Grid 12) := box19941_6_gram147_run0Rows.map Grid.ofRows
private theorem box19941_6_gram147_run0_eq : (box19941_6_gram145_right.bind (run row19941Orientation.signs 13 0xb1a771b575b4b7a474b1b7a1b74174bab721a1b4b25354b1b251)) = box19941_6_gram147_run0 := by decide +kernel

private theorem box19941_6_gram147_run : box19941_6_gram145_right.bind (run row19941Orientation.signs 13 0xb1a771b575b4b7a474b1b7a1b74174bab721a1b4b25354b1b251) = box19941_6_gram147_run0 :=
  box19941_6_gram147_run0_eq

def box19941_6_gram147 : Tree 12 := .close 13 0xb1a771b575b4b7a474b1b7a1b74174bab721a1b4b25354b1b251
private theorem box19941_6_gram147_checked : box19941_6_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram147_run (by decide +kernel)

def box19941_6_gram145 : Tree 12 := .split 0 0x0 1 11 (87423006527693) box19941_6_gram146 box19941_6_gram147
private theorem box19941_6_gram145_checked : box19941_6_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram145_run box19941_6_gram145_left_eq box19941_6_gram145_right_eq box19941_6_gram146_checked box19941_6_gram147_checked

private theorem box19941_6_gram148_run : box19941_6_gram144_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram144_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram144_right

private def box19941_6_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram144_right 0 0 1 11 (87423006527693) false).map Grid.toRows)
private def box19941_6_gram148_left : Option (Grid 12) := box19941_6_gram148_leftRows.map Grid.ofRows
private theorem box19941_6_gram148_left_eq : splitChild? row19941Orientation.signs box19941_6_gram144_right 0 0 1 11 (87423006527693) false = box19941_6_gram148_left := by decide +kernel

private def box19941_6_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram144_right 0 0 1 11 (87423006527693) true).map Grid.toRows)
private def box19941_6_gram148_right : Option (Grid 12) := box19941_6_gram148_rightRows.map Grid.ofRows
private theorem box19941_6_gram148_right_eq : splitChild? row19941Orientation.signs box19941_6_gram144_right 0 0 1 11 (87423006527693) true = box19941_6_gram148_right := by decide +kernel

private def box19941_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram148_left.bind (run row19941Orientation.signs 24 0xb031b321b02121303210b1a721b3b073b2535362703272b1b251b0517231b721b32172302130321021b5a1b4b253b251))).map Grid.toRows)
private def box19941_6_gram149_run0 : Option (Grid 12) := box19941_6_gram149_run0Rows.map Grid.ofRows
private theorem box19941_6_gram149_run0_eq : (box19941_6_gram148_left.bind (run row19941Orientation.signs 24 0xb031b321b02121303210b1a721b3b073b2535362703272b1b251b0517231b721b32172302130321021b5a1b4b253b251)) = box19941_6_gram149_run0 := by decide +kernel

private theorem box19941_6_gram149_run : box19941_6_gram148_left.bind (run row19941Orientation.signs 24 0xb031b321b02121303210b1a721b3b073b2535362703272b1b251b0517231b721b32172302130321021b5a1b4b253b251) = box19941_6_gram149_run0 :=
  box19941_6_gram149_run0_eq

def box19941_6_gram149 : Tree 12 := .close 24 0xb031b321b02121303210b1a721b3b073b2535362703272b1b251b0517231b721b32172302130321021b5a1b4b253b251
private theorem box19941_6_gram149_checked : box19941_6_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram149_run (by decide +kernel)

private def box19941_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram148_right.bind (run row19941Orientation.signs 11 0x41baa1b7b4a7b7a4b7a1b74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_6_gram150_run0 : Option (Grid 12) := box19941_6_gram150_run0Rows.map Grid.ofRows
private theorem box19941_6_gram150_run0_eq : (box19941_6_gram148_right.bind (run row19941Orientation.signs 11 0x41baa1b7b4a7b7a4b7a1b74174bab721a1b4b253b251)) = box19941_6_gram150_run0 := by decide +kernel

private theorem box19941_6_gram150_run : box19941_6_gram148_right.bind (run row19941Orientation.signs 11 0x41baa1b7b4a7b7a4b7a1b74174bab721a1b4b253b251) = box19941_6_gram150_run0 :=
  box19941_6_gram150_run0_eq

def box19941_6_gram150 : Tree 12 := .close 11 0x41baa1b7b4a7b7a4b7a1b74174bab721a1b4b253b251
private theorem box19941_6_gram150_checked : box19941_6_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram148_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram150_run (by decide +kernel)

def box19941_6_gram148 : Tree 12 := .split 0 0x0 1 11 (87423006527693) box19941_6_gram149 box19941_6_gram150
private theorem box19941_6_gram148_checked : box19941_6_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram148_run box19941_6_gram148_left_eq box19941_6_gram148_right_eq box19941_6_gram149_checked box19941_6_gram150_checked

def box19941_6_gram144 : Tree 12 := .split 0 0x0 4 11 (158017747898744) box19941_6_gram145 box19941_6_gram148
private theorem box19941_6_gram144_checked : box19941_6_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram143_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram144_run box19941_6_gram144_left_eq box19941_6_gram144_right_eq box19941_6_gram145_checked box19941_6_gram148_checked

private def box19941_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram143_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_6_gram151_run0 : Option (Grid 12) := box19941_6_gram151_run0Rows.map Grid.ofRows
private theorem box19941_6_gram151_run0_eq : (box19941_6_gram143_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_6_gram151_run0 := by decide +kernel

private theorem box19941_6_gram151_run : box19941_6_gram143_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_6_gram151_run0 :=
  box19941_6_gram151_run0_eq

def box19941_6_gram151 : Tree 12 := .close 2 0xb352b231
private theorem box19941_6_gram151_checked : box19941_6_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram151_run (by decide +kernel)

def box19941_6_gram143 : Tree 12 := .split 0 0x0 3 11 (-63891426070676) box19941_6_gram144 box19941_6_gram151
private theorem box19941_6_gram143_checked : box19941_6_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram135_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram143_run box19941_6_gram143_left_eq box19941_6_gram143_right_eq box19941_6_gram144_checked box19941_6_gram151_checked

def box19941_6_gram135 : Tree 12 := .split 0 0x0 1 11 (63891426070676) box19941_6_gram136 box19941_6_gram143
private theorem box19941_6_gram135_checked : box19941_6_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram111_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram135_run box19941_6_gram135_left_eq box19941_6_gram135_right_eq box19941_6_gram136_checked box19941_6_gram143_checked

def box19941_6_gram111 : Tree 12 := .split 0 0x0 4 11 (110954586984710) box19941_6_gram112 box19941_6_gram135
theorem box19941_6_gram111_checked : box19941_6_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram111_run box19941_6_gram111_left_eq box19941_6_gram111_right_eq box19941_6_gram112_checked box19941_6_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
