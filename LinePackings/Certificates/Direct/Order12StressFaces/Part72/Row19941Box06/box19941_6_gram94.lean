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
private theorem box19941_6_gram94_run : box19941_6_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram2_right

private def box19941_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram2_right 0 0 1 11 (63891426070676) false).map Grid.toRows)
private def box19941_6_gram94_left : Option (Grid 12) := box19941_6_gram94_leftRows.map Grid.ofRows
private theorem box19941_6_gram94_left_eq : splitChild? row19941Orientation.signs box19941_6_gram2_right 0 0 1 11 (63891426070676) false = box19941_6_gram94_left := by decide +kernel

private def box19941_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram2_right 0 0 1 11 (63891426070676) true).map Grid.toRows)
private def box19941_6_gram94_right : Option (Grid 12) := box19941_6_gram94_rightRows.map Grid.ofRows
private theorem box19941_6_gram94_right_eq : splitChild? row19941Orientation.signs box19941_6_gram2_right 0 0 1 11 (63891426070676) true = box19941_6_gram94_right := by decide +kernel

private def box19941_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram94_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_6_gram95_run0 : Option (Grid 12) := box19941_6_gram95_run0Rows.map Grid.ofRows
private theorem box19941_6_gram95_run0_eq : (box19941_6_gram94_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_6_gram95_run0 := by decide +kernel

private theorem box19941_6_gram95_run : box19941_6_gram94_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_6_gram95_run0 :=
  box19941_6_gram95_run0_eq

private def box19941_6_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram95_run0 0 0 3 11 (-158017747898744) false).map Grid.toRows)
private def box19941_6_gram95_left : Option (Grid 12) := box19941_6_gram95_leftRows.map Grid.ofRows
private theorem box19941_6_gram95_left_eq : splitChild? row19941Orientation.signs box19941_6_gram95_run0 0 0 3 11 (-158017747898744) false = box19941_6_gram95_left := by decide +kernel

private def box19941_6_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram95_run0 0 0 3 11 (-158017747898744) true).map Grid.toRows)
private def box19941_6_gram95_right : Option (Grid 12) := box19941_6_gram95_rightRows.map Grid.ofRows
private theorem box19941_6_gram95_right_eq : splitChild? row19941Orientation.signs box19941_6_gram95_run0 0 0 3 11 (-158017747898744) true = box19941_6_gram95_right := by decide +kernel

private def box19941_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram95_left.bind (run row19941Orientation.signs 12 0x105353626532502121303210215353626375754174bab731))).map Grid.toRows)
private def box19941_6_gram96_run0 : Option (Grid 12) := box19941_6_gram96_run0Rows.map Grid.ofRows
private theorem box19941_6_gram96_run0_eq : (box19941_6_gram95_left.bind (run row19941Orientation.signs 12 0x105353626532502121303210215353626375754174bab731)) = box19941_6_gram96_run0 := by decide +kernel

private theorem box19941_6_gram96_run : box19941_6_gram95_left.bind (run row19941Orientation.signs 12 0x105353626532502121303210215353626375754174bab731) = box19941_6_gram96_run0 :=
  box19941_6_gram96_run0_eq

def box19941_6_gram96 : Tree 12 := .close 12 0x105353626532502121303210215353626375754174bab731
private theorem box19941_6_gram96_checked : box19941_6_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram95_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram96_run (by decide +kernel)

private def box19941_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram95_right.bind (run row19941Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box19941_6_gram97_run0 : Option (Grid 12) := box19941_6_gram97_run0Rows.map Grid.ofRows
private theorem box19941_6_gram97_run0_eq : (box19941_6_gram95_right.bind (run row19941Orientation.signs 1 0x87b3)) = box19941_6_gram97_run0 := by decide +kernel

private theorem box19941_6_gram97_run : box19941_6_gram95_right.bind (run row19941Orientation.signs 1 0x87b3) = box19941_6_gram97_run0 :=
  box19941_6_gram97_run0_eq

private def box19941_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram97_run0 0 0 4 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram97_left : Option (Grid 12) := box19941_6_gram97_leftRows.map Grid.ofRows
private theorem box19941_6_gram97_left_eq : splitChild? row19941Orientation.signs box19941_6_gram97_run0 0 0 4 11 (158017747898744) false = box19941_6_gram97_left := by decide +kernel

private def box19941_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram97_run0 0 0 4 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram97_right : Option (Grid 12) := box19941_6_gram97_rightRows.map Grid.ofRows
private theorem box19941_6_gram97_right_eq : splitChild? row19941Orientation.signs box19941_6_gram97_run0 0 0 4 11 (158017747898744) true = box19941_6_gram97_right := by decide +kernel

private def box19941_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram97_left.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_6_gram98_run0 : Option (Grid 12) := box19941_6_gram98_run0Rows.map Grid.ofRows
private theorem box19941_6_gram98_run0_eq : (box19941_6_gram97_left.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_6_gram98_run0 := by decide +kernel

private theorem box19941_6_gram98_run : box19941_6_gram97_left.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_6_gram98_run0 :=
  box19941_6_gram98_run0_eq

private def box19941_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram98_run0 0 0 1 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram98_left : Option (Grid 12) := box19941_6_gram98_leftRows.map Grid.ofRows
private theorem box19941_6_gram98_left_eq : splitChild? row19941Orientation.signs box19941_6_gram98_run0 0 0 1 11 (40359845613659) false = box19941_6_gram98_left := by decide +kernel

private def box19941_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram98_run0 0 0 1 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram98_right : Option (Grid 12) := box19941_6_gram98_rightRows.map Grid.ofRows
private theorem box19941_6_gram98_right_eq : splitChild? row19941Orientation.signs box19941_6_gram98_run0 0 0 1 11 (40359845613659) true = box19941_6_gram98_right := by decide +kernel

private def box19941_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram98_left.bind (run row19941Orientation.signs 32 0x8375876575b4b7a486948753865384536453b7436532537185b784b754b743b774b5b475637575b4b7a487b3653274b5b475637575b4b7a4653274b5b475637575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731))).map Grid.toRows)
private def box19941_6_gram99_run0 : Option (Grid 12) := box19941_6_gram99_run0Rows.map Grid.ofRows
private theorem box19941_6_gram99_run0_eq : (box19941_6_gram98_left.bind (run row19941Orientation.signs 32 0x8375876575b4b7a486948753865384536453b7436532537185b784b754b743b774b5b475637575b4b7a487b3653274b5b475637575b4b7a4653274b5b475637575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731)) = box19941_6_gram99_run0 := by decide +kernel

private def box19941_6_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram99_run0.bind (run row19941Orientation.signs 12 0x8375876575b4b7a486948753865384536453b74365325371))).map Grid.toRows)
private def box19941_6_gram99_run32 : Option (Grid 12) := box19941_6_gram99_run32Rows.map Grid.ofRows
private theorem box19941_6_gram99_run32_eq : (box19941_6_gram99_run0.bind (run row19941Orientation.signs 12 0x8375876575b4b7a486948753865384536453b74365325371)) = box19941_6_gram99_run32 := by decide +kernel

private theorem box19941_6_gram99_run : box19941_6_gram98_left.bind (run row19941Orientation.signs 44 0x8375876575b4b7a486948753865384536453b7436532537185b784b754b743b774b5b475637575b4b7a487b3653274b5b475637575b4b7a4653274b5b475637575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731) = box19941_6_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x8375876575b4b7a486948753865384536453b7436532537185b784b754b743b774b5b475637575b4b7a487b3653274b5b475637575b4b7a4653274b5b475637575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731 box19941_6_gram99_run0_eq (box19941_6_gram99_run32_eq)

def box19941_6_gram99 : Tree 12 := .close 44 0x8375876575b4b7a486948753865384536453b7436532537185b784b754b743b774b5b475637575b4b7a487b3653274b5b475637575b4b7a4653274b5b475637575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731
private theorem box19941_6_gram99_checked : box19941_6_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram99_run (by decide +kernel)

private def box19941_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram98_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_6_gram100_run0 : Option (Grid 12) := box19941_6_gram100_run0Rows.map Grid.ofRows
private theorem box19941_6_gram100_run0_eq : (box19941_6_gram98_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731)) = box19941_6_gram100_run0 := by decide +kernel

private theorem box19941_6_gram100_run : box19941_6_gram98_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71baa1b4b7a474b1b731) = box19941_6_gram100_run0 :=
  box19941_6_gram100_run0_eq

def box19941_6_gram100 : Tree 12 := .close 8 0xba71b74174ba71baa1b4b7a474b1b731
private theorem box19941_6_gram100_checked : box19941_6_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram100_run (by decide +kernel)

def box19941_6_gram98 : Tree 12 := .split 2 0x74baa1b4 1 11 (40359845613659) box19941_6_gram99 box19941_6_gram100
private theorem box19941_6_gram98_checked : box19941_6_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram97_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram98_run box19941_6_gram98_left_eq box19941_6_gram98_right_eq box19941_6_gram99_checked box19941_6_gram100_checked

private def box19941_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram97_right.bind (run row19941Orientation.signs 8 0x708484b074ba54b1b051b731a1b4b1a4))).map Grid.toRows)
private def box19941_6_gram101_run0 : Option (Grid 12) := box19941_6_gram101_run0Rows.map Grid.ofRows
private theorem box19941_6_gram101_run0_eq : (box19941_6_gram97_right.bind (run row19941Orientation.signs 8 0x708484b074ba54b1b051b731a1b4b1a4)) = box19941_6_gram101_run0 := by decide +kernel

private theorem box19941_6_gram101_run : box19941_6_gram97_right.bind (run row19941Orientation.signs 8 0x708484b074ba54b1b051b731a1b4b1a4) = box19941_6_gram101_run0 :=
  box19941_6_gram101_run0_eq

private def box19941_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram101_run0 0 0 3 11 (-134486167441727) false).map Grid.toRows)
private def box19941_6_gram101_left : Option (Grid 12) := box19941_6_gram101_leftRows.map Grid.ofRows
private theorem box19941_6_gram101_left_eq : splitChild? row19941Orientation.signs box19941_6_gram101_run0 0 0 3 11 (-134486167441727) false = box19941_6_gram101_left := by decide +kernel

private def box19941_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram101_run0 0 0 3 11 (-134486167441727) true).map Grid.toRows)
private def box19941_6_gram101_right : Option (Grid 12) := box19941_6_gram101_rightRows.map Grid.ofRows
private theorem box19941_6_gram101_right_eq : splitChild? row19941Orientation.signs box19941_6_gram101_run0 0 0 3 11 (-134486167441727) true = box19941_6_gram101_right := by decide +kernel

private def box19941_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram101_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b08470874074ba71ba87b3b073425343b1b731))).map Grid.toRows)
private def box19941_6_gram102_run0 : Option (Grid 12) := box19941_6_gram102_run0Rows.map Grid.ofRows
private theorem box19941_6_gram102_run0_eq : (box19941_6_gram101_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b08470874074ba71ba87b3b073425343b1b731)) = box19941_6_gram102_run0 := by decide +kernel

private theorem box19941_6_gram102_run : box19941_6_gram101_left.bind (run row19941Orientation.signs 18 0x8174817381434372745242717251754184b08470874074ba71ba87b3b073425343b1b731) = box19941_6_gram102_run0 :=
  box19941_6_gram102_run0_eq

def box19941_6_gram102 : Tree 12 := .close 18 0x8174817381434372745242717251754184b08470874074ba71ba87b3b073425343b1b731
private theorem box19941_6_gram102_checked : box19941_6_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram102_run (by decide +kernel)

private def box19941_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram101_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3))).map Grid.toRows)
private def box19941_6_gram103_run0 : Option (Grid 12) := box19941_6_gram103_run0Rows.map Grid.ofRows
private theorem box19941_6_gram103_run0_eq : (box19941_6_gram101_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3)) = box19941_6_gram103_run0 := by decide +kernel

private theorem box19941_6_gram103_run : box19941_6_gram101_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3) = box19941_6_gram103_run0 :=
  box19941_6_gram103_run0_eq

private def box19941_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram103_run0 0 0 4 11 (181549328355761) false).map Grid.toRows)
private def box19941_6_gram103_left : Option (Grid 12) := box19941_6_gram103_leftRows.map Grid.ofRows
private theorem box19941_6_gram103_left_eq : splitChild? row19941Orientation.signs box19941_6_gram103_run0 0 0 4 11 (181549328355761) false = box19941_6_gram103_left := by decide +kernel

private def box19941_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram103_run0 0 0 4 11 (181549328355761) true).map Grid.toRows)
private def box19941_6_gram103_right : Option (Grid 12) := box19941_6_gram103_rightRows.map Grid.ofRows
private theorem box19941_6_gram103_right_eq : splitChild? row19941Orientation.signs box19941_6_gram103_run0 0 0 4 11 (181549328355761) true = box19941_6_gram103_right := by decide +kernel

private def box19941_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram103_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_6_gram104_run0 : Option (Grid 12) := box19941_6_gram104_run0Rows.map Grid.ofRows
private theorem box19941_6_gram104_run0_eq : (box19941_6_gram103_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_6_gram104_run0 := by decide +kernel

private theorem box19941_6_gram104_run : box19941_6_gram103_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_6_gram104_run0 :=
  box19941_6_gram104_run0_eq

def box19941_6_gram104 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_6_gram104_checked : box19941_6_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram103_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram104_run (by decide +kernel)

private def box19941_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram103_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_6_gram105_run0 : Option (Grid 12) := box19941_6_gram105_run0Rows.map Grid.ofRows
private theorem box19941_6_gram105_run0_eq : (box19941_6_gram103_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_6_gram105_run0 := by decide +kernel

private theorem box19941_6_gram105_run : box19941_6_gram103_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_6_gram105_run0 :=
  box19941_6_gram105_run0_eq

def box19941_6_gram105 : Tree 12 := .close 1 0xb084
private theorem box19941_6_gram105_checked : box19941_6_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram105_run (by decide +kernel)

def box19941_6_gram103 : Tree 12 := .split 4 0x84b0b073708487b3 4 11 (181549328355761) box19941_6_gram104 box19941_6_gram105
private theorem box19941_6_gram103_checked : box19941_6_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram103_run box19941_6_gram103_left_eq box19941_6_gram103_right_eq box19941_6_gram104_checked box19941_6_gram105_checked

def box19941_6_gram101 : Tree 12 := .split 8 0x708484b074ba54b1b051b731a1b4b1a4 3 11 (-134486167441727) box19941_6_gram102 box19941_6_gram103
private theorem box19941_6_gram101_checked : box19941_6_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram101_run box19941_6_gram101_left_eq box19941_6_gram101_right_eq box19941_6_gram102_checked box19941_6_gram103_checked

def box19941_6_gram97 : Tree 12 := .split 1 0x87b3 4 11 (158017747898744) box19941_6_gram98 box19941_6_gram101
private theorem box19941_6_gram97_checked : box19941_6_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram95_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram97_run box19941_6_gram97_left_eq box19941_6_gram97_right_eq box19941_6_gram98_checked box19941_6_gram101_checked

def box19941_6_gram95 : Tree 12 := .split 1 0x54b1 3 11 (-158017747898744) box19941_6_gram96 box19941_6_gram97
private theorem box19941_6_gram95_checked : box19941_6_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram95_run box19941_6_gram95_left_eq box19941_6_gram95_right_eq box19941_6_gram96_checked box19941_6_gram97_checked

private def box19941_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram94_right.bind (run row19941Orientation.signs 5 0x74bab74174bab051b731))).map Grid.toRows)
private def box19941_6_gram106_run0 : Option (Grid 12) := box19941_6_gram106_run0Rows.map Grid.ofRows
private theorem box19941_6_gram106_run0_eq : (box19941_6_gram94_right.bind (run row19941Orientation.signs 5 0x74bab74174bab051b731)) = box19941_6_gram106_run0 := by decide +kernel

private theorem box19941_6_gram106_run : box19941_6_gram94_right.bind (run row19941Orientation.signs 5 0x74bab74174bab051b731) = box19941_6_gram106_run0 :=
  box19941_6_gram106_run0_eq

private def box19941_6_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram106_run0 0 0 3 11 (-158017747898744) false).map Grid.toRows)
private def box19941_6_gram106_left : Option (Grid 12) := box19941_6_gram106_leftRows.map Grid.ofRows
private theorem box19941_6_gram106_left_eq : splitChild? row19941Orientation.signs box19941_6_gram106_run0 0 0 3 11 (-158017747898744) false = box19941_6_gram106_left := by decide +kernel

private def box19941_6_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram106_run0 0 0 3 11 (-158017747898744) true).map Grid.toRows)
private def box19941_6_gram106_right : Option (Grid 12) := box19941_6_gram106_rightRows.map Grid.ofRows
private theorem box19941_6_gram106_right_eq : splitChild? row19941Orientation.signs box19941_6_gram106_run0 0 0 3 11 (-158017747898744) true = box19941_6_gram106_right := by decide +kernel

private def box19941_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram106_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram107_run0 : Option (Grid 12) := box19941_6_gram107_run0Rows.map Grid.ofRows
private theorem box19941_6_gram107_run0_eq : (box19941_6_gram106_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram107_run0 := by decide +kernel

private theorem box19941_6_gram107_run : box19941_6_gram106_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram107_run0 :=
  box19941_6_gram107_run0_eq

def box19941_6_gram107 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram107_checked : box19941_6_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram107_run (by decide +kernel)

private def box19941_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram106_right.bind (run row19941Orientation.signs 11 0xb073708484b0b073708484b0b073708484b087b381b3))).map Grid.toRows)
private def box19941_6_gram108_run0 : Option (Grid 12) := box19941_6_gram108_run0Rows.map Grid.ofRows
private theorem box19941_6_gram108_run0_eq : (box19941_6_gram106_right.bind (run row19941Orientation.signs 11 0xb073708484b0b073708484b0b073708484b087b381b3)) = box19941_6_gram108_run0 := by decide +kernel

private theorem box19941_6_gram108_run : box19941_6_gram106_right.bind (run row19941Orientation.signs 11 0xb073708484b0b073708484b0b073708484b087b381b3) = box19941_6_gram108_run0 :=
  box19941_6_gram108_run0_eq

private def box19941_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram108_run0 0 0 4 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram108_left : Option (Grid 12) := box19941_6_gram108_leftRows.map Grid.ofRows
private theorem box19941_6_gram108_left_eq : splitChild? row19941Orientation.signs box19941_6_gram108_run0 0 0 4 11 (158017747898744) false = box19941_6_gram108_left := by decide +kernel

private def box19941_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram108_run0 0 0 4 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram108_right : Option (Grid 12) := box19941_6_gram108_rightRows.map Grid.ofRows
private theorem box19941_6_gram108_right_eq : splitChild? row19941Orientation.signs box19941_6_gram108_run0 0 0 4 11 (158017747898744) true = box19941_6_gram108_right := by decide +kernel

private def box19941_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram108_left.bind (run row19941Orientation.signs 8 0xb17474b1b471b74174ba71baa1b4b741))).map Grid.toRows)
private def box19941_6_gram109_run0 : Option (Grid 12) := box19941_6_gram109_run0Rows.map Grid.ofRows
private theorem box19941_6_gram109_run0_eq : (box19941_6_gram108_left.bind (run row19941Orientation.signs 8 0xb17474b1b471b74174ba71baa1b4b741)) = box19941_6_gram109_run0 := by decide +kernel

private theorem box19941_6_gram109_run : box19941_6_gram108_left.bind (run row19941Orientation.signs 8 0xb17474b1b471b74174ba71baa1b4b741) = box19941_6_gram109_run0 :=
  box19941_6_gram109_run0_eq

def box19941_6_gram109 : Tree 12 := .close 8 0xb17474b1b471b74174ba71baa1b4b741
private theorem box19941_6_gram109_checked : box19941_6_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram109_run (by decide +kernel)

private def box19941_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram108_right.bind (run row19941Orientation.signs 6 0x71baa1b4b7a4b783874184b0))).map Grid.toRows)
private def box19941_6_gram110_run0 : Option (Grid 12) := box19941_6_gram110_run0Rows.map Grid.ofRows
private theorem box19941_6_gram110_run0_eq : (box19941_6_gram108_right.bind (run row19941Orientation.signs 6 0x71baa1b4b7a4b783874184b0)) = box19941_6_gram110_run0 := by decide +kernel

private theorem box19941_6_gram110_run : box19941_6_gram108_right.bind (run row19941Orientation.signs 6 0x71baa1b4b7a4b783874184b0) = box19941_6_gram110_run0 :=
  box19941_6_gram110_run0_eq

def box19941_6_gram110 : Tree 12 := .close 6 0x71baa1b4b7a4b783874184b0
private theorem box19941_6_gram110_checked : box19941_6_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram110_run (by decide +kernel)

def box19941_6_gram108 : Tree 12 := .split 11 0xb073708484b0b073708484b0b073708484b087b381b3 4 11 (158017747898744) box19941_6_gram109 box19941_6_gram110
private theorem box19941_6_gram108_checked : box19941_6_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram106_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram108_run box19941_6_gram108_left_eq box19941_6_gram108_right_eq box19941_6_gram109_checked box19941_6_gram110_checked

def box19941_6_gram106 : Tree 12 := .split 5 0x74bab74174bab051b731 3 11 (-158017747898744) box19941_6_gram107 box19941_6_gram108
private theorem box19941_6_gram106_checked : box19941_6_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram94_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram106_run box19941_6_gram106_left_eq box19941_6_gram106_right_eq box19941_6_gram107_checked box19941_6_gram108_checked

def box19941_6_gram94 : Tree 12 := .split 0 0x0 1 11 (63891426070676) box19941_6_gram95 box19941_6_gram106
theorem box19941_6_gram94_checked : box19941_6_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram94_run box19941_6_gram94_left_eq box19941_6_gram94_right_eq box19941_6_gram95_checked box19941_6_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
