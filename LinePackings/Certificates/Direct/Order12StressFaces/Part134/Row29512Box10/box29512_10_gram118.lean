module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

/-! # Gram checks for row 29512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_10_gram118_run : box29512_10_gram48_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram48_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram48_right

private def box29512_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram48_right 0 0 0 8 (163038303686166) false).map Grid.toRows)
private def box29512_10_gram118_left : Option (Grid 12) := box29512_10_gram118_leftRows.map Grid.ofRows
private theorem box29512_10_gram118_left_eq : splitChild? row29512Orientation.signs box29512_10_gram48_right 0 0 0 8 (163038303686166) false = box29512_10_gram118_left := by decide +kernel

private def box29512_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram48_right 0 0 0 8 (163038303686166) true).map Grid.toRows)
private def box29512_10_gram118_right : Option (Grid 12) := box29512_10_gram118_rightRows.map Grid.ofRows
private theorem box29512_10_gram118_right_eq : splitChild? row29512Orientation.signs box29512_10_gram48_right 0 0 0 8 (163038303686166) true = box29512_10_gram118_right := by decide +kernel

private def box29512_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram118_left.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280))).map Grid.toRows)
private def box29512_10_gram119_run0 : Option (Grid 12) := box29512_10_gram119_run0Rows.map Grid.ofRows
private theorem box29512_10_gram119_run0_eq : (box29512_10_gram118_left.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280)) = box29512_10_gram119_run0 := by decide +kernel

private theorem box29512_10_gram119_run : box29512_10_gram118_left.bind (run row29512Orientation.signs 5 0x87a4a740a082a2844280) = box29512_10_gram119_run0 :=
  box29512_10_gram119_run0_eq

private def box29512_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram119_run0 0 0 4 8 (-47753467049622) false).map Grid.toRows)
private def box29512_10_gram119_left : Option (Grid 12) := box29512_10_gram119_leftRows.map Grid.ofRows
private theorem box29512_10_gram119_left_eq : splitChild? row29512Orientation.signs box29512_10_gram119_run0 0 0 4 8 (-47753467049622) false = box29512_10_gram119_left := by decide +kernel

private def box29512_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram119_run0 0 0 4 8 (-47753467049622) true).map Grid.toRows)
private def box29512_10_gram119_right : Option (Grid 12) := box29512_10_gram119_rightRows.map Grid.ofRows
private theorem box29512_10_gram119_right_eq : splitChild? row29512Orientation.signs box29512_10_gram119_run0 0 0 4 8 (-47753467049622) true = box29512_10_gram119_right := by decide +kernel

private def box29512_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram119_left.bind (run row29512Orientation.signs 2 0x80728740))).map Grid.toRows)
private def box29512_10_gram120_run0 : Option (Grid 12) := box29512_10_gram120_run0Rows.map Grid.ofRows
private theorem box29512_10_gram120_run0_eq : (box29512_10_gram119_left.bind (run row29512Orientation.signs 2 0x80728740)) = box29512_10_gram120_run0 := by decide +kernel

private theorem box29512_10_gram120_run : box29512_10_gram119_left.bind (run row29512Orientation.signs 2 0x80728740) = box29512_10_gram120_run0 :=
  box29512_10_gram120_run0_eq

def box29512_10_gram120 : Tree 12 := .close 2 0x80728740
private theorem box29512_10_gram120_checked : box29512_10_gram120.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram119_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram120_run (by decide +kernel)

private def box29512_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram119_right.bind (run row29512Orientation.signs 2 0x84708740))).map Grid.toRows)
private def box29512_10_gram121_run0 : Option (Grid 12) := box29512_10_gram121_run0Rows.map Grid.ofRows
private theorem box29512_10_gram121_run0_eq : (box29512_10_gram119_right.bind (run row29512Orientation.signs 2 0x84708740)) = box29512_10_gram121_run0 := by decide +kernel

private theorem box29512_10_gram121_run : box29512_10_gram119_right.bind (run row29512Orientation.signs 2 0x84708740) = box29512_10_gram121_run0 :=
  box29512_10_gram121_run0_eq

def box29512_10_gram121 : Tree 12 := .close 2 0x84708740
private theorem box29512_10_gram121_checked : box29512_10_gram121.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram119_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram121_run (by decide +kernel)

def box29512_10_gram119 : Tree 12 := .split 5 0x87a4a740a082a2844280 4 8 (-47753467049622) box29512_10_gram120 box29512_10_gram121
private theorem box29512_10_gram119_checked : box29512_10_gram119.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram119_run box29512_10_gram119_left_eq box29512_10_gram119_right_eq box29512_10_gram120_checked box29512_10_gram121_checked

private theorem box29512_10_gram122_run : box29512_10_gram118_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram118_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram118_right

private def box29512_10_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram118_right 0 0 4 8 (-47336463770566) false).map Grid.toRows)
private def box29512_10_gram122_left : Option (Grid 12) := box29512_10_gram122_leftRows.map Grid.ofRows
private theorem box29512_10_gram122_left_eq : splitChild? row29512Orientation.signs box29512_10_gram118_right 0 0 4 8 (-47336463770566) false = box29512_10_gram122_left := by decide +kernel

private def box29512_10_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram118_right 0 0 4 8 (-47336463770566) true).map Grid.toRows)
private def box29512_10_gram122_right : Option (Grid 12) := box29512_10_gram122_rightRows.map Grid.ofRows
private theorem box29512_10_gram122_right_eq : splitChild? row29512Orientation.signs box29512_10_gram118_right 0 0 4 8 (-47336463770566) true = box29512_10_gram122_right := by decide +kernel

private theorem box29512_10_gram123_run : box29512_10_gram122_left.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram122_left :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram122_left

private def box29512_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram122_left 0 0 0 8 (185444990900470) false).map Grid.toRows)
private def box29512_10_gram123_left : Option (Grid 12) := box29512_10_gram123_leftRows.map Grid.ofRows
private theorem box29512_10_gram123_left_eq : splitChild? row29512Orientation.signs box29512_10_gram122_left 0 0 0 8 (185444990900470) false = box29512_10_gram123_left := by decide +kernel

private def box29512_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram122_left 0 0 0 8 (185444990900470) true).map Grid.toRows)
private def box29512_10_gram123_right : Option (Grid 12) := box29512_10_gram123_rightRows.map Grid.ofRows
private theorem box29512_10_gram123_right_eq : splitChild? row29512Orientation.signs box29512_10_gram122_left 0 0 0 8 (185444990900470) true = box29512_10_gram123_right := by decide +kernel

private def box29512_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram123_left.bind (run row29512Orientation.signs 32 0x876176b996b797b69681768196b761a597817681a651a14081a4a04161a5a165a1876187a7847184a0847682a0828740a284a253873142803280834081408130))).map Grid.toRows)
private def box29512_10_gram124_run0 : Option (Grid 12) := box29512_10_gram124_run0Rows.map Grid.ofRows
private theorem box29512_10_gram124_run0_eq : (box29512_10_gram123_left.bind (run row29512Orientation.signs 32 0x876176b996b797b69681768196b761a597817681a651a14081a4a04161a5a165a1876187a7847184a0847682a0828740a284a253873142803280834081408130)) = box29512_10_gram124_run0 := by decide +kernel

private theorem box29512_10_gram124_run : box29512_10_gram123_left.bind (run row29512Orientation.signs 32 0x876176b996b797b69681768196b761a597817681a651a14081a4a04161a5a165a1876187a7847184a0847682a0828740a284a253873142803280834081408130) = box29512_10_gram124_run0 :=
  box29512_10_gram124_run0_eq

def box29512_10_gram124 : Tree 12 := .close 32 0x876176b996b797b69681768196b761a597817681a651a14081a4a04161a5a165a1876187a7847184a0847682a0828740a284a253873142803280834081408130
private theorem box29512_10_gram124_checked : box29512_10_gram124.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram123_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram124_run (by decide +kernel)

private def box29512_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram123_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_10_gram125_run0 : Option (Grid 12) := box29512_10_gram125_run0Rows.map Grid.ofRows
private theorem box29512_10_gram125_run0_eq : (box29512_10_gram123_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_10_gram125_run0 := by decide +kernel

private theorem box29512_10_gram125_run : box29512_10_gram123_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_10_gram125_run0 :=
  box29512_10_gram125_run0_eq

private def box29512_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram125_run0 0 0 4 8 (-58801836223724) false).map Grid.toRows)
private def box29512_10_gram125_left : Option (Grid 12) := box29512_10_gram125_leftRows.map Grid.ofRows
private theorem box29512_10_gram125_left_eq : splitChild? row29512Orientation.signs box29512_10_gram125_run0 0 0 4 8 (-58801836223724) false = box29512_10_gram125_left := by decide +kernel

private def box29512_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram125_run0 0 0 4 8 (-58801836223724) true).map Grid.toRows)
private def box29512_10_gram125_right : Option (Grid 12) := box29512_10_gram125_rightRows.map Grid.ofRows
private theorem box29512_10_gram125_right_eq : splitChild? row29512Orientation.signs box29512_10_gram125_run0 0 0 4 8 (-58801836223724) true = box29512_10_gram125_right := by decide +kernel

private def box29512_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram125_left.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b7648796817681648161a5a18497816487a1876187a685a784718476818740874242808140))).map Grid.toRows)
private def box29512_10_gram126_run0 : Option (Grid 12) := box29512_10_gram126_run0Rows.map Grid.ofRows
private theorem box29512_10_gram126_run0_eq : (box29512_10_gram125_left.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b7648796817681648161a5a18497816487a1876187a685a784718476818740874242808140)) = box29512_10_gram126_run0 := by decide +kernel

private def box29512_10_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram126_run0.bind (run row29512Orientation.signs 3 0x96b797b696b7))).map Grid.toRows)
private def box29512_10_gram126_run32 : Option (Grid 12) := box29512_10_gram126_run32Rows.map Grid.ofRows
private theorem box29512_10_gram126_run32_eq : (box29512_10_gram126_run0.bind (run row29512Orientation.signs 3 0x96b797b696b7)) = box29512_10_gram126_run32 := by decide +kernel

private theorem box29512_10_gram126_run : box29512_10_gram125_left.bind (run row29512Orientation.signs 35 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b7648796817681648161a5a18497816487a1876187a685a784718476818740874242808140) = box29512_10_gram126_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b7648796817681648161a5a18497816487a1876187a685a784718476818740874242808140 box29512_10_gram126_run0_eq (box29512_10_gram126_run32_eq)

private def box29512_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram126_run32 0 0 0 8 (196648334507622) false).map Grid.toRows)
private def box29512_10_gram126_left : Option (Grid 12) := box29512_10_gram126_leftRows.map Grid.ofRows
private theorem box29512_10_gram126_left_eq : splitChild? row29512Orientation.signs box29512_10_gram126_run32 0 0 0 8 (196648334507622) false = box29512_10_gram126_left := by decide +kernel

private def box29512_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram126_run32 0 0 0 8 (196648334507622) true).map Grid.toRows)
private def box29512_10_gram126_right : Option (Grid 12) := box29512_10_gram126_rightRows.map Grid.ofRows
private theorem box29512_10_gram126_right_eq : splitChild? row29512Orientation.signs box29512_10_gram126_run32 0 0 0 8 (196648334507622) true = box29512_10_gram126_right := by decide +kernel

private def box29512_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram126_left.bind (run row29512Orientation.signs 11 0x876176b996b797b661a57684a1849781968187408140))).map Grid.toRows)
private def box29512_10_gram127_run0 : Option (Grid 12) := box29512_10_gram127_run0Rows.map Grid.ofRows
private theorem box29512_10_gram127_run0_eq : (box29512_10_gram126_left.bind (run row29512Orientation.signs 11 0x876176b996b797b661a57684a1849781968187408140)) = box29512_10_gram127_run0 := by decide +kernel

private theorem box29512_10_gram127_run : box29512_10_gram126_left.bind (run row29512Orientation.signs 11 0x876176b996b797b661a57684a1849781968187408140) = box29512_10_gram127_run0 :=
  box29512_10_gram127_run0_eq

def box29512_10_gram127 : Tree 12 := .close 11 0x876176b996b797b661a57684a1849781968187408140
private theorem box29512_10_gram127_checked : box29512_10_gram127.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram126_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram127_run (by decide +kernel)

private def box29512_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram126_right.bind (run row29512Orientation.signs 17 0x8764647264818671876176b996b797b661a57684a184718497819681648142808140))).map Grid.toRows)
private def box29512_10_gram128_run0 : Option (Grid 12) := box29512_10_gram128_run0Rows.map Grid.ofRows
private theorem box29512_10_gram128_run0_eq : (box29512_10_gram126_right.bind (run row29512Orientation.signs 17 0x8764647264818671876176b996b797b661a57684a184718497819681648142808140)) = box29512_10_gram128_run0 := by decide +kernel

private theorem box29512_10_gram128_run : box29512_10_gram126_right.bind (run row29512Orientation.signs 17 0x8764647264818671876176b996b797b661a57684a184718497819681648142808140) = box29512_10_gram128_run0 :=
  box29512_10_gram128_run0_eq

def box29512_10_gram128 : Tree 12 := .close 17 0x8764647264818671876176b996b797b661a57684a184718497819681648142808140
private theorem box29512_10_gram128_checked : box29512_10_gram128.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram126_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram128_run (by decide +kernel)

def box29512_10_gram126 : Tree 12 := .split 35 0x96b797b696b797b696b797b696b797b696b797b696b797b696b797b67684618496b7648796817681648161a5a18497816487a1876187a685a784718476818740874242808140 0 8 (196648334507622) box29512_10_gram127 box29512_10_gram128
private theorem box29512_10_gram126_checked : box29512_10_gram126.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram125_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram126_run box29512_10_gram126_left_eq box29512_10_gram126_right_eq box29512_10_gram127_checked box29512_10_gram128_checked

private def box29512_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram125_right.bind (run row29512Orientation.signs 32 0x8761874076b996b7618797b67684718470629781874076b996b7648797b6706276b996b797b6608476b996b797b696b797b67684648196b764879681768161a5a165a1849781a1876187a784718476828740873183408140))).map Grid.toRows)
private def box29512_10_gram129_run0 : Option (Grid 12) := box29512_10_gram129_run0Rows.map Grid.ofRows
private theorem box29512_10_gram129_run0_eq : (box29512_10_gram125_right.bind (run row29512Orientation.signs 32 0x8761874076b996b7618797b67684718470629781874076b996b7648797b6706276b996b797b6608476b996b797b696b797b67684648196b764879681768161a5a165a1849781a1876187a784718476828740873183408140)) = box29512_10_gram129_run0 := by decide +kernel

private def box29512_10_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram129_run0.bind (run row29512Orientation.signs 12 0x8761874076b996b7618797b67684718470629781874076b9))).map Grid.toRows)
private def box29512_10_gram129_run32 : Option (Grid 12) := box29512_10_gram129_run32Rows.map Grid.ofRows
private theorem box29512_10_gram129_run32_eq : (box29512_10_gram129_run0.bind (run row29512Orientation.signs 12 0x8761874076b996b7618797b67684718470629781874076b9)) = box29512_10_gram129_run32 := by decide +kernel

private theorem box29512_10_gram129_run : box29512_10_gram125_right.bind (run row29512Orientation.signs 44 0x8761874076b996b7618797b67684718470629781874076b996b7648797b6706276b996b797b6608476b996b797b696b797b67684648196b764879681768161a5a165a1849781a1876187a784718476828740873183408140) = box29512_10_gram129_run32 :=
  run_from_eq row29512Orientation.signs 32 12 0x8761874076b996b7618797b67684718470629781874076b996b7648797b6706276b996b797b6608476b996b797b696b797b67684648196b764879681768161a5a165a1849781a1876187a784718476828740873183408140 box29512_10_gram129_run0_eq (box29512_10_gram129_run32_eq)

def box29512_10_gram129 : Tree 12 := .close 44 0x8761874076b996b7618797b67684718470629781874076b996b7648797b6706276b996b797b6608476b996b797b696b797b67684648196b764879681768161a5a165a1849781a1876187a784718476828740873183408140
private theorem box29512_10_gram129_checked : box29512_10_gram129.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram125_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram129_run (by decide +kernel)

def box29512_10_gram125 : Tree 12 := .split 2 0x81308320 4 8 (-58801836223724) box29512_10_gram126 box29512_10_gram129
private theorem box29512_10_gram125_checked : box29512_10_gram125.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram123_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram125_run box29512_10_gram125_left_eq box29512_10_gram125_right_eq box29512_10_gram126_checked box29512_10_gram129_checked

def box29512_10_gram123 : Tree 12 := .split 0 0x0 0 8 (185444990900470) box29512_10_gram124 box29512_10_gram125
private theorem box29512_10_gram123_checked : box29512_10_gram123.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram122_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram123_run box29512_10_gram123_left_eq box29512_10_gram123_right_eq box29512_10_gram124_checked box29512_10_gram125_checked

private def box29512_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram122_right.bind (run row29512Orientation.signs 1 0x64a8))).map Grid.toRows)
private def box29512_10_gram130_run0 : Option (Grid 12) := box29512_10_gram130_run0Rows.map Grid.ofRows
private theorem box29512_10_gram130_run0_eq : (box29512_10_gram122_right.bind (run row29512Orientation.signs 1 0x64a8)) = box29512_10_gram130_run0 := by decide +kernel

private theorem box29512_10_gram130_run : box29512_10_gram122_right.bind (run row29512Orientation.signs 1 0x64a8) = box29512_10_gram130_run0 :=
  box29512_10_gram130_run0_eq

private def box29512_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram130_run0 0 0 0 8 (185444990900470) false).map Grid.toRows)
private def box29512_10_gram130_left : Option (Grid 12) := box29512_10_gram130_leftRows.map Grid.ofRows
private theorem box29512_10_gram130_left_eq : splitChild? row29512Orientation.signs box29512_10_gram130_run0 0 0 0 8 (185444990900470) false = box29512_10_gram130_left := by decide +kernel

private def box29512_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram130_run0 0 0 0 8 (185444990900470) true).map Grid.toRows)
private def box29512_10_gram130_right : Option (Grid 12) := box29512_10_gram130_rightRows.map Grid.ofRows
private theorem box29512_10_gram130_right_eq : splitChild? row29512Orientation.signs box29512_10_gram130_run0 0 0 0 8 (185444990900470) true = box29512_10_gram130_right := by decide +kernel

private def box29512_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram130_left.bind (run row29512Orientation.signs 4 0x8072874087424280))).map Grid.toRows)
private def box29512_10_gram131_run0 : Option (Grid 12) := box29512_10_gram131_run0Rows.map Grid.ofRows
private theorem box29512_10_gram131_run0_eq : (box29512_10_gram130_left.bind (run row29512Orientation.signs 4 0x8072874087424280)) = box29512_10_gram131_run0 := by decide +kernel

private theorem box29512_10_gram131_run : box29512_10_gram130_left.bind (run row29512Orientation.signs 4 0x8072874087424280) = box29512_10_gram131_run0 :=
  box29512_10_gram131_run0_eq

def box29512_10_gram131 : Tree 12 := .close 4 0x8072874087424280
private theorem box29512_10_gram131_checked : box29512_10_gram131.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram131_run (by decide +kernel)

private def box29512_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram130_right.bind (run row29512Orientation.signs 30 0x54a3a653a082b06263406310a284a3749473a25360729781328073406487a78471846184708460848374768275828740648287424280814081308320))).map Grid.toRows)
private def box29512_10_gram132_run0 : Option (Grid 12) := box29512_10_gram132_run0Rows.map Grid.ofRows
private theorem box29512_10_gram132_run0_eq : (box29512_10_gram130_right.bind (run row29512Orientation.signs 30 0x54a3a653a082b06263406310a284a3749473a25360729781328073406487a78471846184708460848374768275828740648287424280814081308320)) = box29512_10_gram132_run0 := by decide +kernel

private theorem box29512_10_gram132_run : box29512_10_gram130_right.bind (run row29512Orientation.signs 30 0x54a3a653a082b06263406310a284a3749473a25360729781328073406487a78471846184708460848374768275828740648287424280814081308320) = box29512_10_gram132_run0 :=
  box29512_10_gram132_run0_eq

private def box29512_10_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram132_run0 0 0 4 8 (-35871091317408) false).map Grid.toRows)
private def box29512_10_gram132_left : Option (Grid 12) := box29512_10_gram132_leftRows.map Grid.ofRows
private theorem box29512_10_gram132_left_eq : splitChild? row29512Orientation.signs box29512_10_gram132_run0 0 0 4 8 (-35871091317408) false = box29512_10_gram132_left := by decide +kernel

private def box29512_10_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram132_run0 0 0 4 8 (-35871091317408) true).map Grid.toRows)
private def box29512_10_gram132_right : Option (Grid 12) := box29512_10_gram132_rightRows.map Grid.ofRows
private theorem box29512_10_gram132_right_eq : splitChild? row29512Orientation.signs box29512_10_gram132_run0 0 0 4 8 (-35871091317408) true = box29512_10_gram132_right := by decide +kernel

private def box29512_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram132_left.bind (run row29512Orientation.signs 32 0x903191b7b1659143978194819071b570b586b094b864947391439043b072978194815071854150417521b470b276b0947684b084b86475a354a352a391439481648190713280b47021702140648761a5b094a284a184a374837450a3947391439781907142707340a140a1307620b497a78471846184b084a0847084947390439781948164818140))).map Grid.toRows)
private def box29512_10_gram133_run0 : Option (Grid 12) := box29512_10_gram133_run0Rows.map Grid.ofRows
private theorem box29512_10_gram133_run0_eq : (box29512_10_gram132_left.bind (run row29512Orientation.signs 32 0x903191b7b1659143978194819071b570b586b094b864947391439043b072978194815071854150417521b470b276b0947684b084b86475a354a352a391439481648190713280b47021702140648761a5b094a284a184a374837450a3947391439781907142707340a140a1307620b497a78471846184b084a0847084947390439781948164818140)) = box29512_10_gram133_run0 := by decide +kernel

private def box29512_10_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram133_run0.bind (run row29512Orientation.signs 32 0x903191b7b1659143978194819071b570b586b094b864947391439043b072978194815071854150417521b470b276b0947684b084b86475a354a352a391439481648190713280b470))).map Grid.toRows)
private def box29512_10_gram133_run32 : Option (Grid 12) := box29512_10_gram133_run32Rows.map Grid.ofRows
private theorem box29512_10_gram133_run32_eq : (box29512_10_gram133_run0.bind (run row29512Orientation.signs 32 0x903191b7b1659143978194819071b570b586b094b864947391439043b072978194815071854150417521b470b276b0947684b084b86475a354a352a391439481648190713280b470)) = box29512_10_gram133_run32 := by decide +kernel

private def box29512_10_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram133_run32.bind (run row29512Orientation.signs 4 0x903191b7b1659143))).map Grid.toRows)
private def box29512_10_gram133_run64 : Option (Grid 12) := box29512_10_gram133_run64Rows.map Grid.ofRows
private theorem box29512_10_gram133_run64_eq : (box29512_10_gram133_run32.bind (run row29512Orientation.signs 4 0x903191b7b1659143)) = box29512_10_gram133_run64 := by decide +kernel

private theorem box29512_10_gram133_run : box29512_10_gram132_left.bind (run row29512Orientation.signs 68 0x903191b7b1659143978194819071b570b586b094b864947391439043b072978194815071854150417521b470b276b0947684b084b86475a354a352a391439481648190713280b47021702140648761a5b094a284a184a374837450a3947391439781907142707340a140a1307620b497a78471846184b084a0847084947390439781948164818140) = box29512_10_gram133_run64 :=
  run_from_eq row29512Orientation.signs 32 36 0x903191b7b1659143978194819071b570b586b094b864947391439043b072978194815071854150417521b470b276b0947684b084b86475a354a352a391439481648190713280b47021702140648761a5b094a284a184a374837450a3947391439781907142707340a140a1307620b497a78471846184b084a0847084947390439781948164818140 box29512_10_gram133_run0_eq (run_from_eq row29512Orientation.signs 32 4 0x903191b7b1659143978194819071b570b586b094b864947391439043b072978194815071854150417521b470b276b0947684b084b86475a354a352a391439481648190713280b470 box29512_10_gram133_run32_eq (box29512_10_gram133_run64_eq))

def box29512_10_gram133 : Tree 12 := .close 68 0x903191b7b1659143978194819071b570b586b094b864947391439043b072978194815071854150417521b470b276b0947684b084b86475a354a352a391439481648190713280b47021702140648761a5b094a284a184a374837450a3947391439781907142707340a140a1307620b497a78471846184b084a0847084947390439781948164818140
private theorem box29512_10_gram133_checked : box29512_10_gram133.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram132_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram133_run (by decide +kernel)

private def box29512_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram132_right.bind (run row29512Orientation.signs 32 0x9031913091b790b797b6b165b0949684b064b573947390436482b07260726152978194815371527175214270217073408140762075a864a852a896b7b497b397a28785a6b276a7847184218470848074914376827582867297819481854187408140))).map Grid.toRows)
private def box29512_10_gram134_run0 : Option (Grid 12) := box29512_10_gram134_run0Rows.map Grid.ofRows
private theorem box29512_10_gram134_run0_eq : (box29512_10_gram132_right.bind (run row29512Orientation.signs 32 0x9031913091b790b797b6b165b0949684b064b573947390436482b07260726152978194815371527175214270217073408140762075a864a852a896b7b497b397a28785a6b276a7847184218470848074914376827582867297819481854187408140)) = box29512_10_gram134_run0 := by decide +kernel

private def box29512_10_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram134_run0.bind (run row29512Orientation.signs 17 0x9031913091b790b797b6b165b0949684b064b573947390436482b072607261529781))).map Grid.toRows)
private def box29512_10_gram134_run32 : Option (Grid 12) := box29512_10_gram134_run32Rows.map Grid.ofRows
private theorem box29512_10_gram134_run32_eq : (box29512_10_gram134_run0.bind (run row29512Orientation.signs 17 0x9031913091b790b797b6b165b0949684b064b573947390436482b072607261529781)) = box29512_10_gram134_run32 := by decide +kernel

private theorem box29512_10_gram134_run : box29512_10_gram132_right.bind (run row29512Orientation.signs 49 0x9031913091b790b797b6b165b0949684b064b573947390436482b07260726152978194815371527175214270217073408140762075a864a852a896b7b497b397a28785a6b276a7847184218470848074914376827582867297819481854187408140) = box29512_10_gram134_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0x9031913091b790b797b6b165b0949684b064b573947390436482b07260726152978194815371527175214270217073408140762075a864a852a896b7b497b397a28785a6b276a7847184218470848074914376827582867297819481854187408140 box29512_10_gram134_run0_eq (box29512_10_gram134_run32_eq)

def box29512_10_gram134 : Tree 12 := .close 49 0x9031913091b790b797b6b165b0949684b064b573947390436482b07260726152978194815371527175214270217073408140762075a864a852a896b7b497b397a28785a6b276a7847184218470848074914376827582867297819481854187408140
private theorem box29512_10_gram134_checked : box29512_10_gram134.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram132_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram134_run (by decide +kernel)

def box29512_10_gram132 : Tree 12 := .split 30 0x54a3a653a082b06263406310a284a3749473a25360729781328073406487a78471846184708460848374768275828740648287424280814081308320 4 8 (-35871091317408) box29512_10_gram133 box29512_10_gram134
private theorem box29512_10_gram132_checked : box29512_10_gram132.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram130_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram132_run box29512_10_gram132_left_eq box29512_10_gram132_right_eq box29512_10_gram133_checked box29512_10_gram134_checked

def box29512_10_gram130 : Tree 12 := .split 1 0x64a8 0 8 (185444990900470) box29512_10_gram131 box29512_10_gram132
private theorem box29512_10_gram130_checked : box29512_10_gram130.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram122_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram130_run box29512_10_gram130_left_eq box29512_10_gram130_right_eq box29512_10_gram131_checked box29512_10_gram132_checked

def box29512_10_gram122 : Tree 12 := .split 0 0x0 4 8 (-47336463770566) box29512_10_gram123 box29512_10_gram130
private theorem box29512_10_gram122_checked : box29512_10_gram122.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram122_run box29512_10_gram122_left_eq box29512_10_gram122_right_eq box29512_10_gram123_checked box29512_10_gram130_checked

def box29512_10_gram118 : Tree 12 := .split 0 0x0 0 8 (163038303686166) box29512_10_gram119 box29512_10_gram122
theorem box29512_10_gram118_checked : box29512_10_gram118.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram118_run box29512_10_gram118_left_eq box29512_10_gram118_right_eq box29512_10_gram119_checked box29512_10_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
