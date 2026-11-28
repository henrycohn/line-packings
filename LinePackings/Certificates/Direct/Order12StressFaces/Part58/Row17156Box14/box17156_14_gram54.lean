module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

/-! # Gram checks for row 17156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_14_gram54_run : box17156_14_gram0_right.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram0_right :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram0_right

private def box17156_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram0_right 0 0 1 2 (82542570343543) false).map Grid.toRows)
private def box17156_14_gram54_left : Option (Grid 12) := box17156_14_gram54_leftRows.map Grid.ofRows
private theorem box17156_14_gram54_left_eq : splitChild? row17156Orientation.signs box17156_14_gram0_right 0 0 1 2 (82542570343543) false = box17156_14_gram54_left := by decide +kernel

private def box17156_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram0_right 0 0 1 2 (82542570343543) true).map Grid.toRows)
private def box17156_14_gram54_right : Option (Grid 12) := box17156_14_gram54_rightRows.map Grid.ofRows
private theorem box17156_14_gram54_right_eq : splitChild? row17156Orientation.signs box17156_14_gram0_right 0 0 1 2 (82542570343543) true = box17156_14_gram54_right := by decide +kernel

private def box17156_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram54_left.bind (run row17156Orientation.signs 2 0x43104021))).map Grid.toRows)
private def box17156_14_gram55_run0 : Option (Grid 12) := box17156_14_gram55_run0Rows.map Grid.ofRows
private theorem box17156_14_gram55_run0_eq : (box17156_14_gram54_left.bind (run row17156Orientation.signs 2 0x43104021)) = box17156_14_gram55_run0 := by decide +kernel

private theorem box17156_14_gram55_run : box17156_14_gram54_left.bind (run row17156Orientation.signs 2 0x43104021) = box17156_14_gram55_run0 :=
  box17156_14_gram55_run0_eq

private def box17156_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram55_run0 0 0 1 6 (-76870494558632) false).map Grid.toRows)
private def box17156_14_gram55_left : Option (Grid 12) := box17156_14_gram55_leftRows.map Grid.ofRows
private theorem box17156_14_gram55_left_eq : splitChild? row17156Orientation.signs box17156_14_gram55_run0 0 0 1 6 (-76870494558632) false = box17156_14_gram55_left := by decide +kernel

private def box17156_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram55_run0 0 0 1 6 (-76870494558632) true).map Grid.toRows)
private def box17156_14_gram55_right : Option (Grid 12) := box17156_14_gram55_rightRows.map Grid.ofRows
private theorem box17156_14_gram55_right_eq : splitChild? row17156Orientation.signs box17156_14_gram55_run0 0 0 1 6 (-76870494558632) true = box17156_14_gram55_right := by decide +kernel

private theorem box17156_14_gram56_run : box17156_14_gram55_left.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram55_left :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram55_left

private def box17156_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram55_left 0 0 1 2 (55660466301126) false).map Grid.toRows)
private def box17156_14_gram56_left : Option (Grid 12) := box17156_14_gram56_leftRows.map Grid.ofRows
private theorem box17156_14_gram56_left_eq : splitChild? row17156Orientation.signs box17156_14_gram55_left 0 0 1 2 (55660466301126) false = box17156_14_gram56_left := by decide +kernel

private def box17156_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram55_left 0 0 1 2 (55660466301126) true).map Grid.toRows)
private def box17156_14_gram56_right : Option (Grid 12) := box17156_14_gram56_rightRows.map Grid.ofRows
private theorem box17156_14_gram56_right_eq : splitChild? row17156Orientation.signs box17156_14_gram55_left 0 0 1 2 (55660466301126) true = box17156_14_gram56_right := by decide +kernel

private def box17156_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram56_left.bind (run row17156Orientation.signs 3 0x634143213210))).map Grid.toRows)
private def box17156_14_gram57_run0 : Option (Grid 12) := box17156_14_gram57_run0Rows.map Grid.ofRows
private theorem box17156_14_gram57_run0_eq : (box17156_14_gram56_left.bind (run row17156Orientation.signs 3 0x634143213210)) = box17156_14_gram57_run0 := by decide +kernel

private theorem box17156_14_gram57_run : box17156_14_gram56_left.bind (run row17156Orientation.signs 3 0x634143213210) = box17156_14_gram57_run0 :=
  box17156_14_gram57_run0_eq

private def box17156_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram57_run0 0 0 1 6 (-98946982422611) false).map Grid.toRows)
private def box17156_14_gram57_left : Option (Grid 12) := box17156_14_gram57_leftRows.map Grid.ofRows
private theorem box17156_14_gram57_left_eq : splitChild? row17156Orientation.signs box17156_14_gram57_run0 0 0 1 6 (-98946982422611) false = box17156_14_gram57_left := by decide +kernel

private def box17156_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram57_run0 0 0 1 6 (-98946982422611) true).map Grid.toRows)
private def box17156_14_gram57_right : Option (Grid 12) := box17156_14_gram57_rightRows.map Grid.ofRows
private theorem box17156_14_gram57_right_eq : splitChild? row17156Orientation.signs box17156_14_gram57_run0 0 0 1 6 (-98946982422611) true = box17156_14_gram57_right := by decide +kernel

private def box17156_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram57_left.bind (run row17156Orientation.signs 2 0x63106031))).map Grid.toRows)
private def box17156_14_gram58_run0 : Option (Grid 12) := box17156_14_gram58_run0Rows.map Grid.ofRows
private theorem box17156_14_gram58_run0_eq : (box17156_14_gram57_left.bind (run row17156Orientation.signs 2 0x63106031)) = box17156_14_gram58_run0 := by decide +kernel

private theorem box17156_14_gram58_run : box17156_14_gram57_left.bind (run row17156Orientation.signs 2 0x63106031) = box17156_14_gram58_run0 :=
  box17156_14_gram58_run0_eq

private def box17156_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram58_run0 0 0 1 2 (42219414279918) false).map Grid.toRows)
private def box17156_14_gram58_left : Option (Grid 12) := box17156_14_gram58_leftRows.map Grid.ofRows
private theorem box17156_14_gram58_left_eq : splitChild? row17156Orientation.signs box17156_14_gram58_run0 0 0 1 2 (42219414279918) false = box17156_14_gram58_left := by decide +kernel

private def box17156_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram58_run0 0 0 1 2 (42219414279918) true).map Grid.toRows)
private def box17156_14_gram58_right : Option (Grid 12) := box17156_14_gram58_rightRows.map Grid.ofRows
private theorem box17156_14_gram58_right_eq : splitChild? row17156Orientation.signs box17156_14_gram58_run0 0 0 1 2 (42219414279918) true = box17156_14_gram58_right := by decide +kernel

private def box17156_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram58_left.bind (run row17156Orientation.signs 8 0x21434362426132616341632143213210))).map Grid.toRows)
private def box17156_14_gram59_run0 : Option (Grid 12) := box17156_14_gram59_run0Rows.map Grid.ofRows
private theorem box17156_14_gram59_run0_eq : (box17156_14_gram58_left.bind (run row17156Orientation.signs 8 0x21434362426132616341632143213210)) = box17156_14_gram59_run0 := by decide +kernel

private theorem box17156_14_gram59_run : box17156_14_gram58_left.bind (run row17156Orientation.signs 8 0x21434362426132616341632143213210) = box17156_14_gram59_run0 :=
  box17156_14_gram59_run0_eq

def box17156_14_gram59 : Tree 12 := .close 8 0x21434362426132616341632143213210
private theorem box17156_14_gram59_checked : box17156_14_gram59.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram59_run (by decide +kernel)

private def box17156_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram58_right.bind (run row17156Orientation.signs 5 0x31203261634143213210))).map Grid.toRows)
private def box17156_14_gram60_run0 : Option (Grid 12) := box17156_14_gram60_run0Rows.map Grid.ofRows
private theorem box17156_14_gram60_run0_eq : (box17156_14_gram58_right.bind (run row17156Orientation.signs 5 0x31203261634143213210)) = box17156_14_gram60_run0 := by decide +kernel

private theorem box17156_14_gram60_run : box17156_14_gram58_right.bind (run row17156Orientation.signs 5 0x31203261634143213210) = box17156_14_gram60_run0 :=
  box17156_14_gram60_run0_eq

def box17156_14_gram60 : Tree 12 := .close 5 0x31203261634143213210
private theorem box17156_14_gram60_checked : box17156_14_gram60.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram60_run (by decide +kernel)

def box17156_14_gram58 : Tree 12 := .split 2 0x63106031 1 2 (42219414279918) box17156_14_gram59 box17156_14_gram60
private theorem box17156_14_gram58_checked : box17156_14_gram58.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram58_run box17156_14_gram58_left_eq box17156_14_gram58_right_eq box17156_14_gram59_checked box17156_14_gram60_checked

private def box17156_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram57_right.bind (run row17156Orientation.signs 5 0x21434361326163416310))).map Grid.toRows)
private def box17156_14_gram61_run0 : Option (Grid 12) := box17156_14_gram61_run0Rows.map Grid.ofRows
private theorem box17156_14_gram61_run0_eq : (box17156_14_gram57_right.bind (run row17156Orientation.signs 5 0x21434361326163416310)) = box17156_14_gram61_run0 := by decide +kernel

private theorem box17156_14_gram61_run : box17156_14_gram57_right.bind (run row17156Orientation.signs 5 0x21434361326163416310) = box17156_14_gram61_run0 :=
  box17156_14_gram61_run0_eq

def box17156_14_gram61 : Tree 12 := .close 5 0x21434361326163416310
private theorem box17156_14_gram61_checked : box17156_14_gram61.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram61_run (by decide +kernel)

def box17156_14_gram57 : Tree 12 := .split 3 0x634143213210 1 6 (-98946982422611) box17156_14_gram58 box17156_14_gram61
private theorem box17156_14_gram57_checked : box17156_14_gram57.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram57_run box17156_14_gram57_left_eq box17156_14_gram57_right_eq box17156_14_gram58_checked box17156_14_gram61_checked

private def box17156_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram56_right.bind (run row17156Orientation.signs 2 0x43213210))).map Grid.toRows)
private def box17156_14_gram62_run0 : Option (Grid 12) := box17156_14_gram62_run0Rows.map Grid.ofRows
private theorem box17156_14_gram62_run0_eq : (box17156_14_gram56_right.bind (run row17156Orientation.signs 2 0x43213210)) = box17156_14_gram62_run0 := by decide +kernel

private theorem box17156_14_gram62_run : box17156_14_gram56_right.bind (run row17156Orientation.signs 2 0x43213210) = box17156_14_gram62_run0 :=
  box17156_14_gram62_run0_eq

private def box17156_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram62_run0 0 0 1 6 (-98946982422611) false).map Grid.toRows)
private def box17156_14_gram62_left : Option (Grid 12) := box17156_14_gram62_leftRows.map Grid.ofRows
private theorem box17156_14_gram62_left_eq : splitChild? row17156Orientation.signs box17156_14_gram62_run0 0 0 1 6 (-98946982422611) false = box17156_14_gram62_left := by decide +kernel

private def box17156_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram62_run0 0 0 1 6 (-98946982422611) true).map Grid.toRows)
private def box17156_14_gram62_right : Option (Grid 12) := box17156_14_gram62_rightRows.map Grid.ofRows
private theorem box17156_14_gram62_right_eq : splitChild? row17156Orientation.signs box17156_14_gram62_run0 0 0 1 6 (-98946982422611) true = box17156_14_gram62_right := by decide +kernel

private def box17156_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram62_left.bind (run row17156Orientation.signs 1 0xa641))).map Grid.toRows)
private def box17156_14_gram63_run0 : Option (Grid 12) := box17156_14_gram63_run0Rows.map Grid.ofRows
private theorem box17156_14_gram63_run0_eq : (box17156_14_gram62_left.bind (run row17156Orientation.signs 1 0xa641)) = box17156_14_gram63_run0 := by decide +kernel

private theorem box17156_14_gram63_run : box17156_14_gram62_left.bind (run row17156Orientation.signs 1 0xa641) = box17156_14_gram63_run0 :=
  box17156_14_gram63_run0_eq

private def box17156_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram63_run0 0 0 1 2 (69101518322334) false).map Grid.toRows)
private def box17156_14_gram63_left : Option (Grid 12) := box17156_14_gram63_leftRows.map Grid.ofRows
private theorem box17156_14_gram63_left_eq : splitChild? row17156Orientation.signs box17156_14_gram63_run0 0 0 1 2 (69101518322334) false = box17156_14_gram63_left := by decide +kernel

private def box17156_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram63_run0 0 0 1 2 (69101518322334) true).map Grid.toRows)
private def box17156_14_gram63_right : Option (Grid 12) := box17156_14_gram63_rightRows.map Grid.ofRows
private theorem box17156_14_gram63_right_eq : splitChild? row17156Orientation.signs box17156_14_gram63_run0 0 0 1 2 (69101518322334) true = box17156_14_gram63_right := by decide +kernel

private def box17156_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram63_left.bind (run row17156Orientation.signs 32 0x21a8a27682b5a1b4b2a4b263a672b1328571ba61a261a62163216310b1a6b2a4a164a6726372607287a1a271ba61426173217021a164a672617271627062a271716474207120a276703273627364743273626310634160314321513242616341432140213210))).map Grid.toRows)
private def box17156_14_gram64_run0 : Option (Grid 12) := box17156_14_gram64_run0Rows.map Grid.ofRows
private theorem box17156_14_gram64_run0_eq : (box17156_14_gram63_left.bind (run row17156Orientation.signs 32 0x21a8a27682b5a1b4b2a4b263a672b1328571ba61a261a62163216310b1a6b2a4a164a6726372607287a1a271ba61426173217021a164a672617271627062a271716474207120a276703273627364743273626310634160314321513242616341432140213210)) = box17156_14_gram64_run0 := by decide +kernel

private def box17156_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram64_run0.bind (run row17156Orientation.signs 19 0x21a8a27682b5a1b4b2a4b263a672b1328571ba61a261a62163216310b1a6b2a4a164a6726372))).map Grid.toRows)
private def box17156_14_gram64_run32 : Option (Grid 12) := box17156_14_gram64_run32Rows.map Grid.ofRows
private theorem box17156_14_gram64_run32_eq : (box17156_14_gram64_run0.bind (run row17156Orientation.signs 19 0x21a8a27682b5a1b4b2a4b263a672b1328571ba61a261a62163216310b1a6b2a4a164a6726372)) = box17156_14_gram64_run32 := by decide +kernel

private theorem box17156_14_gram64_run : box17156_14_gram63_left.bind (run row17156Orientation.signs 51 0x21a8a27682b5a1b4b2a4b263a672b1328571ba61a261a62163216310b1a6b2a4a164a6726372607287a1a271ba61426173217021a164a672617271627062a271716474207120a276703273627364743273626310634160314321513242616341432140213210) = box17156_14_gram64_run32 :=
  run_from_eq row17156Orientation.signs 32 19 0x21a8a27682b5a1b4b2a4b263a672b1328571ba61a261a62163216310b1a6b2a4a164a6726372607287a1a271ba61426173217021a164a672617271627062a271716474207120a276703273627364743273626310634160314321513242616341432140213210 box17156_14_gram64_run0_eq (box17156_14_gram64_run32_eq)

def box17156_14_gram64 : Tree 12 := .close 51 0x21a8a27682b5a1b4b2a4b263a672b1328571ba61a261a62163216310b1a6b2a4a164a6726372607287a1a271ba61426173217021a164a672617271627062a271716474207120a276703273627364743273626310634160314321513242616341432140213210
private theorem box17156_14_gram64_checked : box17156_14_gram64.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram64_run (by decide +kernel)

private def box17156_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram63_right.bind (run row17156Orientation.signs 3 0xa27673203210))).map Grid.toRows)
private def box17156_14_gram65_run0 : Option (Grid 12) := box17156_14_gram65_run0Rows.map Grid.ofRows
private theorem box17156_14_gram65_run0_eq : (box17156_14_gram63_right.bind (run row17156Orientation.signs 3 0xa27673203210)) = box17156_14_gram65_run0 := by decide +kernel

private theorem box17156_14_gram65_run : box17156_14_gram63_right.bind (run row17156Orientation.signs 3 0xa27673203210) = box17156_14_gram65_run0 :=
  box17156_14_gram65_run0_eq

private def box17156_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram65_run0 0 0 1 6 (-109985226354601) false).map Grid.toRows)
private def box17156_14_gram65_left : Option (Grid 12) := box17156_14_gram65_leftRows.map Grid.ofRows
private theorem box17156_14_gram65_left_eq : splitChild? row17156Orientation.signs box17156_14_gram65_run0 0 0 1 6 (-109985226354601) false = box17156_14_gram65_left := by decide +kernel

private def box17156_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram65_run0 0 0 1 6 (-109985226354601) true).map Grid.toRows)
private def box17156_14_gram65_right : Option (Grid 12) := box17156_14_gram65_rightRows.map Grid.ofRows
private theorem box17156_14_gram65_right_eq : splitChild? row17156Orientation.signs box17156_14_gram65_run0 0 0 1 6 (-109985226354601) true = box17156_14_gram65_right := by decide +kernel

private def box17156_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram65_left.bind (run row17156Orientation.signs 1 0xa032))).map Grid.toRows)
private def box17156_14_gram66_run0 : Option (Grid 12) := box17156_14_gram66_run0Rows.map Grid.ofRows
private theorem box17156_14_gram66_run0_eq : (box17156_14_gram65_left.bind (run row17156Orientation.signs 1 0xa032)) = box17156_14_gram66_run0 := by decide +kernel

private theorem box17156_14_gram66_run : box17156_14_gram65_left.bind (run row17156Orientation.signs 1 0xa032) = box17156_14_gram66_run0 :=
  box17156_14_gram66_run0_eq

private def box17156_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram66_run0 0 0 1 2 (75822044332938) false).map Grid.toRows)
private def box17156_14_gram66_left : Option (Grid 12) := box17156_14_gram66_leftRows.map Grid.ofRows
private theorem box17156_14_gram66_left_eq : splitChild? row17156Orientation.signs box17156_14_gram66_run0 0 0 1 2 (75822044332938) false = box17156_14_gram66_left := by decide +kernel

private def box17156_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram66_run0 0 0 1 2 (75822044332938) true).map Grid.toRows)
private def box17156_14_gram66_right : Option (Grid 12) := box17156_14_gram66_rightRows.map Grid.ofRows
private theorem box17156_14_gram66_right_eq : splitChild? row17156Orientation.signs box17156_14_gram66_run0 0 0 1 2 (75822044332938) true = box17156_14_gram66_right := by decide +kernel

private def box17156_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram66_left.bind (run row17156Orientation.signs 32 0x32a882b5b2a48521a321519782a1a271ba6182307120a16480a3b2439143a6727162a342a0427032a271432194607120716470647362514274324261634143214021732063203210))).map Grid.toRows)
private def box17156_14_gram67_run0 : Option (Grid 12) := box17156_14_gram67_run0Rows.map Grid.ofRows
private theorem box17156_14_gram67_run0_eq : (box17156_14_gram66_left.bind (run row17156Orientation.signs 32 0x32a882b5b2a48521a321519782a1a271ba6182307120a16480a3b2439143a6727162a342a0427032a271432194607120716470647362514274324261634143214021732063203210)) = box17156_14_gram67_run0 := by decide +kernel

private def box17156_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram67_run0.bind (run row17156Orientation.signs 4 0x32a882b5b2a48521))).map Grid.toRows)
private def box17156_14_gram67_run32 : Option (Grid 12) := box17156_14_gram67_run32Rows.map Grid.ofRows
private theorem box17156_14_gram67_run32_eq : (box17156_14_gram67_run0.bind (run row17156Orientation.signs 4 0x32a882b5b2a48521)) = box17156_14_gram67_run32 := by decide +kernel

private theorem box17156_14_gram67_run : box17156_14_gram66_left.bind (run row17156Orientation.signs 36 0x32a882b5b2a48521a321519782a1a271ba6182307120a16480a3b2439143a6727162a342a0427032a271432194607120716470647362514274324261634143214021732063203210) = box17156_14_gram67_run32 :=
  run_from_eq row17156Orientation.signs 32 4 0x32a882b5b2a48521a321519782a1a271ba6182307120a16480a3b2439143a6727162a342a0427032a271432194607120716470647362514274324261634143214021732063203210 box17156_14_gram67_run0_eq (box17156_14_gram67_run32_eq)

def box17156_14_gram67 : Tree 12 := .close 36 0x32a882b5b2a48521a321519782a1a271ba6182307120a16480a3b2439143a6727162a342a0427032a271432194607120716470647362514274324261634143214021732063203210
private theorem box17156_14_gram67_checked : box17156_14_gram67.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram67_run (by decide +kernel)

private def box17156_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram66_right.bind (run row17156Orientation.signs 32 0x62a7a28382a1a641a32182b5a1b4b2a4b1328571a271b1a6b2a4a1647164a67287a1a271ba6174217120a1647164a67274327032a27173217120736471647064b2437432513263414321402173203210))).map Grid.toRows)
private def box17156_14_gram68_run0 : Option (Grid 12) := box17156_14_gram68_run0Rows.map Grid.ofRows
private theorem box17156_14_gram68_run0_eq : (box17156_14_gram66_right.bind (run row17156Orientation.signs 32 0x62a7a28382a1a641a32182b5a1b4b2a4b1328571a271b1a6b2a4a1647164a67287a1a271ba6174217120a1647164a67274327032a27173217120736471647064b2437432513263414321402173203210)) = box17156_14_gram68_run0 := by decide +kernel

private def box17156_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram68_run0.bind (run row17156Orientation.signs 8 0x62a7a28382a1a641a32182b5a1b4b2a4))).map Grid.toRows)
private def box17156_14_gram68_run32 : Option (Grid 12) := box17156_14_gram68_run32Rows.map Grid.ofRows
private theorem box17156_14_gram68_run32_eq : (box17156_14_gram68_run0.bind (run row17156Orientation.signs 8 0x62a7a28382a1a641a32182b5a1b4b2a4)) = box17156_14_gram68_run32 := by decide +kernel

private theorem box17156_14_gram68_run : box17156_14_gram66_right.bind (run row17156Orientation.signs 40 0x62a7a28382a1a641a32182b5a1b4b2a4b1328571a271b1a6b2a4a1647164a67287a1a271ba6174217120a1647164a67274327032a27173217120736471647064b2437432513263414321402173203210) = box17156_14_gram68_run32 :=
  run_from_eq row17156Orientation.signs 32 8 0x62a7a28382a1a641a32182b5a1b4b2a4b1328571a271b1a6b2a4a1647164a67287a1a271ba6174217120a1647164a67274327032a27173217120736471647064b2437432513263414321402173203210 box17156_14_gram68_run0_eq (box17156_14_gram68_run32_eq)

def box17156_14_gram68 : Tree 12 := .close 40 0x62a7a28382a1a641a32182b5a1b4b2a4b1328571a271b1a6b2a4a1647164a67287a1a271ba6174217120a1647164a67274327032a27173217120736471647064b2437432513263414321402173203210
private theorem box17156_14_gram68_checked : box17156_14_gram68.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram68_run (by decide +kernel)

def box17156_14_gram66 : Tree 12 := .split 1 0xa032 1 2 (75822044332938) box17156_14_gram67 box17156_14_gram68
private theorem box17156_14_gram66_checked : box17156_14_gram66.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram66_run box17156_14_gram66_left_eq box17156_14_gram66_right_eq box17156_14_gram67_checked box17156_14_gram68_checked

private def box17156_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram65_right.bind (run row17156Orientation.signs 32 0x10b8b1a4b164a164b6a3ba63a672a342a671a2714361632171206310b3a871627032ba6163416031a3214321a276b1647164a6727462736274324261a64163416310))).map Grid.toRows)
private def box17156_14_gram69_run0 : Option (Grid 12) := box17156_14_gram69_run0Rows.map Grid.ofRows
private theorem box17156_14_gram69_run0_eq : (box17156_14_gram65_right.bind (run row17156Orientation.signs 32 0x10b8b1a4b164a164b6a3ba63a672a342a671a2714361632171206310b3a871627032ba6163416031a3214321a276b1647164a6727462736274324261a64163416310)) = box17156_14_gram69_run0 := by decide +kernel

private def box17156_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram69_run0.bind (run row17156Orientation.signs 1 0x10b8))).map Grid.toRows)
private def box17156_14_gram69_run32 : Option (Grid 12) := box17156_14_gram69_run32Rows.map Grid.ofRows
private theorem box17156_14_gram69_run32_eq : (box17156_14_gram69_run0.bind (run row17156Orientation.signs 1 0x10b8)) = box17156_14_gram69_run32 := by decide +kernel

private theorem box17156_14_gram69_run : box17156_14_gram65_right.bind (run row17156Orientation.signs 33 0x10b8b1a4b164a164b6a3ba63a672a342a671a2714361632171206310b3a871627032ba6163416031a3214321a276b1647164a6727462736274324261a64163416310) = box17156_14_gram69_run32 :=
  run_from_eq row17156Orientation.signs 32 1 0x10b8b1a4b164a164b6a3ba63a672a342a671a2714361632171206310b3a871627032ba6163416031a3214321a276b1647164a6727462736274324261a64163416310 box17156_14_gram69_run0_eq (box17156_14_gram69_run32_eq)

def box17156_14_gram69 : Tree 12 := .close 33 0x10b8b1a4b164a164b6a3ba63a672a342a671a2714361632171206310b3a871627032ba6163416031a3214321a276b1647164a6727462736274324261a64163416310
private theorem box17156_14_gram69_checked : box17156_14_gram69.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram69_run (by decide +kernel)

def box17156_14_gram65 : Tree 12 := .split 3 0xa27673203210 1 6 (-109985226354601) box17156_14_gram66 box17156_14_gram69
private theorem box17156_14_gram65_checked : box17156_14_gram65.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram65_run box17156_14_gram65_left_eq box17156_14_gram65_right_eq box17156_14_gram66_checked box17156_14_gram69_checked

def box17156_14_gram63 : Tree 12 := .split 1 0xa641 1 2 (69101518322334) box17156_14_gram64 box17156_14_gram65
private theorem box17156_14_gram63_checked : box17156_14_gram63.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram63_run box17156_14_gram63_left_eq box17156_14_gram63_right_eq box17156_14_gram64_checked box17156_14_gram65_checked

private def box17156_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram62_right.bind (run row17156Orientation.signs 6 0x316261323261634163216310))).map Grid.toRows)
private def box17156_14_gram70_run0 : Option (Grid 12) := box17156_14_gram70_run0Rows.map Grid.ofRows
private theorem box17156_14_gram70_run0_eq : (box17156_14_gram62_right.bind (run row17156Orientation.signs 6 0x316261323261634163216310)) = box17156_14_gram70_run0 := by decide +kernel

private theorem box17156_14_gram70_run : box17156_14_gram62_right.bind (run row17156Orientation.signs 6 0x316261323261634163216310) = box17156_14_gram70_run0 :=
  box17156_14_gram70_run0_eq

def box17156_14_gram70 : Tree 12 := .close 6 0x316261323261634163216310
private theorem box17156_14_gram70_checked : box17156_14_gram70.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram70_run (by decide +kernel)

def box17156_14_gram62 : Tree 12 := .split 2 0x43213210 1 6 (-98946982422611) box17156_14_gram63 box17156_14_gram70
private theorem box17156_14_gram62_checked : box17156_14_gram62.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram62_run box17156_14_gram62_left_eq box17156_14_gram62_right_eq box17156_14_gram63_checked box17156_14_gram70_checked

def box17156_14_gram56 : Tree 12 := .split 0 0x0 1 2 (55660466301126) box17156_14_gram57 box17156_14_gram62
private theorem box17156_14_gram56_checked : box17156_14_gram56.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram56_run box17156_14_gram56_left_eq box17156_14_gram56_right_eq box17156_14_gram57_checked box17156_14_gram62_checked

private def box17156_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram55_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_14_gram71_run0 : Option (Grid 12) := box17156_14_gram71_run0Rows.map Grid.ofRows
private theorem box17156_14_gram71_run0_eq : (box17156_14_gram55_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_14_gram71_run0 := by decide +kernel

private theorem box17156_14_gram71_run : box17156_14_gram55_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_14_gram71_run0 :=
  box17156_14_gram71_run0_eq

def box17156_14_gram71 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_14_gram71_checked : box17156_14_gram71.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram71_run (by decide +kernel)

def box17156_14_gram55 : Tree 12 := .split 2 0x43104021 1 6 (-76870494558632) box17156_14_gram56 box17156_14_gram71
private theorem box17156_14_gram55_checked : box17156_14_gram55.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram55_run box17156_14_gram55_left_eq box17156_14_gram55_right_eq box17156_14_gram56_checked box17156_14_gram71_checked

private def box17156_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram54_right.bind (run row17156Orientation.signs 5 0x21303210514221303210))).map Grid.toRows)
private def box17156_14_gram72_run0 : Option (Grid 12) := box17156_14_gram72_run0Rows.map Grid.ofRows
private theorem box17156_14_gram72_run0_eq : (box17156_14_gram54_right.bind (run row17156Orientation.signs 5 0x21303210514221303210)) = box17156_14_gram72_run0 := by decide +kernel

private theorem box17156_14_gram72_run : box17156_14_gram54_right.bind (run row17156Orientation.signs 5 0x21303210514221303210) = box17156_14_gram72_run0 :=
  box17156_14_gram72_run0_eq

private def box17156_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram72_run0 0 0 1 6 (-76870494558632) false).map Grid.toRows)
private def box17156_14_gram72_left : Option (Grid 12) := box17156_14_gram72_leftRows.map Grid.ofRows
private theorem box17156_14_gram72_left_eq : splitChild? row17156Orientation.signs box17156_14_gram72_run0 0 0 1 6 (-76870494558632) false = box17156_14_gram72_left := by decide +kernel

private def box17156_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram72_run0 0 0 1 6 (-76870494558632) true).map Grid.toRows)
private def box17156_14_gram72_right : Option (Grid 12) := box17156_14_gram72_rightRows.map Grid.ofRows
private theorem box17156_14_gram72_right_eq : splitChild? row17156Orientation.signs box17156_14_gram72_run0 0 0 1 6 (-76870494558632) true = box17156_14_gram72_right := by decide +kernel

private def box17156_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram72_left.bind (run row17156Orientation.signs 4 0xa276a672a276a641))).map Grid.toRows)
private def box17156_14_gram73_run0 : Option (Grid 12) := box17156_14_gram73_run0Rows.map Grid.ofRows
private theorem box17156_14_gram73_run0_eq : (box17156_14_gram72_left.bind (run row17156Orientation.signs 4 0xa276a672a276a641)) = box17156_14_gram73_run0 := by decide +kernel

private theorem box17156_14_gram73_run : box17156_14_gram72_left.bind (run row17156Orientation.signs 4 0xa276a672a276a641) = box17156_14_gram73_run0 :=
  box17156_14_gram73_run0_eq

private def box17156_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram73_run0 0 0 1 6 (-98946982422611) false).map Grid.toRows)
private def box17156_14_gram73_left : Option (Grid 12) := box17156_14_gram73_leftRows.map Grid.ofRows
private theorem box17156_14_gram73_left_eq : splitChild? row17156Orientation.signs box17156_14_gram73_run0 0 0 1 6 (-98946982422611) false = box17156_14_gram73_left := by decide +kernel

private def box17156_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram73_run0 0 0 1 6 (-98946982422611) true).map Grid.toRows)
private def box17156_14_gram73_right : Option (Grid 12) := box17156_14_gram73_rightRows.map Grid.ofRows
private theorem box17156_14_gram73_right_eq : splitChild? row17156Orientation.signs box17156_14_gram73_run0 0 0 1 6 (-98946982422611) true = box17156_14_gram73_right := by decide +kernel

private theorem box17156_14_gram74_run : box17156_14_gram73_left.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram73_left :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram73_left

private def box17156_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram73_left 0 0 1 2 (95721684363151) false).map Grid.toRows)
private def box17156_14_gram74_left : Option (Grid 12) := box17156_14_gram74_leftRows.map Grid.ofRows
private theorem box17156_14_gram74_left_eq : splitChild? row17156Orientation.signs box17156_14_gram73_left 0 0 1 2 (95721684363151) false = box17156_14_gram74_left := by decide +kernel

private def box17156_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram73_left 0 0 1 2 (95721684363151) true).map Grid.toRows)
private def box17156_14_gram74_right : Option (Grid 12) := box17156_14_gram74_rightRows.map Grid.ofRows
private theorem box17156_14_gram74_right_eq : splitChild? row17156Orientation.signs box17156_14_gram73_left 0 0 1 2 (95721684363151) true = box17156_14_gram74_right := by decide +kernel

private def box17156_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram74_left.bind (run row17156Orientation.signs 15 0xa672a2719460712071647064705274325132503282314321402173203210))).map Grid.toRows)
private def box17156_14_gram75_run0 : Option (Grid 12) := box17156_14_gram75_run0Rows.map Grid.ofRows
private theorem box17156_14_gram75_run0_eq : (box17156_14_gram74_left.bind (run row17156Orientation.signs 15 0xa672a2719460712071647064705274325132503282314321402173203210)) = box17156_14_gram75_run0 := by decide +kernel

private theorem box17156_14_gram75_run : box17156_14_gram74_left.bind (run row17156Orientation.signs 15 0xa672a2719460712071647064705274325132503282314321402173203210) = box17156_14_gram75_run0 :=
  box17156_14_gram75_run0_eq

private def box17156_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram75_run0 0 0 1 6 (-109985226354601) false).map Grid.toRows)
private def box17156_14_gram75_left : Option (Grid 12) := box17156_14_gram75_leftRows.map Grid.ofRows
private theorem box17156_14_gram75_left_eq : splitChild? row17156Orientation.signs box17156_14_gram75_run0 0 0 1 6 (-109985226354601) false = box17156_14_gram75_left := by decide +kernel

private def box17156_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram75_run0 0 0 1 6 (-109985226354601) true).map Grid.toRows)
private def box17156_14_gram75_right : Option (Grid 12) := box17156_14_gram75_rightRows.map Grid.ofRows
private theorem box17156_14_gram75_right_eq : splitChild? row17156Orientation.signs box17156_14_gram75_run0 0 0 1 6 (-109985226354601) true = box17156_14_gram75_right := by decide +kernel

private def box17156_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram75_left.bind (run row17156Orientation.signs 16 0xb2a4a164a672a271ba61b14271647064a672a5727432a2717164736271626321))).map Grid.toRows)
private def box17156_14_gram76_run0 : Option (Grid 12) := box17156_14_gram76_run0Rows.map Grid.ofRows
private theorem box17156_14_gram76_run0_eq : (box17156_14_gram75_left.bind (run row17156Orientation.signs 16 0xb2a4a164a672a271ba61b14271647064a672a5727432a2717164736271626321)) = box17156_14_gram76_run0 := by decide +kernel

private theorem box17156_14_gram76_run : box17156_14_gram75_left.bind (run row17156Orientation.signs 16 0xb2a4a164a672a271ba61b14271647064a672a5727432a2717164736271626321) = box17156_14_gram76_run0 :=
  box17156_14_gram76_run0_eq

private def box17156_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram76_run0 0 0 1 2 (89132127353347) false).map Grid.toRows)
private def box17156_14_gram76_left : Option (Grid 12) := box17156_14_gram76_leftRows.map Grid.ofRows
private theorem box17156_14_gram76_left_eq : splitChild? row17156Orientation.signs box17156_14_gram76_run0 0 0 1 2 (89132127353347) false = box17156_14_gram76_left := by decide +kernel

private def box17156_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram76_run0 0 0 1 2 (89132127353347) true).map Grid.toRows)
private def box17156_14_gram76_right : Option (Grid 12) := box17156_14_gram76_rightRows.map Grid.ofRows
private theorem box17156_14_gram76_right_eq : splitChild? row17156Orientation.signs box17156_14_gram76_run0 0 0 1 2 (89132127353347) true = box17156_14_gram76_right := by decide +kernel

private def box17156_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram76_left.bind (run row17156Orientation.signs 32 0x62a7a283a641a32182b5a1b4b2a3a382b132a2718521a321b3a8b1a682b5a1b4b2a4a164a672b13282a1a271ba618521a3217120b1a682b5b2a4a1647164a6727432b132703282a1a271a64185217321712071647064b2437432513273a182a1a271a32173214321402171203210))).map Grid.toRows)
private def box17156_14_gram77_run0 : Option (Grid 12) := box17156_14_gram77_run0Rows.map Grid.ofRows
private theorem box17156_14_gram77_run0_eq : (box17156_14_gram76_left.bind (run row17156Orientation.signs 32 0x62a7a283a641a32182b5a1b4b2a3a382b132a2718521a321b3a8b1a682b5a1b4b2a4a164a672b13282a1a271ba618521a3217120b1a682b5b2a4a1647164a6727432b132703282a1a271a64185217321712071647064b2437432513273a182a1a271a32173214321402171203210)) = box17156_14_gram77_run0 := by decide +kernel

private def box17156_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram77_run0.bind (run row17156Orientation.signs 23 0x62a7a283a641a32182b5a1b4b2a3a382b132a2718521a321b3a8b1a682b5a1b4b2a4a164a672b13282a1a271ba61))).map Grid.toRows)
private def box17156_14_gram77_run32 : Option (Grid 12) := box17156_14_gram77_run32Rows.map Grid.ofRows
private theorem box17156_14_gram77_run32_eq : (box17156_14_gram77_run0.bind (run row17156Orientation.signs 23 0x62a7a283a641a32182b5a1b4b2a3a382b132a2718521a321b3a8b1a682b5a1b4b2a4a164a672b13282a1a271ba61)) = box17156_14_gram77_run32 := by decide +kernel

private theorem box17156_14_gram77_run : box17156_14_gram76_left.bind (run row17156Orientation.signs 55 0x62a7a283a641a32182b5a1b4b2a3a382b132a2718521a321b3a8b1a682b5a1b4b2a4a164a672b13282a1a271ba618521a3217120b1a682b5b2a4a1647164a6727432b132703282a1a271a64185217321712071647064b2437432513273a182a1a271a32173214321402171203210) = box17156_14_gram77_run32 :=
  run_from_eq row17156Orientation.signs 32 23 0x62a7a283a641a32182b5a1b4b2a3a382b132a2718521a321b3a8b1a682b5a1b4b2a4a164a672b13282a1a271ba618521a3217120b1a682b5b2a4a1647164a6727432b132703282a1a271a64185217321712071647064b2437432513273a182a1a271a32173214321402171203210 box17156_14_gram77_run0_eq (box17156_14_gram77_run32_eq)

def box17156_14_gram77 : Tree 12 := .close 55 0x62a7a283a641a32182b5a1b4b2a3a382b132a2718521a321b3a8b1a682b5a1b4b2a4a164a672b13282a1a271ba618521a3217120b1a682b5b2a4a1647164a6727432b132703282a1a271a64185217321712071647064b2437432513273a182a1a271a32173214321402171203210
private theorem box17156_14_gram77_checked : box17156_14_gram77.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram77_run (by decide +kernel)

private def box17156_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram76_right.bind (run row17156Orientation.signs 32 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983b26391636372b132813282a1a9719871a671a271ba61a5218521a32173b9b3a8b1a682b5b975a1b4b7a4b2a4a1647164b26391636372b142ba32b13287a182a1a671a27174618521a3217321b940b3a85197b2a4a964a16471649163b243b043a6727162b0427432513282a1a27142618231a321732163214321402171203210))).map Grid.toRows)
private def box17156_14_gram78_run0 : Option (Grid 12) := box17156_14_gram78_run0Rows.map Grid.ofRows
private theorem box17156_14_gram78_run0_eq : (box17156_14_gram76_right.bind (run row17156Orientation.signs 32 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983b26391636372b132813282a1a9719871a671a271ba61a5218521a32173b9b3a8b1a682b5b975a1b4b7a4b2a4a1647164b26391636372b142ba32b13287a182a1a671a27174618521a3217321b940b3a85197b2a4a964a16471649163b243b043a6727162b0427432513282a1a27142618231a321732163214321402171203210)) = box17156_14_gram78_run0 := by decide +kernel

private def box17156_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram78_run0.bind (run row17156Orientation.signs 32 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983b26391636372b132813282a1a9719871a671a271ba61a5218521a32173b9b3a8b1a682b5b975a1b4b7a4b2a4a1647164b26391636372b142ba32b13287a182a1))).map Grid.toRows)
private def box17156_14_gram78_run32 : Option (Grid 12) := box17156_14_gram78_run32Rows.map Grid.ofRows
private theorem box17156_14_gram78_run32_eq : (box17156_14_gram78_run0.bind (run row17156Orientation.signs 32 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983b26391636372b132813282a1a9719871a671a271ba61a5218521a32173b9b3a8b1a682b5b975a1b4b7a4b2a4a1647164b26391636372b142ba32b13287a182a1)) = box17156_14_gram78_run32 := by decide +kernel

private def box17156_14_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram78_run32.bind (run row17156Orientation.signs 28 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983))).map Grid.toRows)
private def box17156_14_gram78_run64 : Option (Grid 12) := box17156_14_gram78_run64Rows.map Grid.ofRows
private theorem box17156_14_gram78_run64_eq : (box17156_14_gram78_run32.bind (run row17156Orientation.signs 28 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983)) = box17156_14_gram78_run64 := by decide +kernel

private theorem box17156_14_gram78_run : box17156_14_gram76_right.bind (run row17156Orientation.signs 92 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983b26391636372b132813282a1a9719871a671a271ba61a5218521a32173b9b3a8b1a682b5b975a1b4b7a4b2a4a1647164b26391636372b142ba32b13287a182a1a671a27174618521a3217321b940b3a85197b2a4a964a16471649163b243b043a6727162b0427432513282a1a27142618231a321732163214321402171203210) = box17156_14_gram78_run64 :=
  run_from_eq row17156Orientation.signs 32 60 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983b26391636372b132813282a1a9719871a671a271ba61a5218521a32173b9b3a8b1a682b5b975a1b4b7a4b2a4a1647164b26391636372b142ba32b13287a182a1a671a27174618521a3217321b940b3a85197b2a4a964a16471649163b243b043a6727162b0427432513282a1a27142618231a321732163214321402171203210 box17156_14_gram78_run0_eq (run_from_eq row17156Orientation.signs 32 28 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983b26391636372b132813282a1a9719871a671a271ba61a5218521a32173b9b3a8b1a682b5b975a1b4b7a4b2a4a1647164b26391636372b142ba32b13287a182a1 box17156_14_gram78_run32_eq (box17156_14_gram78_run64_eq))

def box17156_14_gram78 : Tree 12 := .close 92 0x927575b3b7a397a392a3ba93a983a283a973a27353a2a382738287a1a271b321a32173b953a971a9a5b8b3a882b5a1b4b2a4b1a4a164a983b26391636372b132813282a1a9719871a671a271ba61a5218521a32173b9b3a8b1a682b5b975a1b4b7a4b2a4a1647164b26391636372b142ba32b13287a182a1a671a27174618521a3217321b940b3a85197b2a4a964a16471649163b243b043a6727162b0427432513282a1a27142618231a321732163214321402171203210
private theorem box17156_14_gram78_checked : box17156_14_gram78.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram78_run (by decide +kernel)

def box17156_14_gram76 : Tree 12 := .split 16 0xb2a4a164a672a271ba61b14271647064a672a5727432a2717164736271626321 1 2 (89132127353347) box17156_14_gram77 box17156_14_gram78
private theorem box17156_14_gram76_checked : box17156_14_gram76.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram76_run box17156_14_gram76_left_eq box17156_14_gram76_right_eq box17156_14_gram77_checked box17156_14_gram78_checked

private def box17156_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram75_right.bind (run row17156Orientation.signs 32 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a641852173217120b3a874a6a27682b5a1b4b7a4b2a4a1647164a672b132703282a1ba61a64185217321712074a6a276a1b4b2a4a1647064a672b13273a182a1a641a321b1a6a276a1b4b2a4a1647164a672b13274a6b1a6a276b2a4a672a641a276a164a672ba61a641a276a164a672a641a276a164a672a641a276a164b2434361a6416310))).map Grid.toRows)
private def box17156_14_gram79_run0 : Option (Grid 12) := box17156_14_gram79_run0Rows.map Grid.ofRows
private theorem box17156_14_gram79_run0_eq : (box17156_14_gram75_right.bind (run row17156Orientation.signs 32 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a641852173217120b3a874a6a27682b5a1b4b7a4b2a4a1647164a672b132703282a1ba61a64185217321712074a6a276a1b4b2a4a1647064a672b13273a182a1a641a321b1a6a276a1b4b2a4a1647164a672b13274a6b1a6a276b2a4a672a641a276a164a672ba61a641a276a164a672a641a276a164a672a641a276a164b2434361a6416310)) = box17156_14_gram79_run0 := by decide +kernel

private def box17156_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram79_run0.bind (run row17156Orientation.signs 32 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a641852173217120b3a874a6a27682b5a1b4b7a4b2a4a1647164a672b132703282a1ba61a64185217321712074a6a276a1b4b2a4a1647064a672b13273a182a1a641a321b1a6))).map Grid.toRows)
private def box17156_14_gram79_run32 : Option (Grid 12) := box17156_14_gram79_run32Rows.map Grid.ofRows
private theorem box17156_14_gram79_run32_eq : (box17156_14_gram79_run0.bind (run row17156Orientation.signs 32 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a641852173217120b3a874a6a27682b5a1b4b7a4b2a4a1647164a672b132703282a1ba61a64185217321712074a6a276a1b4b2a4a1647064a672b13273a182a1a641a321b1a6)) = box17156_14_gram79_run32 := by decide +kernel

private def box17156_14_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram79_run32.bind (run row17156Orientation.signs 32 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a64185217321))).map Grid.toRows)
private def box17156_14_gram79_run64 : Option (Grid 12) := box17156_14_gram79_run64Rows.map Grid.ofRows
private theorem box17156_14_gram79_run64_eq : (box17156_14_gram79_run32.bind (run row17156Orientation.signs 32 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a64185217321)) = box17156_14_gram79_run64 := by decide +kernel

private def box17156_14_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram79_run64.bind (run row17156Orientation.signs 28 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372))).map Grid.toRows)
private def box17156_14_gram79_run96 : Option (Grid 12) := box17156_14_gram79_run96Rows.map Grid.ofRows
private theorem box17156_14_gram79_run96_eq : (box17156_14_gram79_run64.bind (run row17156Orientation.signs 28 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372)) = box17156_14_gram79_run96 := by decide +kernel

private theorem box17156_14_gram79_run : box17156_14_gram75_right.bind (run row17156Orientation.signs 124 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a641852173217120b3a874a6a27682b5a1b4b7a4b2a4a1647164a672b132703282a1ba61a64185217321712074a6a276a1b4b2a4a1647064a672b13273a182a1a641a321b1a6a276a1b4b2a4a1647164a672b13274a6b1a6a276b2a4a672a641a276a164a672ba61a641a276a164a672a641a276a164a672a641a276a164b2434361a6416310) = box17156_14_gram79_run96 :=
  run_from_eq row17156Orientation.signs 32 92 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a641852173217120b3a874a6a27682b5a1b4b7a4b2a4a1647164a672b132703282a1ba61a64185217321712074a6a276a1b4b2a4a1647064a672b13273a182a1a641a321b1a6a276a1b4b2a4a1647164a672b13274a6b1a6a276b2a4a672a641a276a164a672ba61a641a276a164a672a641a276a164a672a641a276a164b2434361a6416310 box17156_14_gram79_run0_eq (run_from_eq row17156Orientation.signs 32 60 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a641852173217120b3a874a6a27682b5a1b4b7a4b2a4a1647164a672b132703282a1ba61a64185217321712074a6a276a1b4b2a4a1647064a672b13273a182a1a641a321b1a6 box17156_14_gram79_run32_eq (run_from_eq row17156Orientation.signs 32 28 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a64185217321 box17156_14_gram79_run64_eq (box17156_14_gram79_run96_eq)))

private def box17156_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram79_run96 0 0 1 2 (89132127353347) false).map Grid.toRows)
private def box17156_14_gram79_left : Option (Grid 12) := box17156_14_gram79_leftRows.map Grid.ofRows
private theorem box17156_14_gram79_left_eq : splitChild? row17156Orientation.signs box17156_14_gram79_run96 0 0 1 2 (89132127353347) false = box17156_14_gram79_left := by decide +kernel

private def box17156_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram79_run96 0 0 1 2 (89132127353347) true).map Grid.toRows)
private def box17156_14_gram79_right : Option (Grid 12) := box17156_14_gram79_rightRows.map Grid.ofRows
private theorem box17156_14_gram79_right_eq : splitChild? row17156Orientation.signs box17156_14_gram79_run96 0 0 1 2 (89132127353347) true = box17156_14_gram79_right := by decide +kernel

private def box17156_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram79_left.bind (run row17156Orientation.signs 19 0xa672a281a641a27682b5a1b4b2a3b25353a2a382b132813282a1a671a521a321532171203210))).map Grid.toRows)
private def box17156_14_gram80_run0 : Option (Grid 12) := box17156_14_gram80_run0Rows.map Grid.ofRows
private theorem box17156_14_gram80_run0_eq : (box17156_14_gram79_left.bind (run row17156Orientation.signs 19 0xa672a281a641a27682b5a1b4b2a3b25353a2a382b132813282a1a671a521a321532171203210)) = box17156_14_gram80_run0 := by decide +kernel

private theorem box17156_14_gram80_run : box17156_14_gram79_left.bind (run row17156Orientation.signs 19 0xa672a281a641a27682b5a1b4b2a3b25353a2a382b132813282a1a671a521a321532171203210) = box17156_14_gram80_run0 :=
  box17156_14_gram80_run0_eq

def box17156_14_gram80 : Tree 12 := .close 19 0xa672a281a641a27682b5a1b4b2a3b25353a2a382b132813282a1a671a521a321532171203210
private theorem box17156_14_gram80_checked : box17156_14_gram80.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram80_run (by decide +kernel)

private def box17156_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram79_right.bind (run row17156Orientation.signs 31 0x51a4a16454b351a2a672a281a521a5b853a8a27682b5a1b4b2a3b24353a2a3825432b1328132513282a1a671a641a5218521b321a3215321432171203210))).map Grid.toRows)
private def box17156_14_gram81_run0 : Option (Grid 12) := box17156_14_gram81_run0Rows.map Grid.ofRows
private theorem box17156_14_gram81_run0_eq : (box17156_14_gram79_right.bind (run row17156Orientation.signs 31 0x51a4a16454b351a2a672a281a521a5b853a8a27682b5a1b4b2a3b24353a2a3825432b1328132513282a1a671a641a5218521b321a3215321432171203210)) = box17156_14_gram81_run0 := by decide +kernel

private theorem box17156_14_gram81_run : box17156_14_gram79_right.bind (run row17156Orientation.signs 31 0x51a4a16454b351a2a672a281a521a5b853a8a27682b5a1b4b2a3b24353a2a3825432b1328132513282a1a671a641a5218521b321a3215321432171203210) = box17156_14_gram81_run0 :=
  box17156_14_gram81_run0_eq

def box17156_14_gram81 : Tree 12 := .close 31 0x51a4a16454b351a2a672a281a521a5b853a8a27682b5a1b4b2a3b24353a2a3825432b1328132513282a1a671a641a5218521b321a3215321432171203210
private theorem box17156_14_gram81_checked : box17156_14_gram81.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram81_run (by decide +kernel)

def box17156_14_gram79 : Tree 12 := .split 124 0xa5b8b276a27682b5a1b451b4b6a4b2a4b1a4a16481b3b13282a1ba81a671b761b361a6418521b276a27682b5a1b4b6a4b1a4a16481b36372b13282a1ba81a671b761b361a64185217321a1b4b2a4b1a4a16471646372b13282a1a67174a6b1a6a27682b5a1b4b2a4a1647164b732b132a671a641852173217120b3a874a6a27682b5a1b4b7a4b2a4a1647164a672b132703282a1ba61a64185217321712074a6a276a1b4b2a4a1647064a672b13273a182a1a641a321b1a6a276a1b4b2a4a1647164a672b13274a6b1a6a276b2a4a672a641a276a164a672ba61a641a276a164a672a641a276a164a672a641a276a164b2434361a6416310 1 2 (89132127353347) box17156_14_gram80 box17156_14_gram81
private theorem box17156_14_gram79_checked : box17156_14_gram79.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram79_run box17156_14_gram79_left_eq box17156_14_gram79_right_eq box17156_14_gram80_checked box17156_14_gram81_checked

def box17156_14_gram75 : Tree 12 := .split 15 0xa672a2719460712071647064705274325132503282314321402173203210 1 6 (-109985226354601) box17156_14_gram76 box17156_14_gram79
private theorem box17156_14_gram75_checked : box17156_14_gram75.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram75_run box17156_14_gram75_left_eq box17156_14_gram75_right_eq box17156_14_gram76_checked box17156_14_gram79_checked

private def box17156_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram74_right.bind (run row17156Orientation.signs 28 0x7120b2a4a271ba61b1a6a164716474327032a6717321213073207120321071647064b2437432732143214021213032107162213042103210))).map Grid.toRows)
private def box17156_14_gram82_run0 : Option (Grid 12) := box17156_14_gram82_run0Rows.map Grid.ofRows
private theorem box17156_14_gram82_run0_eq : (box17156_14_gram74_right.bind (run row17156Orientation.signs 28 0x7120b2a4a271ba61b1a6a164716474327032a6717321213073207120321071647064b2437432732143214021213032107162213042103210)) = box17156_14_gram82_run0 := by decide +kernel

private theorem box17156_14_gram82_run : box17156_14_gram74_right.bind (run row17156Orientation.signs 28 0x7120b2a4a271ba61b1a6a164716474327032a6717321213073207120321071647064b2437432732143214021213032107162213042103210) = box17156_14_gram82_run0 :=
  box17156_14_gram82_run0_eq

private def box17156_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram82_run0 0 0 1 6 (-109985226354601) false).map Grid.toRows)
private def box17156_14_gram82_left : Option (Grid 12) := box17156_14_gram82_leftRows.map Grid.ofRows
private theorem box17156_14_gram82_left_eq : splitChild? row17156Orientation.signs box17156_14_gram82_run0 0 0 1 6 (-109985226354601) false = box17156_14_gram82_left := by decide +kernel

private def box17156_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram82_run0 0 0 1 6 (-109985226354601) true).map Grid.toRows)
private def box17156_14_gram82_right : Option (Grid 12) := box17156_14_gram82_rightRows.map Grid.ofRows
private theorem box17156_14_gram82_right_eq : splitChild? row17156Orientation.signs box17156_14_gram82_run0 0 0 1 6 (-109985226354601) true = box17156_14_gram82_right := by decide +kernel

private def box17156_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram82_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_14_gram83_run0 : Option (Grid 12) := box17156_14_gram83_run0Rows.map Grid.ofRows
private theorem box17156_14_gram83_run0_eq : (box17156_14_gram82_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_14_gram83_run0 := by decide +kernel

private theorem box17156_14_gram83_run : box17156_14_gram82_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_14_gram83_run0 :=
  box17156_14_gram83_run0_eq

def box17156_14_gram83 : Tree 12 := .close 1 0x6021
private theorem box17156_14_gram83_checked : box17156_14_gram83.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram83_run (by decide +kernel)

private def box17156_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram82_right.bind (run row17156Orientation.signs 11 0x10b8b1a4a164a671ba61a1b4a1647164b142b132a671))).map Grid.toRows)
private def box17156_14_gram84_run0 : Option (Grid 12) := box17156_14_gram84_run0Rows.map Grid.ofRows
private theorem box17156_14_gram84_run0_eq : (box17156_14_gram82_right.bind (run row17156Orientation.signs 11 0x10b8b1a4a164a671ba61a1b4a1647164b142b132a671)) = box17156_14_gram84_run0 := by decide +kernel

private theorem box17156_14_gram84_run : box17156_14_gram82_right.bind (run row17156Orientation.signs 11 0x10b8b1a4a164a671ba61a1b4a1647164b142b132a671) = box17156_14_gram84_run0 :=
  box17156_14_gram84_run0_eq

def box17156_14_gram84 : Tree 12 := .close 11 0x10b8b1a4a164a671ba61a1b4a1647164b142b132a671
private theorem box17156_14_gram84_checked : box17156_14_gram84.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram84_run (by decide +kernel)

def box17156_14_gram82 : Tree 12 := .split 28 0x7120b2a4a271ba61b1a6a164716474327032a6717321213073207120321071647064b2437432732143214021213032107162213042103210 1 6 (-109985226354601) box17156_14_gram83 box17156_14_gram84
private theorem box17156_14_gram82_checked : box17156_14_gram82.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram82_run box17156_14_gram82_left_eq box17156_14_gram82_right_eq box17156_14_gram83_checked box17156_14_gram84_checked

def box17156_14_gram74 : Tree 12 := .split 0 0x0 1 2 (95721684363151) box17156_14_gram75 box17156_14_gram82
private theorem box17156_14_gram74_checked : box17156_14_gram74.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram74_run box17156_14_gram74_left_eq box17156_14_gram74_right_eq box17156_14_gram75_checked box17156_14_gram82_checked

private def box17156_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram73_right.bind (run row17156Orientation.signs 14 0x10b8b1a4a164a672ba61b1a6a276a164a672a276a672a276a672a641))).map Grid.toRows)
private def box17156_14_gram85_run0 : Option (Grid 12) := box17156_14_gram85_run0Rows.map Grid.ofRows
private theorem box17156_14_gram85_run0_eq : (box17156_14_gram73_right.bind (run row17156Orientation.signs 14 0x10b8b1a4a164a672ba61b1a6a276a164a672a276a672a276a672a641)) = box17156_14_gram85_run0 := by decide +kernel

private theorem box17156_14_gram85_run : box17156_14_gram73_right.bind (run row17156Orientation.signs 14 0x10b8b1a4a164a672ba61b1a6a276a164a672a276a672a276a672a641) = box17156_14_gram85_run0 :=
  box17156_14_gram85_run0_eq

def box17156_14_gram85 : Tree 12 := .close 14 0x10b8b1a4a164a672ba61b1a6a276a164a672a276a672a276a672a641
private theorem box17156_14_gram85_checked : box17156_14_gram85.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram85_run (by decide +kernel)

def box17156_14_gram73 : Tree 12 := .split 4 0xa276a672a276a641 1 6 (-98946982422611) box17156_14_gram74 box17156_14_gram85
private theorem box17156_14_gram73_checked : box17156_14_gram73.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram73_run box17156_14_gram73_left_eq box17156_14_gram73_right_eq box17156_14_gram74_checked box17156_14_gram85_checked

private def box17156_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram72_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_14_gram86_run0 : Option (Grid 12) := box17156_14_gram86_run0Rows.map Grid.ofRows
private theorem box17156_14_gram86_run0_eq : (box17156_14_gram72_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_14_gram86_run0 := by decide +kernel

private theorem box17156_14_gram86_run : box17156_14_gram72_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_14_gram86_run0 :=
  box17156_14_gram86_run0_eq

def box17156_14_gram86 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_14_gram86_checked : box17156_14_gram86.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram86_run (by decide +kernel)

def box17156_14_gram72 : Tree 12 := .split 5 0x21303210514221303210 1 6 (-76870494558632) box17156_14_gram73 box17156_14_gram86
private theorem box17156_14_gram72_checked : box17156_14_gram72.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram72_run box17156_14_gram72_left_eq box17156_14_gram72_right_eq box17156_14_gram73_checked box17156_14_gram86_checked

def box17156_14_gram54 : Tree 12 := .split 0 0x0 1 2 (82542570343543) box17156_14_gram55 box17156_14_gram72
theorem box17156_14_gram54_checked : box17156_14_gram54.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram54_run box17156_14_gram54_left_eq box17156_14_gram54_right_eq box17156_14_gram55_checked box17156_14_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
