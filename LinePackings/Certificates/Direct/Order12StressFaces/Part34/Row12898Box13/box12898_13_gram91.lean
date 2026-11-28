module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

/-! # Gram checks for row 12898 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram37_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_13_gram91_run0 : Option (Grid 12) := box12898_13_gram91_run0Rows.map Grid.ofRows
private theorem box12898_13_gram91_run0_eq : (box12898_13_gram37_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_13_gram91_run0 := by decide +kernel

private theorem box12898_13_gram91_run : box12898_13_gram37_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_13_gram91_run0 :=
  box12898_13_gram91_run0_eq

private def box12898_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram91_run0 0 0 7 8 (142828413718245) false).map Grid.toRows)
private def box12898_13_gram91_left : Option (Grid 12) := box12898_13_gram91_leftRows.map Grid.ofRows
private theorem box12898_13_gram91_left_eq : splitChild? row12898Orientation.signs box12898_13_gram91_run0 0 0 7 8 (142828413718245) false = box12898_13_gram91_left := by decide +kernel

private def box12898_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram91_run0 0 0 7 8 (142828413718245) true).map Grid.toRows)
private def box12898_13_gram91_right : Option (Grid 12) := box12898_13_gram91_rightRows.map Grid.ofRows
private theorem box12898_13_gram91_right_eq : splitChild? row12898Orientation.signs box12898_13_gram91_run0 0 0 7 8 (142828413718245) true = box12898_13_gram91_right := by decide +kernel

private theorem box12898_13_gram92_run : box12898_13_gram91_left.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram91_left :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram91_left

private def box12898_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram91_left 0 0 6 7 (95661427252294) false).map Grid.toRows)
private def box12898_13_gram92_left : Option (Grid 12) := box12898_13_gram92_leftRows.map Grid.ofRows
private theorem box12898_13_gram92_left_eq : splitChild? row12898Orientation.signs box12898_13_gram91_left 0 0 6 7 (95661427252294) false = box12898_13_gram92_left := by decide +kernel

private def box12898_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram91_left 0 0 6 7 (95661427252294) true).map Grid.toRows)
private def box12898_13_gram92_right : Option (Grid 12) := box12898_13_gram92_rightRows.map Grid.ofRows
private theorem box12898_13_gram92_right_eq : splitChild? row12898Orientation.signs box12898_13_gram91_left 0 0 6 7 (95661427252294) true = box12898_13_gram92_right := by decide +kernel

private theorem box12898_13_gram93_run : box12898_13_gram92_left.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram92_left :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram92_left

private def box12898_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram92_left 0 0 7 8 (130019666197732) false).map Grid.toRows)
private def box12898_13_gram93_left : Option (Grid 12) := box12898_13_gram93_leftRows.map Grid.ofRows
private theorem box12898_13_gram93_left_eq : splitChild? row12898Orientation.signs box12898_13_gram92_left 0 0 7 8 (130019666197732) false = box12898_13_gram93_left := by decide +kernel

private def box12898_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram92_left 0 0 7 8 (130019666197732) true).map Grid.toRows)
private def box12898_13_gram93_right : Option (Grid 12) := box12898_13_gram93_rightRows.map Grid.ofRows
private theorem box12898_13_gram93_right_eq : splitChild? row12898Orientation.signs box12898_13_gram92_left 0 0 7 8 (130019666197732) true = box12898_13_gram93_right := by decide +kernel

private def box12898_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram93_left.bind (run row12898Orientation.signs 5 0x918393b6b687b3878173))).map Grid.toRows)
private def box12898_13_gram94_run0 : Option (Grid 12) := box12898_13_gram94_run0Rows.map Grid.ofRows
private theorem box12898_13_gram94_run0_eq : (box12898_13_gram93_left.bind (run row12898Orientation.signs 5 0x918393b6b687b3878173)) = box12898_13_gram94_run0 := by decide +kernel

private theorem box12898_13_gram94_run : box12898_13_gram93_left.bind (run row12898Orientation.signs 5 0x918393b6b687b3878173) = box12898_13_gram94_run0 :=
  box12898_13_gram94_run0_eq

private def box12898_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram94_run0 0 0 6 7 (84331571393966) false).map Grid.toRows)
private def box12898_13_gram94_left : Option (Grid 12) := box12898_13_gram94_leftRows.map Grid.ofRows
private theorem box12898_13_gram94_left_eq : splitChild? row12898Orientation.signs box12898_13_gram94_run0 0 0 6 7 (84331571393966) false = box12898_13_gram94_left := by decide +kernel

private def box12898_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram94_run0 0 0 6 7 (84331571393966) true).map Grid.toRows)
private def box12898_13_gram94_right : Option (Grid 12) := box12898_13_gram94_rightRows.map Grid.ofRows
private theorem box12898_13_gram94_right_eq : splitChild? row12898Orientation.signs box12898_13_gram94_run0 0 0 6 7 (84331571393966) true = box12898_13_gram94_right := by decide +kernel

private def box12898_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram94_left.bind (run row12898Orientation.signs 32 0x60212130321061a771a621a6a17661326032a261a2316031213061203210a276217672632130321021767263213032102176603161a76198917697836198729581a39786a376))).map Grid.toRows)
private def box12898_13_gram95_run0 : Option (Grid 12) := box12898_13_gram95_run0Rows.map Grid.ofRows
private theorem box12898_13_gram95_run0_eq : (box12898_13_gram94_left.bind (run row12898Orientation.signs 32 0x60212130321061a771a621a6a17661326032a261a2316031213061203210a276217672632130321021767263213032102176603161a76198917697836198729581a39786a376)) = box12898_13_gram95_run0 := by decide +kernel

private def box12898_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram95_run0.bind (run row12898Orientation.signs 3 0x602121303210))).map Grid.toRows)
private def box12898_13_gram95_run32 : Option (Grid 12) := box12898_13_gram95_run32Rows.map Grid.ofRows
private theorem box12898_13_gram95_run32_eq : (box12898_13_gram95_run0.bind (run row12898Orientation.signs 3 0x602121303210)) = box12898_13_gram95_run32 := by decide +kernel

private theorem box12898_13_gram95_run : box12898_13_gram94_left.bind (run row12898Orientation.signs 35 0x60212130321061a771a621a6a17661326032a261a2316031213061203210a276217672632130321021767263213032102176603161a76198917697836198729581a39786a376) = box12898_13_gram95_run32 :=
  run_from_eq row12898Orientation.signs 32 3 0x60212130321061a771a621a6a17661326032a261a2316031213061203210a276217672632130321021767263213032102176603161a76198917697836198729581a39786a376 box12898_13_gram95_run0_eq (box12898_13_gram95_run32_eq)

def box12898_13_gram95 : Tree 12 := .close 35 0x60212130321061a771a621a6a17661326032a261a2316031213061203210a276217672632130321021767263213032102176603161a76198917697836198729581a39786a376
private theorem box12898_13_gram95_checked : box12898_13_gram95.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram95_run (by decide +kernel)

private def box12898_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram94_right.bind (run row12898Orientation.signs 32 0xb621b1602130321061a771a621a6a276a176a194b073b16360327081a231213032106198a3b781972197ba879187ba96a976729581a3a983b68763876187a9869786a876a3767263))).map Grid.toRows)
private def box12898_13_gram96_run0 : Option (Grid 12) := box12898_13_gram96_run0Rows.map Grid.ofRows
private theorem box12898_13_gram96_run0_eq : (box12898_13_gram94_right.bind (run row12898Orientation.signs 32 0xb621b1602130321061a771a621a6a276a176a194b073b16360327081a231213032106198a3b781972197ba879187ba96a976729581a3a983b68763876187a9869786a876a3767263)) = box12898_13_gram96_run0 := by decide +kernel

private def box12898_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram96_run0.bind (run row12898Orientation.signs 4 0xb621b16021303210))).map Grid.toRows)
private def box12898_13_gram96_run32 : Option (Grid 12) := box12898_13_gram96_run32Rows.map Grid.ofRows
private theorem box12898_13_gram96_run32_eq : (box12898_13_gram96_run0.bind (run row12898Orientation.signs 4 0xb621b16021303210)) = box12898_13_gram96_run32 := by decide +kernel

private theorem box12898_13_gram96_run : box12898_13_gram94_right.bind (run row12898Orientation.signs 36 0xb621b1602130321061a771a621a6a276a176a194b073b16360327081a231213032106198a3b781972197ba879187ba96a976729581a3a983b68763876187a9869786a876a3767263) = box12898_13_gram96_run32 :=
  run_from_eq row12898Orientation.signs 32 4 0xb621b1602130321061a771a621a6a276a176a194b073b16360327081a231213032106198a3b781972197ba879187ba96a976729581a3a983b68763876187a9869786a876a3767263 box12898_13_gram96_run0_eq (box12898_13_gram96_run32_eq)

def box12898_13_gram96 : Tree 12 := .close 36 0xb621b1602130321061a771a621a6a276a176a194b073b16360327081a231213032106198a3b781972197ba879187ba96a976729581a3a983b68763876187a9869786a876a3767263
private theorem box12898_13_gram96_checked : box12898_13_gram96.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram96_run (by decide +kernel)

def box12898_13_gram94 : Tree 12 := .split 5 0x918393b6b687b3878173 6 7 (84331571393966) box12898_13_gram95 box12898_13_gram96
private theorem box12898_13_gram94_checked : box12898_13_gram94.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram94_run box12898_13_gram94_left_eq box12898_13_gram94_right_eq box12898_13_gram95_checked box12898_13_gram96_checked

private def box12898_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram93_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_13_gram97_run0 : Option (Grid 12) := box12898_13_gram97_run0Rows.map Grid.ofRows
private theorem box12898_13_gram97_run0_eq : (box12898_13_gram93_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_13_gram97_run0 := by decide +kernel

private theorem box12898_13_gram97_run : box12898_13_gram93_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_13_gram97_run0 :=
  box12898_13_gram97_run0_eq

def box12898_13_gram97 : Tree 12 := .close 1 0x8076
private theorem box12898_13_gram97_checked : box12898_13_gram97.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram97_run (by decide +kernel)

def box12898_13_gram93 : Tree 12 := .split 0 0x0 7 8 (130019666197732) box12898_13_gram94 box12898_13_gram97
private theorem box12898_13_gram93_checked : box12898_13_gram93.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram93_run box12898_13_gram93_left_eq box12898_13_gram93_right_eq box12898_13_gram94_checked box12898_13_gram97_checked

private def box12898_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram92_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_13_gram98_run0 : Option (Grid 12) := box12898_13_gram98_run0Rows.map Grid.ofRows
private theorem box12898_13_gram98_run0_eq : (box12898_13_gram92_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_13_gram98_run0 := by decide +kernel

private theorem box12898_13_gram98_run : box12898_13_gram92_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_13_gram98_run0 :=
  box12898_13_gram98_run0_eq

def box12898_13_gram98 : Tree 12 := .close 1 0x8076
private theorem box12898_13_gram98_checked : box12898_13_gram98.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram98_run (by decide +kernel)

def box12898_13_gram92 : Tree 12 := .split 0 0x0 6 7 (95661427252294) box12898_13_gram93 box12898_13_gram98
private theorem box12898_13_gram92_checked : box12898_13_gram92.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram91_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram92_run box12898_13_gram92_left_eq box12898_13_gram92_right_eq box12898_13_gram93_checked box12898_13_gram98_checked

private def box12898_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram91_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_13_gram99_run0 : Option (Grid 12) := box12898_13_gram99_run0Rows.map Grid.ofRows
private theorem box12898_13_gram99_run0_eq : (box12898_13_gram91_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_13_gram99_run0 := by decide +kernel

private theorem box12898_13_gram99_run : box12898_13_gram91_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_13_gram99_run0 :=
  box12898_13_gram99_run0_eq

def box12898_13_gram99 : Tree 12 := .close 1 0x8076
private theorem box12898_13_gram99_checked : box12898_13_gram99.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram99_run (by decide +kernel)

def box12898_13_gram91 : Tree 12 := .split 2 0x61737263 7 8 (142828413718245) box12898_13_gram92 box12898_13_gram99
theorem box12898_13_gram91_checked : box12898_13_gram91.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram91_run box12898_13_gram91_left_eq box12898_13_gram91_right_eq box12898_13_gram92_checked box12898_13_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
