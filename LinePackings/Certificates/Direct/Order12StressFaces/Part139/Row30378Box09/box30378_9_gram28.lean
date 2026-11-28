module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09.Bounds

/-! # Gram checks for row 30378 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram10_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_9_gram28_run0 : Option (Grid 12) := box30378_9_gram28_run0Rows.map Grid.ofRows
private theorem box30378_9_gram28_run0_eq : (box30378_9_gram10_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_9_gram28_run0 := by decide +kernel

private theorem box30378_9_gram28_run : box30378_9_gram10_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_9_gram28_run0 :=
  box30378_9_gram28_run0_eq

private def box30378_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram28_run0 0 0 7 8 (186269186819923) false).map Grid.toRows)
private def box30378_9_gram28_left : Option (Grid 12) := box30378_9_gram28_leftRows.map Grid.ofRows
private theorem box30378_9_gram28_left_eq : splitChild? row30378Orientation.signs box30378_9_gram28_run0 0 0 7 8 (186269186819923) false = box30378_9_gram28_left := by decide +kernel

private def box30378_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram28_run0 0 0 7 8 (186269186819923) true).map Grid.toRows)
private def box30378_9_gram28_right : Option (Grid 12) := box30378_9_gram28_rightRows.map Grid.ofRows
private theorem box30378_9_gram28_right_eq : splitChild? row30378Orientation.signs box30378_9_gram28_run0 0 0 7 8 (186269186819923) true = box30378_9_gram28_right := by decide +kernel

private def box30378_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram28_left.bind (run row30378Orientation.signs 9 0x98a7978375a898a7a597a08375b8a3879783))).map Grid.toRows)
private def box30378_9_gram29_run0 : Option (Grid 12) := box30378_9_gram29_run0Rows.map Grid.ofRows
private theorem box30378_9_gram29_run0_eq : (box30378_9_gram28_left.bind (run row30378Orientation.signs 9 0x98a7978375a898a7a597a08375b8a3879783)) = box30378_9_gram29_run0 := by decide +kernel

private theorem box30378_9_gram29_run : box30378_9_gram28_left.bind (run row30378Orientation.signs 9 0x98a7978375a898a7a597a08375b8a3879783) = box30378_9_gram29_run0 :=
  box30378_9_gram29_run0_eq

private def box30378_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram29_run0 0 0 7 11 (43448965657655) false).map Grid.toRows)
private def box30378_9_gram29_left : Option (Grid 12) := box30378_9_gram29_leftRows.map Grid.ofRows
private theorem box30378_9_gram29_left_eq : splitChild? row30378Orientation.signs box30378_9_gram29_run0 0 0 7 11 (43448965657655) false = box30378_9_gram29_left := by decide +kernel

private def box30378_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram29_run0 0 0 7 11 (43448965657655) true).map Grid.toRows)
private def box30378_9_gram29_right : Option (Grid 12) := box30378_9_gram29_rightRows.map Grid.ofRows
private theorem box30378_9_gram29_right_eq : splitChild? row30378Orientation.signs box30378_9_gram29_run0 0 0 7 11 (43448965657655) true = box30378_9_gram29_right := by decide +kernel

private def box30378_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram29_left.bind (run row30378Orientation.signs 14 0x718661303120215332606082809363a79086a6b796b786b798a79783))).map Grid.toRows)
private def box30378_9_gram30_run0 : Option (Grid 12) := box30378_9_gram30_run0Rows.map Grid.ofRows
private theorem box30378_9_gram30_run0_eq : (box30378_9_gram29_left.bind (run row30378Orientation.signs 14 0x718661303120215332606082809363a79086a6b796b786b798a79783)) = box30378_9_gram30_run0 := by decide +kernel

private theorem box30378_9_gram30_run : box30378_9_gram29_left.bind (run row30378Orientation.signs 14 0x718661303120215332606082809363a79086a6b796b786b798a79783) = box30378_9_gram30_run0 :=
  box30378_9_gram30_run0_eq

private def box30378_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram30_run0 0 0 7 8 (176190126288888) false).map Grid.toRows)
private def box30378_9_gram30_left : Option (Grid 12) := box30378_9_gram30_leftRows.map Grid.ofRows
private theorem box30378_9_gram30_left_eq : splitChild? row30378Orientation.signs box30378_9_gram30_run0 0 0 7 8 (176190126288888) false = box30378_9_gram30_left := by decide +kernel

private def box30378_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram30_run0 0 0 7 8 (176190126288888) true).map Grid.toRows)
private def box30378_9_gram30_right : Option (Grid 12) := box30378_9_gram30_rightRows.map Grid.ofRows
private theorem box30378_9_gram30_right_eq : splitChild? row30378Orientation.signs box30378_9_gram30_run0 0 0 7 8 (176190126288888) true = box30378_9_gram30_right := by decide +kernel

private def box30378_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram30_left.bind (run row30378Orientation.signs 32 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b07680736082a0b170514051a1b071b071ba74a954977086b0a38093509397836082a0b1a051a1b074ba74a995b8a1b798a7b4979086b076809397837083a0636082a05171b0b4a996b795b7a1b798a763a7a597b076b09380935093a9839783715395b875b853b875a8b3a8a6b786b7a5b798a7ba87b387a3876387708697837083))).map Grid.toRows)
private def box30378_9_gram31_run0 : Option (Grid 12) := box30378_9_gram31_run0Rows.map Grid.ofRows
private theorem box30378_9_gram31_run0_eq : (box30378_9_gram30_left.bind (run row30378Orientation.signs 32 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b07680736082a0b170514051a1b071b071ba74a954977086b0a38093509397836082a0b1a051a1b074ba74a995b8a1b798a7b4979086b076809397837083a0636082a05171b0b4a996b795b7a1b798a763a7a597b076b09380935093a9839783715395b875b853b875a8b3a8a6b786b7a5b798a7ba87b387a3876387708697837083)) = box30378_9_gram31_run0 := by decide +kernel

private def box30378_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram31_run0.bind (run row30378Orientation.signs 32 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b07680736082a0b170514051a1b071b071ba74a954977086b0a38093509397836082a0b1a051a1b074ba74a995b8a1b798a7b4979086b076809397837083a0636082))).map Grid.toRows)
private def box30378_9_gram31_run32 : Option (Grid 12) := box30378_9_gram31_run32Rows.map Grid.ofRows
private theorem box30378_9_gram31_run32_eq : (box30378_9_gram31_run0.bind (run row30378Orientation.signs 32 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b07680736082a0b170514051a1b071b071ba74a954977086b0a38093509397836082a0b1a051a1b074ba74a995b8a1b798a7b4979086b076809397837083a0636082)) = box30378_9_gram31_run32 := by decide +kernel

private def box30378_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram31_run32.bind (run row30378Orientation.signs 13 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b076))).map Grid.toRows)
private def box30378_9_gram31_run64 : Option (Grid 12) := box30378_9_gram31_run64Rows.map Grid.ofRows
private theorem box30378_9_gram31_run64_eq : (box30378_9_gram31_run32.bind (run row30378Orientation.signs 13 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b076)) = box30378_9_gram31_run64 := by decide +kernel

private theorem box30378_9_gram31_run : box30378_9_gram30_left.bind (run row30378Orientation.signs 77 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b07680736082a0b170514051a1b071b071ba74a954977086b0a38093509397836082a0b1a051a1b074ba74a995b8a1b798a7b4979086b076809397837083a0636082a05171b0b4a996b795b7a1b798a763a7a597b076b09380935093a9839783715395b875b853b875a8b3a8a6b786b7a5b798a7ba87b387a3876387708697837083) = box30378_9_gram31_run64 :=
  run_from_eq row30378Orientation.signs 32 45 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b07680736082a0b170514051a1b071b071ba74a954977086b0a38093509397836082a0b1a051a1b074ba74a995b8a1b798a7b4979086b076809397837083a0636082a05171b0b4a996b795b7a1b798a763a7a597b076b09380935093a9839783715395b875b853b875a8b3a8a6b786b7a5b798a7ba87b387a3876387708697837083 box30378_9_gram31_run0_eq (run_from_eq row30378Orientation.signs 32 13 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b07680736082a0b170514051a1b071b071ba74a954977086b0a38093509397836082a0b1a051a1b074ba74a995b8a1b798a7b4979086b076809397837083a0636082 box30378_9_gram31_run32_eq (box30378_9_gram31_run64_eq))

def box30378_9_gram31 : Tree 12 := .close 77 0x60a36082a041a1b0ba80a680638040b7b497b087a0877086b07680736082a0b170514051a1b071b071ba74a954977086b0a38093509397836082a0b1a051a1b074ba74a995b8a1b798a7b4979086b076809397837083a0636082a05171b0b4a996b795b7a1b798a763a7a597b076b09380935093a9839783715395b875b853b875a8b3a8a6b786b7a5b798a7ba87b387a3876387708697837083
private theorem box30378_9_gram31_checked : box30378_9_gram31.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box30378_9_gram31_run (by decide +kernel)

private def box30378_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram30_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_9_gram32_run0 : Option (Grid 12) := box30378_9_gram32_run0Rows.map Grid.ofRows
private theorem box30378_9_gram32_run0_eq : (box30378_9_gram30_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_9_gram32_run0 := by decide +kernel

private theorem box30378_9_gram32_run : box30378_9_gram30_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_9_gram32_run0 :=
  box30378_9_gram32_run0_eq

def box30378_9_gram32 : Tree 12 := .close 1 0x8076
private theorem box30378_9_gram32_checked : box30378_9_gram32.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box30378_9_gram32_run (by decide +kernel)

def box30378_9_gram30 : Tree 12 := .split 14 0x718661303120215332606082809363a79086a6b796b786b798a79783 7 8 (176190126288888) box30378_9_gram31 box30378_9_gram32
private theorem box30378_9_gram30_checked : box30378_9_gram30.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box30378_9_gram30_run box30378_9_gram30_left_eq box30378_9_gram30_right_eq box30378_9_gram31_checked box30378_9_gram32_checked

private def box30378_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram29_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_9_gram33_run0 : Option (Grid 12) := box30378_9_gram33_run0Rows.map Grid.ofRows
private theorem box30378_9_gram33_run0_eq : (box30378_9_gram29_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_9_gram33_run0 := by decide +kernel

private theorem box30378_9_gram33_run : box30378_9_gram29_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_9_gram33_run0 :=
  box30378_9_gram33_run0_eq

def box30378_9_gram33 : Tree 12 := .close 1 0xb087
private theorem box30378_9_gram33_checked : box30378_9_gram33.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box30378_9_gram33_run (by decide +kernel)

def box30378_9_gram29 : Tree 12 := .split 9 0x98a7978375a898a7a597a08375b8a3879783 7 11 (43448965657655) box30378_9_gram30 box30378_9_gram33
private theorem box30378_9_gram29_checked : box30378_9_gram29.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box30378_9_gram29_run box30378_9_gram29_left_eq box30378_9_gram29_right_eq box30378_9_gram30_checked box30378_9_gram33_checked

private def box30378_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram28_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_9_gram34_run0 : Option (Grid 12) := box30378_9_gram34_run0Rows.map Grid.ofRows
private theorem box30378_9_gram34_run0_eq : (box30378_9_gram28_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_9_gram34_run0 := by decide +kernel

private theorem box30378_9_gram34_run : box30378_9_gram28_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_9_gram34_run0 :=
  box30378_9_gram34_run0_eq

def box30378_9_gram34 : Tree 12 := .close 1 0x8076
private theorem box30378_9_gram34_checked : box30378_9_gram34.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box30378_9_gram34_run (by decide +kernel)

def box30378_9_gram28 : Tree 12 := .split 1 0x98b7 7 8 (186269186819923) box30378_9_gram29 box30378_9_gram34
theorem box30378_9_gram28_checked : box30378_9_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box30378_9_gram28_run box30378_9_gram28_left_eq box30378_9_gram28_right_eq box30378_9_gram29_checked box30378_9_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
