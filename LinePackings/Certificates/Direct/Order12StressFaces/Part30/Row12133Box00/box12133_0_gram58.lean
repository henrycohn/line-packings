module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

/-! # Gram checks for row 12133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram57_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_0_gram58_run0 : Option (Grid 12) := box12133_0_gram58_run0Rows.map Grid.ofRows
private theorem box12133_0_gram58_run0_eq : (box12133_0_gram57_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_0_gram58_run0 := by decide +kernel

private theorem box12133_0_gram58_run : box12133_0_gram57_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_0_gram58_run0 :=
  box12133_0_gram58_run0_eq

private def box12133_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram58_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram58_left : Option (Grid 12) := box12133_0_gram58_leftRows.map Grid.ofRows
private theorem box12133_0_gram58_left_eq : splitChild? row12133Orientation.signs box12133_0_gram58_run0 0 0 4 8 (53233834805465) false = box12133_0_gram58_left := by decide +kernel

private def box12133_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram58_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram58_right : Option (Grid 12) := box12133_0_gram58_rightRows.map Grid.ofRows
private theorem box12133_0_gram58_right_eq : splitChild? row12133Orientation.signs box12133_0_gram58_run0 0 0 4 8 (53233834805465) true = box12133_0_gram58_right := by decide +kernel

private def box12133_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram58_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_0_gram59_run0 : Option (Grid 12) := box12133_0_gram59_run0Rows.map Grid.ofRows
private theorem box12133_0_gram59_run0_eq : (box12133_0_gram58_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_0_gram59_run0 := by decide +kernel

private theorem box12133_0_gram59_run : box12133_0_gram58_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_0_gram59_run0 :=
  box12133_0_gram59_run0_eq

private def box12133_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram59_run0 0 0 1 10 (37428308195352) false).map Grid.toRows)
private def box12133_0_gram59_left : Option (Grid 12) := box12133_0_gram59_leftRows.map Grid.ofRows
private theorem box12133_0_gram59_left_eq : splitChild? row12133Orientation.signs box12133_0_gram59_run0 0 0 1 10 (37428308195352) false = box12133_0_gram59_left := by decide +kernel

private def box12133_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram59_run0 0 0 1 10 (37428308195352) true).map Grid.toRows)
private def box12133_0_gram59_right : Option (Grid 12) := box12133_0_gram59_rightRows.map Grid.ofRows
private theorem box12133_0_gram59_right_eq : splitChild? row12133Orientation.signs box12133_0_gram59_run0 0 0 1 10 (37428308195352) true = box12133_0_gram59_right := by decide +kernel

private def box12133_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram59_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_0_gram60_run0 : Option (Grid 12) := box12133_0_gram60_run0Rows.map Grid.ofRows
private theorem box12133_0_gram60_run0_eq : (box12133_0_gram59_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_0_gram60_run0 := by decide +kernel

private theorem box12133_0_gram60_run : box12133_0_gram59_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_0_gram60_run0 :=
  box12133_0_gram60_run0_eq

private def box12133_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram60_run0 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram60_left : Option (Grid 12) := box12133_0_gram60_leftRows.map Grid.ofRows
private theorem box12133_0_gram60_left_eq : splitChild? row12133Orientation.signs box12133_0_gram60_run0 0 0 1 8 (134529856135711) false = box12133_0_gram60_left := by decide +kernel

private def box12133_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram60_run0 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram60_right : Option (Grid 12) := box12133_0_gram60_rightRows.map Grid.ofRows
private theorem box12133_0_gram60_right_eq : splitChild? row12133Orientation.signs box12133_0_gram60_run0 0 0 1 8 (134529856135711) true = box12133_0_gram60_right := by decide +kernel

private def box12133_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram60_left.bind (run row12133Orientation.signs 11 0x32404210213032404210213032404210438140818031))).map Grid.toRows)
private def box12133_0_gram61_run0 : Option (Grid 12) := box12133_0_gram61_run0Rows.map Grid.ofRows
private theorem box12133_0_gram61_run0_eq : (box12133_0_gram60_left.bind (run row12133Orientation.signs 11 0x32404210213032404210213032404210438140818031)) = box12133_0_gram61_run0 := by decide +kernel

private theorem box12133_0_gram61_run : box12133_0_gram60_left.bind (run row12133Orientation.signs 11 0x32404210213032404210213032404210438140818031) = box12133_0_gram61_run0 :=
  box12133_0_gram61_run0_eq

private def box12133_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram61_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram61_left : Option (Grid 12) := box12133_0_gram61_leftRows.map Grid.ofRows
private theorem box12133_0_gram61_left_eq : splitChild? row12133Orientation.signs box12133_0_gram61_run0 0 0 4 8 (33421856439687) false = box12133_0_gram61_left := by decide +kernel

private def box12133_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram61_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram61_right : Option (Grid 12) := box12133_0_gram61_rightRows.map Grid.ofRows
private theorem box12133_0_gram61_right_eq : splitChild? row12133Orientation.signs box12133_0_gram61_run0 0 0 4 8 (33421856439687) true = box12133_0_gram61_right := by decide +kernel

private def box12133_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram61_left.bind (run row12133Orientation.signs 32 0xa285a871a271824021402130421072b642b387b1b231b721324021304210321021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918443814081a8412130))).map Grid.toRows)
private def box12133_0_gram62_run0 : Option (Grid 12) := box12133_0_gram62_run0Rows.map Grid.ofRows
private theorem box12133_0_gram62_run0_eq : (box12133_0_gram61_left.bind (run row12133Orientation.signs 32 0xa285a871a271824021402130421072b642b387b1b231b721324021304210321021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918443814081a8412130)) = box12133_0_gram62_run0 := by decide +kernel

private def box12133_0_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram62_run0.bind (run row12133Orientation.signs 8 0xa285a871a271824021402130421072b6))).map Grid.toRows)
private def box12133_0_gram62_run32 : Option (Grid 12) := box12133_0_gram62_run32Rows.map Grid.ofRows
private theorem box12133_0_gram62_run32_eq : (box12133_0_gram62_run0.bind (run row12133Orientation.signs 8 0xa285a871a271824021402130421072b6)) = box12133_0_gram62_run32 := by decide +kernel

private theorem box12133_0_gram62_run : box12133_0_gram61_left.bind (run row12133Orientation.signs 40 0xa285a871a271824021402130421072b642b387b1b231b721324021304210321021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918443814081a8412130) = box12133_0_gram62_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xa285a871a271824021402130421072b642b387b1b231b721324021304210321021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918443814081a8412130 box12133_0_gram62_run0_eq (box12133_0_gram62_run32_eq)

def box12133_0_gram62 : Tree 12 := .close 40 0xa285a871a271824021402130421072b642b387b1b231b721324021304210321021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918443814081a8412130
private theorem box12133_0_gram62_checked : box12133_0_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram61_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram62_run (by decide +kernel)

private def box12133_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram61_right.bind (run row12133Orientation.signs 18 0x103232b1b2313240214021304320b384b18442b332404210b498b398b198938443814081))).map Grid.toRows)
private def box12133_0_gram63_run0 : Option (Grid 12) := box12133_0_gram63_run0Rows.map Grid.ofRows
private theorem box12133_0_gram63_run0_eq : (box12133_0_gram61_right.bind (run row12133Orientation.signs 18 0x103232b1b2313240214021304320b384b18442b332404210b498b398b198938443814081)) = box12133_0_gram63_run0 := by decide +kernel

private theorem box12133_0_gram63_run : box12133_0_gram61_right.bind (run row12133Orientation.signs 18 0x103232b1b2313240214021304320b384b18442b332404210b498b398b198938443814081) = box12133_0_gram63_run0 :=
  box12133_0_gram63_run0_eq

def box12133_0_gram63 : Tree 12 := .close 18 0x103232b1b2313240214021304320b384b18442b332404210b498b398b198938443814081
private theorem box12133_0_gram63_checked : box12133_0_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram61_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram63_run (by decide +kernel)

def box12133_0_gram61 : Tree 12 := .split 11 0x32404210213032404210213032404210438140818031 4 8 (33421856439687) box12133_0_gram62 box12133_0_gram63
private theorem box12133_0_gram61_checked : box12133_0_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram60_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram61_run box12133_0_gram61_left_eq box12133_0_gram61_right_eq box12133_0_gram62_checked box12133_0_gram63_checked

private def box12133_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram60_right.bind (run row12133Orientation.signs 4 0x518353989381a841))).map Grid.toRows)
private def box12133_0_gram64_run0 : Option (Grid 12) := box12133_0_gram64_run0Rows.map Grid.ofRows
private theorem box12133_0_gram64_run0_eq : (box12133_0_gram60_right.bind (run row12133Orientation.signs 4 0x518353989381a841)) = box12133_0_gram64_run0 := by decide +kernel

private theorem box12133_0_gram64_run : box12133_0_gram60_right.bind (run row12133Orientation.signs 4 0x518353989381a841) = box12133_0_gram64_run0 :=
  box12133_0_gram64_run0_eq

private def box12133_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram64_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram64_left : Option (Grid 12) := box12133_0_gram64_leftRows.map Grid.ofRows
private theorem box12133_0_gram64_left_eq : splitChild? row12133Orientation.signs box12133_0_gram64_run0 0 0 4 8 (33421856439687) false = box12133_0_gram64_left := by decide +kernel

private def box12133_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram64_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram64_right : Option (Grid 12) := box12133_0_gram64_rightRows.map Grid.ofRows
private theorem box12133_0_gram64_right_eq : splitChild? row12133Orientation.signs box12133_0_gram64_run0 0 0 4 8 (33421856439687) true = box12133_0_gram64_right := by decide +kernel

private def box12133_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram64_left.bind (run row12133Orientation.signs 32 0xb07660b2b231b7212130321021b772b6b7a6b7a1ba71b271a6b772b6b7a6ba85b7a1b5a1ba71b271b231b031b39872b6b7a1ba819381ba41b731b231b498b398b198938491844381a841))).map Grid.toRows)
private def box12133_0_gram65_run0 : Option (Grid 12) := box12133_0_gram65_run0Rows.map Grid.ofRows
private theorem box12133_0_gram65_run0_eq : (box12133_0_gram64_left.bind (run row12133Orientation.signs 32 0xb07660b2b231b7212130321021b772b6b7a6b7a1ba71b271a6b772b6b7a6ba85b7a1b5a1ba71b271b231b031b39872b6b7a1ba819381ba41b731b231b498b398b198938491844381a841)) = box12133_0_gram65_run0 := by decide +kernel

private def box12133_0_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram65_run0.bind (run row12133Orientation.signs 5 0xb07660b2b231b7212130))).map Grid.toRows)
private def box12133_0_gram65_run32 : Option (Grid 12) := box12133_0_gram65_run32Rows.map Grid.ofRows
private theorem box12133_0_gram65_run32_eq : (box12133_0_gram65_run0.bind (run row12133Orientation.signs 5 0xb07660b2b231b7212130)) = box12133_0_gram65_run32 := by decide +kernel

private theorem box12133_0_gram65_run : box12133_0_gram64_left.bind (run row12133Orientation.signs 37 0xb07660b2b231b7212130321021b772b6b7a6b7a1ba71b271a6b772b6b7a6ba85b7a1b5a1ba71b271b231b031b39872b6b7a1ba819381ba41b731b231b498b398b198938491844381a841) = box12133_0_gram65_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb07660b2b231b7212130321021b772b6b7a6b7a1ba71b271a6b772b6b7a6ba85b7a1b5a1ba71b271b231b031b39872b6b7a1ba819381ba41b731b231b498b398b198938491844381a841 box12133_0_gram65_run0_eq (box12133_0_gram65_run32_eq)

def box12133_0_gram65 : Tree 12 := .close 37 0xb07660b2b231b7212130321021b772b6b7a6b7a1ba71b271a6b772b6b7a6ba85b7a1b5a1ba71b271b231b031b39872b6b7a1ba819381ba41b731b231b498b398b198938491844381a841
private theorem box12133_0_gram65_checked : box12133_0_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram64_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram65_run (by decide +kernel)

private def box12133_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram64_right.bind (run row12133Orientation.signs 32 0x821021a772b6b7a6b27682a521a5a2b1b2a172a1ba71a871a271a251b7212130321021b772b6b7a651a487b3b7a1ba71b27154b8a6b772b6b7a6ba85b7a1b5a1ba71a871b271ba51a6b772b6b7a6ba8551a487b3b7a1b5a1a87154b8a6b7ba8587b3b7a1b5a1ba71ba85ba84a871b57187b3b243b7a175a1ba41b731ba84b384b1845183b4985398b19893844381))).map Grid.toRows)
private def box12133_0_gram66_run0 : Option (Grid 12) := box12133_0_gram66_run0Rows.map Grid.ofRows
private theorem box12133_0_gram66_run0_eq : (box12133_0_gram64_right.bind (run row12133Orientation.signs 32 0x821021a772b6b7a6b27682a521a5a2b1b2a172a1ba71a871a271a251b7212130321021b772b6b7a651a487b3b7a1ba71b27154b8a6b772b6b7a6ba85b7a1b5a1ba71a871b271ba51a6b772b6b7a6ba8551a487b3b7a1b5a1a87154b8a6b7ba8587b3b7a1b5a1ba71ba85ba84a871b57187b3b243b7a175a1ba41b731ba84b384b1845183b4985398b19893844381)) = box12133_0_gram66_run0 := by decide +kernel

private def box12133_0_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram66_run0.bind (run row12133Orientation.signs 32 0x821021a772b6b7a6b27682a521a5a2b1b2a172a1ba71a871a271a251b7212130321021b772b6b7a651a487b3b7a1ba71b27154b8a6b772b6b7a6ba85b7a1b5a1ba71a871b271ba51a6b772b6b7a6))).map Grid.toRows)
private def box12133_0_gram66_run32 : Option (Grid 12) := box12133_0_gram66_run32Rows.map Grid.ofRows
private theorem box12133_0_gram66_run32_eq : (box12133_0_gram66_run0.bind (run row12133Orientation.signs 32 0x821021a772b6b7a6b27682a521a5a2b1b2a172a1ba71a871a271a251b7212130321021b772b6b7a651a487b3b7a1ba71b27154b8a6b772b6b7a6ba85b7a1b5a1ba71a871b271ba51a6b772b6b7a6)) = box12133_0_gram66_run32 := by decide +kernel

private def box12133_0_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram66_run32.bind (run row12133Orientation.signs 7 0x821021a772b6b7a6b27682a521a5))).map Grid.toRows)
private def box12133_0_gram66_run64 : Option (Grid 12) := box12133_0_gram66_run64Rows.map Grid.ofRows
private theorem box12133_0_gram66_run64_eq : (box12133_0_gram66_run32.bind (run row12133Orientation.signs 7 0x821021a772b6b7a6b27682a521a5)) = box12133_0_gram66_run64 := by decide +kernel

private theorem box12133_0_gram66_run : box12133_0_gram64_right.bind (run row12133Orientation.signs 71 0x821021a772b6b7a6b27682a521a5a2b1b2a172a1ba71a871a271a251b7212130321021b772b6b7a651a487b3b7a1ba71b27154b8a6b772b6b7a6ba85b7a1b5a1ba71a871b271ba51a6b772b6b7a6ba8551a487b3b7a1b5a1a87154b8a6b7ba8587b3b7a1b5a1ba71ba85ba84a871b57187b3b243b7a175a1ba41b731ba84b384b1845183b4985398b19893844381) = box12133_0_gram66_run64 :=
  run_from_eq row12133Orientation.signs 32 39 0x821021a772b6b7a6b27682a521a5a2b1b2a172a1ba71a871a271a251b7212130321021b772b6b7a651a487b3b7a1ba71b27154b8a6b772b6b7a6ba85b7a1b5a1ba71a871b271ba51a6b772b6b7a6ba8551a487b3b7a1b5a1a87154b8a6b7ba8587b3b7a1b5a1ba71ba85ba84a871b57187b3b243b7a175a1ba41b731ba84b384b1845183b4985398b19893844381 box12133_0_gram66_run0_eq (run_from_eq row12133Orientation.signs 32 7 0x821021a772b6b7a6b27682a521a5a2b1b2a172a1ba71a871a271a251b7212130321021b772b6b7a651a487b3b7a1ba71b27154b8a6b772b6b7a6ba85b7a1b5a1ba71a871b271ba51a6b772b6b7a6 box12133_0_gram66_run32_eq (box12133_0_gram66_run64_eq))

def box12133_0_gram66 : Tree 12 := .close 71 0x821021a772b6b7a6b27682a521a5a2b1b2a172a1ba71a871a271a251b7212130321021b772b6b7a651a487b3b7a1ba71b27154b8a6b772b6b7a6ba85b7a1b5a1ba71a871b271ba51a6b772b6b7a6ba8551a487b3b7a1b5a1a87154b8a6b7ba8587b3b7a1b5a1ba71ba85ba84a871b57187b3b243b7a175a1ba41b731ba84b384b1845183b4985398b19893844381
private theorem box12133_0_gram66_checked : box12133_0_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram64_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram66_run (by decide +kernel)

def box12133_0_gram64 : Tree 12 := .split 4 0x518353989381a841 4 8 (33421856439687) box12133_0_gram65 box12133_0_gram66
private theorem box12133_0_gram64_checked : box12133_0_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram60_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram64_run box12133_0_gram64_left_eq box12133_0_gram64_right_eq box12133_0_gram65_checked box12133_0_gram66_checked

def box12133_0_gram60 : Tree 12 := .split 1 0x42a1 1 8 (134529856135711) box12133_0_gram61 box12133_0_gram64
private theorem box12133_0_gram60_checked : box12133_0_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram60_run box12133_0_gram60_left_eq box12133_0_gram60_right_eq box12133_0_gram61_checked box12133_0_gram64_checked

private def box12133_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram59_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_0_gram67_run0 : Option (Grid 12) := box12133_0_gram67_run0Rows.map Grid.ofRows
private theorem box12133_0_gram67_run0_eq : (box12133_0_gram59_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_0_gram67_run0 := by decide +kernel

private theorem box12133_0_gram67_run : box12133_0_gram59_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_0_gram67_run0 :=
  box12133_0_gram67_run0_eq

private def box12133_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram67_run0 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram67_left : Option (Grid 12) := box12133_0_gram67_leftRows.map Grid.ofRows
private theorem box12133_0_gram67_left_eq : splitChild? row12133Orientation.signs box12133_0_gram67_run0 0 0 1 8 (134529856135711) false = box12133_0_gram67_left := by decide +kernel

private def box12133_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram67_run0 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram67_right : Option (Grid 12) := box12133_0_gram67_rightRows.map Grid.ofRows
private theorem box12133_0_gram67_right_eq : splitChild? row12133Orientation.signs box12133_0_gram67_run0 0 0 1 8 (134529856135711) true = box12133_0_gram67_right := by decide +kernel

private def box12133_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram67_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_0_gram68_run0 : Option (Grid 12) := box12133_0_gram68_run0Rows.map Grid.ofRows
private theorem box12133_0_gram68_run0_eq : (box12133_0_gram67_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_0_gram68_run0 := by decide +kernel

private theorem box12133_0_gram68_run : box12133_0_gram67_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_0_gram68_run0 :=
  box12133_0_gram68_run0_eq

private def box12133_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram68_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram68_left : Option (Grid 12) := box12133_0_gram68_leftRows.map Grid.ofRows
private theorem box12133_0_gram68_left_eq : splitChild? row12133Orientation.signs box12133_0_gram68_run0 0 0 4 8 (33421856439687) false = box12133_0_gram68_left := by decide +kernel

private def box12133_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram68_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram68_right : Option (Grid 12) := box12133_0_gram68_rightRows.map Grid.ofRows
private theorem box12133_0_gram68_right_eq : splitChild? row12133Orientation.signs box12133_0_gram68_run0 0 0 4 8 (33421856439687) true = box12133_0_gram68_right := by decide +kernel

private def box12133_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram68_left.bind (run row12133Orientation.signs 32 0xb13232b1b231b3212130321021baba85a285b5a182402130421042a5ba85b5a13240213051a954b842a5ba8551a4b5a13240421054b8ba8551a4b5a154b8ba8551a4ba71a941b731b58051b8b4985498b198b09891849084ba814081a841))).map Grid.toRows)
private def box12133_0_gram69_run0 : Option (Grid 12) := box12133_0_gram69_run0Rows.map Grid.ofRows
private theorem box12133_0_gram69_run0_eq : (box12133_0_gram68_left.bind (run row12133Orientation.signs 32 0xb13232b1b231b3212130321021baba85a285b5a182402130421042a5ba85b5a13240213051a954b842a5ba8551a4b5a13240421054b8ba8551a4b5a154b8ba8551a4ba71a941b731b58051b8b4985498b198b09891849084ba814081a841)) = box12133_0_gram69_run0 := by decide +kernel

private def box12133_0_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram69_run0.bind (run row12133Orientation.signs 15 0xb13232b1b231b3212130321021baba85a285b5a182402130421042a5ba85))).map Grid.toRows)
private def box12133_0_gram69_run32 : Option (Grid 12) := box12133_0_gram69_run32Rows.map Grid.ofRows
private theorem box12133_0_gram69_run32_eq : (box12133_0_gram69_run0.bind (run row12133Orientation.signs 15 0xb13232b1b231b3212130321021baba85a285b5a182402130421042a5ba85)) = box12133_0_gram69_run32 := by decide +kernel

private theorem box12133_0_gram69_run : box12133_0_gram68_left.bind (run row12133Orientation.signs 47 0xb13232b1b231b3212130321021baba85a285b5a182402130421042a5ba85b5a13240213051a954b842a5ba8551a4b5a13240421054b8ba8551a4b5a154b8ba8551a4ba71a941b731b58051b8b4985498b198b09891849084ba814081a841) = box12133_0_gram69_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xb13232b1b231b3212130321021baba85a285b5a182402130421042a5ba85b5a13240213051a954b842a5ba8551a4b5a13240421054b8ba8551a4b5a154b8ba8551a4ba71a941b731b58051b8b4985498b198b09891849084ba814081a841 box12133_0_gram69_run0_eq (box12133_0_gram69_run32_eq)

def box12133_0_gram69 : Tree 12 := .close 47 0xb13232b1b231b3212130321021baba85a285b5a182402130421042a5ba85b5a13240213051a954b842a5ba8551a4b5a13240421054b8ba8551a4b5a154b8ba8551a4ba71a941b731b58051b8b4985498b198b09891849084ba814081a841
private theorem box12133_0_gram69_checked : box12133_0_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram68_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram69_run (by decide +kernel)

private def box12133_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram68_right.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b7a6b7a1b2a1ba712130ba85a285b384b184b731b580824032404210b498b198b09891849084ba814081a841))).map Grid.toRows)
private def box12133_0_gram70_run0 : Option (Grid 12) := box12133_0_gram70_run0Rows.map Grid.ofRows
private theorem box12133_0_gram70_run0_eq : (box12133_0_gram68_right.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b7a6b7a1b2a1ba712130ba85a285b384b184b731b580824032404210b498b198b09891849084ba814081a841)) = box12133_0_gram70_run0 := by decide +kernel

private theorem box12133_0_gram70_run : box12133_0_gram68_right.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b7a6b7a1b2a1ba712130ba85a285b384b184b731b580824032404210b498b198b09891849084ba814081a841) = box12133_0_gram70_run0 :=
  box12133_0_gram70_run0_eq

def box12133_0_gram70 : Tree 12 := .close 27 0xb3212130321021b772b6b7a6b7a1b2a1ba712130ba85a285b384b184b731b580824032404210b498b198b09891849084ba814081a841
private theorem box12133_0_gram70_checked : box12133_0_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram68_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram70_run (by decide +kernel)

def box12133_0_gram68 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (33421856439687) box12133_0_gram69 box12133_0_gram70
private theorem box12133_0_gram68_checked : box12133_0_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram67_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram68_run box12133_0_gram68_left_eq box12133_0_gram68_right_eq box12133_0_gram69_checked box12133_0_gram70_checked

private def box12133_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram67_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031))).map Grid.toRows)
private def box12133_0_gram71_run0 : Option (Grid 12) := box12133_0_gram71_run0Rows.map Grid.ofRows
private theorem box12133_0_gram71_run0_eq : (box12133_0_gram67_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031)) = box12133_0_gram71_run0 := by decide +kernel

private theorem box12133_0_gram71_run : box12133_0_gram67_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031) = box12133_0_gram71_run0 :=
  box12133_0_gram71_run0_eq

private def box12133_0_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram71_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram71_left : Option (Grid 12) := box12133_0_gram71_leftRows.map Grid.ofRows
private theorem box12133_0_gram71_left_eq : splitChild? row12133Orientation.signs box12133_0_gram71_run0 0 0 4 8 (33421856439687) false = box12133_0_gram71_left := by decide +kernel

private def box12133_0_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram71_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram71_right : Option (Grid 12) := box12133_0_gram71_rightRows.map Grid.ofRows
private theorem box12133_0_gram71_right_eq : splitChild? row12133Orientation.signs box12133_0_gram71_run0 0 0 4 8 (33421856439687) true = box12133_0_gram71_right := by decide +kernel

private def box12133_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram71_left.bind (run row12133Orientation.signs 32 0x30b1b321b1302130321021baba85b052b5a1b2a1ba51a25151a950a9b098a095ba8551a45183b5a1903150a954b8b39853985098ba859381ba71a941a041b7314031b58051b8b498b198b09851a49384918490845483ba8143814081a841))).map Grid.toRows)
private def box12133_0_gram72_run0 : Option (Grid 12) := box12133_0_gram72_run0Rows.map Grid.ofRows
private theorem box12133_0_gram72_run0_eq : (box12133_0_gram71_left.bind (run row12133Orientation.signs 32 0x30b1b321b1302130321021baba85b052b5a1b2a1ba51a25151a950a9b098a095ba8551a45183b5a1903150a954b8b39853985098ba859381ba71a941a041b7314031b58051b8b498b198b09851a49384918490845483ba8143814081a841)) = box12133_0_gram72_run0 := by decide +kernel

private def box12133_0_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram72_run0.bind (run row12133Orientation.signs 15 0x30b1b321b1302130321021baba85b052b5a1b2a1ba51a25151a950a9b098))).map Grid.toRows)
private def box12133_0_gram72_run32 : Option (Grid 12) := box12133_0_gram72_run32Rows.map Grid.ofRows
private theorem box12133_0_gram72_run32_eq : (box12133_0_gram72_run0.bind (run row12133Orientation.signs 15 0x30b1b321b1302130321021baba85b052b5a1b2a1ba51a25151a950a9b098)) = box12133_0_gram72_run32 := by decide +kernel

private theorem box12133_0_gram72_run : box12133_0_gram71_left.bind (run row12133Orientation.signs 47 0x30b1b321b1302130321021baba85b052b5a1b2a1ba51a25151a950a9b098a095ba8551a45183b5a1903150a954b8b39853985098ba859381ba71a941a041b7314031b58051b8b498b198b09851a49384918490845483ba8143814081a841) = box12133_0_gram72_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0x30b1b321b1302130321021baba85b052b5a1b2a1ba51a25151a950a9b098a095ba8551a45183b5a1903150a954b8b39853985098ba859381ba71a941a041b7314031b58051b8b498b198b09851a49384918490845483ba8143814081a841 box12133_0_gram72_run0_eq (box12133_0_gram72_run32_eq)

def box12133_0_gram72 : Tree 12 := .close 47 0x30b1b321b1302130321021baba85b052b5a1b2a1ba51a25151a950a9b098a095ba8551a45183b5a1903150a954b8b39853985098ba859381ba71a941a041b7314031b58051b8b498b198b09851a49384918490845483ba8143814081a841
private theorem box12133_0_gram72_checked : box12133_0_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram71_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram72_run (by decide +kernel)

private def box12133_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram71_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a2512130321021a5ba8551a454b8b5a1ba41ba8551a4ba84b184b084518354b8b4984081a841))).map Grid.toRows)
private def box12133_0_gram73_run0 : Option (Grid 12) := box12133_0_gram73_run0Rows.map Grid.ofRows
private theorem box12133_0_gram73_run0_eq : (box12133_0_gram71_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a2512130321021a5ba8551a454b8b5a1ba41ba8551a4ba84b184b084518354b8b4984081a841)) = box12133_0_gram73_run0 := by decide +kernel

private theorem box12133_0_gram73_run : box12133_0_gram71_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a2512130321021a5ba8551a454b8b5a1ba41ba8551a4ba84b184b084518354b8b4984081a841) = box12133_0_gram73_run0 :=
  box12133_0_gram73_run0_eq

def box12133_0_gram73 : Tree 12 := .close 23 0xb052b2a1b5815081a2512130321021a5ba8551a454b8b5a1ba41ba8551a4ba84b184b084518354b8b4984081a841
private theorem box12133_0_gram73_checked : box12133_0_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram71_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram73_run (by decide +kernel)

def box12133_0_gram71 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918443818031 4 8 (33421856439687) box12133_0_gram72 box12133_0_gram73
private theorem box12133_0_gram71_checked : box12133_0_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram71_run box12133_0_gram71_left_eq box12133_0_gram71_right_eq box12133_0_gram72_checked box12133_0_gram73_checked

def box12133_0_gram67 : Tree 12 := .split 1 0x42a1 1 8 (134529856135711) box12133_0_gram68 box12133_0_gram71
private theorem box12133_0_gram67_checked : box12133_0_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram67_run box12133_0_gram67_left_eq box12133_0_gram67_right_eq box12133_0_gram68_checked box12133_0_gram71_checked

def box12133_0_gram59 : Tree 12 := .split 1 0x9184 1 10 (37428308195352) box12133_0_gram60 box12133_0_gram67
private theorem box12133_0_gram59_checked : box12133_0_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram58_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram59_run box12133_0_gram59_left_eq box12133_0_gram59_right_eq box12133_0_gram60_checked box12133_0_gram67_checked

private def box12133_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram58_right.bind (run row12133Orientation.signs 8 0xb580ba84b084b4985398938443814081))).map Grid.toRows)
private def box12133_0_gram74_run0 : Option (Grid 12) := box12133_0_gram74_run0Rows.map Grid.ofRows
private theorem box12133_0_gram74_run0_eq : (box12133_0_gram58_right.bind (run row12133Orientation.signs 8 0xb580ba84b084b4985398938443814081)) = box12133_0_gram74_run0 := by decide +kernel

private theorem box12133_0_gram74_run : box12133_0_gram58_right.bind (run row12133Orientation.signs 8 0xb580ba84b084b4985398938443814081) = box12133_0_gram74_run0 :=
  box12133_0_gram74_run0_eq

private def box12133_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram74_run0 0 0 1 10 (37428308195352) false).map Grid.toRows)
private def box12133_0_gram74_left : Option (Grid 12) := box12133_0_gram74_leftRows.map Grid.ofRows
private theorem box12133_0_gram74_left_eq : splitChild? row12133Orientation.signs box12133_0_gram74_run0 0 0 1 10 (37428308195352) false = box12133_0_gram74_left := by decide +kernel

private def box12133_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram74_run0 0 0 1 10 (37428308195352) true).map Grid.toRows)
private def box12133_0_gram74_right : Option (Grid 12) := box12133_0_gram74_rightRows.map Grid.ofRows
private theorem box12133_0_gram74_right_eq : splitChild? row12133Orientation.signs box12133_0_gram74_run0 0 0 1 10 (37428308195352) true = box12133_0_gram74_right := by decide +kernel

private def box12133_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram74_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_0_gram75_run0 : Option (Grid 12) := box12133_0_gram75_run0Rows.map Grid.ofRows
private theorem box12133_0_gram75_run0_eq : (box12133_0_gram74_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_0_gram75_run0 := by decide +kernel

private theorem box12133_0_gram75_run : box12133_0_gram74_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_0_gram75_run0 :=
  box12133_0_gram75_run0_eq

private def box12133_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram75_run0 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram75_left : Option (Grid 12) := box12133_0_gram75_leftRows.map Grid.ofRows
private theorem box12133_0_gram75_left_eq : splitChild? row12133Orientation.signs box12133_0_gram75_run0 0 0 1 8 (134529856135711) false = box12133_0_gram75_left := by decide +kernel

private def box12133_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram75_run0 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram75_right : Option (Grid 12) := box12133_0_gram75_rightRows.map Grid.ofRows
private theorem box12133_0_gram75_right_eq : splitChild? row12133Orientation.signs box12133_0_gram75_run0 0 0 1 8 (134529856135711) true = box12133_0_gram75_right := by decide +kernel

private def box12133_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram75_left.bind (run row12133Orientation.signs 18 0xb3212130b120321021b772b6b243b7a1ba41b73132404210b198b3849184b08443814081))).map Grid.toRows)
private def box12133_0_gram76_run0 : Option (Grid 12) := box12133_0_gram76_run0Rows.map Grid.ofRows
private theorem box12133_0_gram76_run0_eq : (box12133_0_gram75_left.bind (run row12133Orientation.signs 18 0xb3212130b120321021b772b6b243b7a1ba41b73132404210b198b3849184b08443814081)) = box12133_0_gram76_run0 := by decide +kernel

private theorem box12133_0_gram76_run : box12133_0_gram75_left.bind (run row12133Orientation.signs 18 0xb3212130b120321021b772b6b243b7a1ba41b73132404210b198b3849184b08443814081) = box12133_0_gram76_run0 :=
  box12133_0_gram76_run0_eq

def box12133_0_gram76 : Tree 12 := .close 18 0xb3212130b120321021b772b6b243b7a1ba41b73132404210b198b3849184b08443814081
private theorem box12133_0_gram76_checked : box12133_0_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram75_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram76_run (by decide +kernel)

private def box12133_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram75_right.bind (run row12133Orientation.signs 32 0x8210218772b682a587b1a2b1b7a1ba71a871b271b7212130321021b772b68795ba85a871b571b271b7519751518772b6879575a1b271975172b65183b243b7a175a1ba41b73142105398b19897b4b38493849184518343814081a8418031))).map Grid.toRows)
private def box12133_0_gram77_run0 : Option (Grid 12) := box12133_0_gram77_run0Rows.map Grid.ofRows
private theorem box12133_0_gram77_run0_eq : (box12133_0_gram75_right.bind (run row12133Orientation.signs 32 0x8210218772b682a587b1a2b1b7a1ba71a871b271b7212130321021b772b68795ba85a871b571b271b7519751518772b6879575a1b271975172b65183b243b7a175a1ba41b73142105398b19897b4b38493849184518343814081a8418031)) = box12133_0_gram77_run0 := by decide +kernel

private def box12133_0_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram77_run0.bind (run row12133Orientation.signs 15 0x8210218772b682a587b1a2b1b7a1ba71a871b271b7212130321021b772b6))).map Grid.toRows)
private def box12133_0_gram77_run32 : Option (Grid 12) := box12133_0_gram77_run32Rows.map Grid.ofRows
private theorem box12133_0_gram77_run32_eq : (box12133_0_gram77_run0.bind (run row12133Orientation.signs 15 0x8210218772b682a587b1a2b1b7a1ba71a871b271b7212130321021b772b6)) = box12133_0_gram77_run32 := by decide +kernel

private theorem box12133_0_gram77_run : box12133_0_gram75_right.bind (run row12133Orientation.signs 47 0x8210218772b682a587b1a2b1b7a1ba71a871b271b7212130321021b772b68795ba85a871b571b271b7519751518772b6879575a1b271975172b65183b243b7a175a1ba41b73142105398b19897b4b38493849184518343814081a8418031) = box12133_0_gram77_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0x8210218772b682a587b1a2b1b7a1ba71a871b271b7212130321021b772b68795ba85a871b571b271b7519751518772b6879575a1b271975172b65183b243b7a175a1ba41b73142105398b19897b4b38493849184518343814081a8418031 box12133_0_gram77_run0_eq (box12133_0_gram77_run32_eq)

def box12133_0_gram77 : Tree 12 := .close 47 0x8210218772b682a587b1a2b1b7a1ba71a871b271b7212130321021b772b68795ba85a871b571b271b7519751518772b6879575a1b271975172b65183b243b7a175a1ba41b73142105398b19897b4b38493849184518343814081a8418031
private theorem box12133_0_gram77_checked : box12133_0_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram75_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram77_run (by decide +kernel)

def box12133_0_gram75 : Tree 12 := .split 1 0x42a1 1 8 (134529856135711) box12133_0_gram76 box12133_0_gram77
private theorem box12133_0_gram75_checked : box12133_0_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram74_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram75_run box12133_0_gram75_left_eq box12133_0_gram75_right_eq box12133_0_gram76_checked box12133_0_gram77_checked

private def box12133_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram74_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_0_gram78_run0 : Option (Grid 12) := box12133_0_gram78_run0Rows.map Grid.ofRows
private theorem box12133_0_gram78_run0_eq : (box12133_0_gram74_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_0_gram78_run0 := by decide +kernel

private theorem box12133_0_gram78_run : box12133_0_gram74_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_0_gram78_run0 :=
  box12133_0_gram78_run0_eq

private def box12133_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram78_run0 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram78_left : Option (Grid 12) := box12133_0_gram78_leftRows.map Grid.ofRows
private theorem box12133_0_gram78_left_eq : splitChild? row12133Orientation.signs box12133_0_gram78_run0 0 0 1 8 (134529856135711) false = box12133_0_gram78_left := by decide +kernel

private def box12133_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram78_run0 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram78_right : Option (Grid 12) := box12133_0_gram78_rightRows.map Grid.ofRows
private theorem box12133_0_gram78_right_eq : splitChild? row12133Orientation.signs box12133_0_gram78_run0 0 0 1 8 (134529856135711) true = box12133_0_gram78_right := by decide +kernel

private def box12133_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram78_left.bind (run row12133Orientation.signs 19 0xb731b721b3212130321021b772b6b243b7a1b73132404210b198ba85ba84918443814081a841))).map Grid.toRows)
private def box12133_0_gram79_run0 : Option (Grid 12) := box12133_0_gram79_run0Rows.map Grid.ofRows
private theorem box12133_0_gram79_run0_eq : (box12133_0_gram78_left.bind (run row12133Orientation.signs 19 0xb731b721b3212130321021b772b6b243b7a1b73132404210b198ba85ba84918443814081a841)) = box12133_0_gram79_run0 := by decide +kernel

private theorem box12133_0_gram79_run : box12133_0_gram78_left.bind (run row12133Orientation.signs 19 0xb731b721b3212130321021b772b6b243b7a1b73132404210b198ba85ba84918443814081a841) = box12133_0_gram79_run0 :=
  box12133_0_gram79_run0_eq

def box12133_0_gram79 : Tree 12 := .close 19 0xb731b721b3212130321021b772b6b243b7a1b73132404210b198ba85ba84918443814081a841
private theorem box12133_0_gram79_checked : box12133_0_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram78_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram79_run (by decide +kernel)

private def box12133_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram78_right.bind (run row12133Orientation.signs 32 0x218021308210321082a521a551a4a2b1ba71a271b7212130321054b821b772b6b7a6ba85b7a1b5a1ba71b27172b6b7a6ba8551a4b7a1b5a1b27154b8a6b772b6ba8551a4b7a1b5a154b8ba85b5a1ba855183b243b5a1ba71b73142105398b198ba85ba84b38493849184518343814081a8418031))).map Grid.toRows)
private def box12133_0_gram80_run0 : Option (Grid 12) := box12133_0_gram80_run0Rows.map Grid.ofRows
private theorem box12133_0_gram80_run0_eq : (box12133_0_gram78_right.bind (run row12133Orientation.signs 32 0x218021308210321082a521a551a4a2b1ba71a271b7212130321054b821b772b6b7a6ba85b7a1b5a1ba71b27172b6b7a6ba8551a4b7a1b5a1b27154b8a6b772b6ba8551a4b7a1b5a154b8ba85b5a1ba855183b243b5a1ba71b73142105398b198ba85ba84b38493849184518343814081a8418031)) = box12133_0_gram80_run0 := by decide +kernel

private def box12133_0_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram80_run0.bind (run row12133Orientation.signs 26 0x218021308210321082a521a551a4a2b1ba71a271b7212130321054b821b772b6b7a6ba85b7a1b5a1ba71b27172b6b7a6ba8551a4))).map Grid.toRows)
private def box12133_0_gram80_run32 : Option (Grid 12) := box12133_0_gram80_run32Rows.map Grid.ofRows
private theorem box12133_0_gram80_run32_eq : (box12133_0_gram80_run0.bind (run row12133Orientation.signs 26 0x218021308210321082a521a551a4a2b1ba71a271b7212130321054b821b772b6b7a6ba85b7a1b5a1ba71b27172b6b7a6ba8551a4)) = box12133_0_gram80_run32 := by decide +kernel

private theorem box12133_0_gram80_run : box12133_0_gram78_right.bind (run row12133Orientation.signs 58 0x218021308210321082a521a551a4a2b1ba71a271b7212130321054b821b772b6b7a6ba85b7a1b5a1ba71b27172b6b7a6ba8551a4b7a1b5a1b27154b8a6b772b6ba8551a4b7a1b5a154b8ba85b5a1ba855183b243b5a1ba71b73142105398b198ba85ba84b38493849184518343814081a8418031) = box12133_0_gram80_run32 :=
  run_from_eq row12133Orientation.signs 32 26 0x218021308210321082a521a551a4a2b1ba71a271b7212130321054b821b772b6b7a6ba85b7a1b5a1ba71b27172b6b7a6ba8551a4b7a1b5a1b27154b8a6b772b6ba8551a4b7a1b5a154b8ba85b5a1ba855183b243b5a1ba71b73142105398b198ba85ba84b38493849184518343814081a8418031 box12133_0_gram80_run0_eq (box12133_0_gram80_run32_eq)

def box12133_0_gram80 : Tree 12 := .close 58 0x218021308210321082a521a551a4a2b1ba71a271b7212130321054b821b772b6b7a6ba85b7a1b5a1ba71b27172b6b7a6ba8551a4b7a1b5a1b27154b8a6b772b6ba8551a4b7a1b5a154b8ba85b5a1ba855183b243b5a1ba71b73142105398b198ba85ba84b38493849184518343814081a8418031
private theorem box12133_0_gram80_checked : box12133_0_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram78_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram80_run (by decide +kernel)

def box12133_0_gram78 : Tree 12 := .split 1 0x42a1 1 8 (134529856135711) box12133_0_gram79 box12133_0_gram80
private theorem box12133_0_gram78_checked : box12133_0_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram74_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram78_run box12133_0_gram78_left_eq box12133_0_gram78_right_eq box12133_0_gram79_checked box12133_0_gram80_checked

def box12133_0_gram74 : Tree 12 := .split 8 0xb580ba84b084b4985398938443814081 1 10 (37428308195352) box12133_0_gram75 box12133_0_gram78
private theorem box12133_0_gram74_checked : box12133_0_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram58_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram74_run box12133_0_gram74_left_eq box12133_0_gram74_right_eq box12133_0_gram75_checked box12133_0_gram78_checked

def box12133_0_gram58 : Tree 12 := .split 1 0x8031 4 8 (53233834805465) box12133_0_gram59 box12133_0_gram74
theorem box12133_0_gram58_checked : box12133_0_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram57_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram58_run box12133_0_gram58_left_eq box12133_0_gram58_right_eq box12133_0_gram59_checked box12133_0_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
