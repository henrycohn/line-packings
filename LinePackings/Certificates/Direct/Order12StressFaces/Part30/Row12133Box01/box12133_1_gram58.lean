module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram57_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_1_gram58_run0 : Option (Grid 12) := box12133_1_gram58_run0Rows.map Grid.ofRows
private theorem box12133_1_gram58_run0_eq : (box12133_1_gram57_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_1_gram58_run0 := by decide +kernel

private theorem box12133_1_gram58_run : box12133_1_gram57_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_1_gram58_run0 :=
  box12133_1_gram58_run0_eq

private def box12133_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram58_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram58_left : Option (Grid 12) := box12133_1_gram58_leftRows.map Grid.ofRows
private theorem box12133_1_gram58_left_eq : splitChild? row12133Orientation.signs box12133_1_gram58_run0 0 0 4 8 (54160013638720) false = box12133_1_gram58_left := by decide +kernel

private def box12133_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram58_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram58_right : Option (Grid 12) := box12133_1_gram58_rightRows.map Grid.ofRows
private theorem box12133_1_gram58_right_eq : splitChild? row12133Orientation.signs box12133_1_gram58_run0 0 0 4 8 (54160013638720) true = box12133_1_gram58_right := by decide +kernel

private def box12133_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram58_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_1_gram59_run0 : Option (Grid 12) := box12133_1_gram59_run0Rows.map Grid.ofRows
private theorem box12133_1_gram59_run0_eq : (box12133_1_gram58_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_1_gram59_run0 := by decide +kernel

private theorem box12133_1_gram59_run : box12133_1_gram58_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_1_gram59_run0 :=
  box12133_1_gram59_run0_eq

private def box12133_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram59_run0 0 0 1 10 (38411486819982) false).map Grid.toRows)
private def box12133_1_gram59_left : Option (Grid 12) := box12133_1_gram59_leftRows.map Grid.ofRows
private theorem box12133_1_gram59_left_eq : splitChild? row12133Orientation.signs box12133_1_gram59_run0 0 0 1 10 (38411486819982) false = box12133_1_gram59_left := by decide +kernel

private def box12133_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram59_run0 0 0 1 10 (38411486819982) true).map Grid.toRows)
private def box12133_1_gram59_right : Option (Grid 12) := box12133_1_gram59_rightRows.map Grid.ofRows
private theorem box12133_1_gram59_right_eq : splitChild? row12133Orientation.signs box12133_1_gram59_run0 0 0 1 10 (38411486819982) true = box12133_1_gram59_right := by decide +kernel

private def box12133_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram59_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_1_gram60_run0 : Option (Grid 12) := box12133_1_gram60_run0Rows.map Grid.ofRows
private theorem box12133_1_gram60_run0_eq : (box12133_1_gram59_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_1_gram60_run0 := by decide +kernel

private theorem box12133_1_gram60_run : box12133_1_gram59_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_1_gram60_run0 :=
  box12133_1_gram60_run0_eq

private def box12133_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram60_run0 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram60_left : Option (Grid 12) := box12133_1_gram60_leftRows.map Grid.ofRows
private theorem box12133_1_gram60_left_eq : splitChild? row12133Orientation.signs box12133_1_gram60_run0 0 0 1 8 (135135560875757) false = box12133_1_gram60_left := by decide +kernel

private def box12133_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram60_run0 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram60_right : Option (Grid 12) := box12133_1_gram60_rightRows.map Grid.ofRows
private theorem box12133_1_gram60_right_eq : splitChild? row12133Orientation.signs box12133_1_gram60_run0 0 0 1 8 (135135560875757) true = box12133_1_gram60_right := by decide +kernel

private def box12133_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram60_left.bind (run row12133Orientation.signs 22 0x3240421021303240421021303240421021303240421021303240421021303240421093814381408187318031))).map Grid.toRows)
private def box12133_1_gram61_run0 : Option (Grid 12) := box12133_1_gram61_run0Rows.map Grid.ofRows
private theorem box12133_1_gram61_run0_eq : (box12133_1_gram60_left.bind (run row12133Orientation.signs 22 0x3240421021303240421021303240421021303240421021303240421021303240421093814381408187318031)) = box12133_1_gram61_run0 := by decide +kernel

private theorem box12133_1_gram61_run : box12133_1_gram60_left.bind (run row12133Orientation.signs 22 0x3240421021303240421021303240421021303240421021303240421021303240421093814381408187318031) = box12133_1_gram61_run0 :=
  box12133_1_gram61_run0_eq

private def box12133_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram61_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram61_left : Option (Grid 12) := box12133_1_gram61_leftRows.map Grid.ofRows
private theorem box12133_1_gram61_left_eq : splitChild? row12133Orientation.signs box12133_1_gram61_run0 0 0 4 8 (34420373934180) false = box12133_1_gram61_left := by decide +kernel

private def box12133_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram61_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram61_right : Option (Grid 12) := box12133_1_gram61_rightRows.map Grid.ofRows
private theorem box12133_1_gram61_right_eq : splitChild? row12133Orientation.signs box12133_1_gram61_run0 0 0 4 8 (34420373934180) true = box12133_1_gram61_right := by decide +kernel

private def box12133_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram61_left.bind (run row12133Orientation.signs 32 0xa285a871a271824021402130421072b642b387b1b231b72132402130421021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918442a143814081a8412130))).map Grid.toRows)
private def box12133_1_gram62_run0 : Option (Grid 12) := box12133_1_gram62_run0Rows.map Grid.ofRows
private theorem box12133_1_gram62_run0_eq : (box12133_1_gram61_left.bind (run row12133Orientation.signs 32 0xa285a871a271824021402130421072b642b387b1b231b72132402130421021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918442a143814081a8412130)) = box12133_1_gram62_run0 := by decide +kernel

private def box12133_1_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram62_run0.bind (run row12133Orientation.signs 8 0xa285a871a271824021402130421072b6))).map Grid.toRows)
private def box12133_1_gram62_run32 : Option (Grid 12) := box12133_1_gram62_run32Rows.map Grid.ofRows
private theorem box12133_1_gram62_run32_eq : (box12133_1_gram62_run0.bind (run row12133Orientation.signs 8 0xa285a871a271824021402130421072b6)) = box12133_1_gram62_run32 := by decide +kernel

private theorem box12133_1_gram62_run : box12133_1_gram61_left.bind (run row12133Orientation.signs 40 0xa285a871a271824021402130421072b642b387b1b231b72132402130421021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918442a143814081a8412130) = box12133_1_gram62_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xa285a871a271824021402130421072b642b387b1b231b72132402130421021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918442a143814081a8412130 box12133_1_gram62_run0_eq (box12133_1_gram62_run32_eq)

def box12133_1_gram62 : Tree 12 := .close 40 0xa285a871a271824021402130421072b642b387b1b231b72132402130421021b772b6b231324021402130b39842b3b7a1ba819381ba41b73132404210b498b398b1989384918442a143814081a8412130
private theorem box12133_1_gram62_checked : box12133_1_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram61_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram62_run (by decide +kernel)

private def box12133_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram61_right.bind (run row12133Orientation.signs 17 0x103232b1b2313240214021304320b384b18442b332404210b498b398b19893844081))).map Grid.toRows)
private def box12133_1_gram63_run0 : Option (Grid 12) := box12133_1_gram63_run0Rows.map Grid.ofRows
private theorem box12133_1_gram63_run0_eq : (box12133_1_gram61_right.bind (run row12133Orientation.signs 17 0x103232b1b2313240214021304320b384b18442b332404210b498b398b19893844081)) = box12133_1_gram63_run0 := by decide +kernel

private theorem box12133_1_gram63_run : box12133_1_gram61_right.bind (run row12133Orientation.signs 17 0x103232b1b2313240214021304320b384b18442b332404210b498b398b19893844081) = box12133_1_gram63_run0 :=
  box12133_1_gram63_run0_eq

def box12133_1_gram63 : Tree 12 := .close 17 0x103232b1b2313240214021304320b384b18442b332404210b498b398b19893844081
private theorem box12133_1_gram63_checked : box12133_1_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram61_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram63_run (by decide +kernel)

def box12133_1_gram61 : Tree 12 := .split 22 0x3240421021303240421021303240421021303240421021303240421021303240421093814381408187318031 4 8 (34420373934180) box12133_1_gram62 box12133_1_gram63
private theorem box12133_1_gram61_checked : box12133_1_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram60_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram61_run box12133_1_gram61_left_eq box12133_1_gram61_right_eq box12133_1_gram62_checked box12133_1_gram63_checked

private def box12133_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram60_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_1_gram64_run0 : Option (Grid 12) := box12133_1_gram64_run0Rows.map Grid.ofRows
private theorem box12133_1_gram64_run0_eq : (box12133_1_gram60_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_1_gram64_run0 := by decide +kernel

private theorem box12133_1_gram64_run : box12133_1_gram60_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_1_gram64_run0 :=
  box12133_1_gram64_run0_eq

private def box12133_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram64_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram64_left : Option (Grid 12) := box12133_1_gram64_leftRows.map Grid.ofRows
private theorem box12133_1_gram64_left_eq : splitChild? row12133Orientation.signs box12133_1_gram64_run0 0 0 4 8 (34420373934180) false = box12133_1_gram64_left := by decide +kernel

private def box12133_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram64_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram64_right : Option (Grid 12) := box12133_1_gram64_rightRows.map Grid.ofRows
private theorem box12133_1_gram64_right_eq : splitChild? row12133Orientation.signs box12133_1_gram64_run0 0 0 4 8 (34420373934180) true = box12133_1_gram64_right := by decide +kernel

private def box12133_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram64_left.bind (run row12133Orientation.signs 29 0x72b6b27172b6b27172b6b27172b6b27154b872b6b571b27172b675a15183b231b3985398b7a1ba819381ba41b731b498b198938491844381a841))).map Grid.toRows)
private def box12133_1_gram65_run0 : Option (Grid 12) := box12133_1_gram65_run0Rows.map Grid.ofRows
private theorem box12133_1_gram65_run0_eq : (box12133_1_gram64_left.bind (run row12133Orientation.signs 29 0x72b6b27172b6b27172b6b27172b6b27154b872b6b571b27172b675a15183b231b3985398b7a1ba819381ba41b731b498b198938491844381a841)) = box12133_1_gram65_run0 := by decide +kernel

private theorem box12133_1_gram65_run : box12133_1_gram64_left.bind (run row12133Orientation.signs 29 0x72b6b27172b6b27172b6b27172b6b27154b872b6b571b27172b675a15183b231b3985398b7a1ba819381ba41b731b498b198938491844381a841) = box12133_1_gram65_run0 :=
  box12133_1_gram65_run0_eq

private def box12133_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram65_run0 0 0 1 10 (26546110524811) false).map Grid.toRows)
private def box12133_1_gram65_left : Option (Grid 12) := box12133_1_gram65_leftRows.map Grid.ofRows
private theorem box12133_1_gram65_left_eq : splitChild? row12133Orientation.signs box12133_1_gram65_run0 0 0 1 10 (26546110524811) false = box12133_1_gram65_left := by decide +kernel

private def box12133_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram65_run0 0 0 1 10 (26546110524811) true).map Grid.toRows)
private def box12133_1_gram65_right : Option (Grid 12) := box12133_1_gram65_rightRows.map Grid.ofRows
private theorem box12133_1_gram65_right_eq : splitChild? row12133Orientation.signs box12133_1_gram65_run0 0 0 1 10 (26546110524811) true = box12133_1_gram65_right := by decide +kernel

private def box12133_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram65_left.bind (run row12133Orientation.signs 19 0x21a772b6b7a6a285ba71a871a2718271b2312130321021b772b6b7a687b3b7a1ba71b271ba41))).map Grid.toRows)
private def box12133_1_gram66_run0 : Option (Grid 12) := box12133_1_gram66_run0Rows.map Grid.ofRows
private theorem box12133_1_gram66_run0_eq : (box12133_1_gram65_left.bind (run row12133Orientation.signs 19 0x21a772b6b7a6a285ba71a871a2718271b2312130321021b772b6b7a687b3b7a1ba71b271ba41)) = box12133_1_gram66_run0 := by decide +kernel

private theorem box12133_1_gram66_run : box12133_1_gram65_left.bind (run row12133Orientation.signs 19 0x21a772b6b7a6a285ba71a871a2718271b2312130321021b772b6b7a687b3b7a1ba71b271ba41) = box12133_1_gram66_run0 :=
  box12133_1_gram66_run0_eq

def box12133_1_gram66 : Tree 12 := .close 19 0x21a772b6b7a6a285ba71a871a2718271b2312130321021b772b6b7a687b3b7a1ba71b271ba41
private theorem box12133_1_gram66_checked : box12133_1_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram66_run (by decide +kernel)

private def box12133_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram65_right.bind (run row12133Orientation.signs 13 0xb3212130321021baba85b5a1ba71a25151a9ba8551a4a941a841))).map Grid.toRows)
private def box12133_1_gram67_run0 : Option (Grid 12) := box12133_1_gram67_run0Rows.map Grid.ofRows
private theorem box12133_1_gram67_run0_eq : (box12133_1_gram65_right.bind (run row12133Orientation.signs 13 0xb3212130321021baba85b5a1ba71a25151a9ba8551a4a941a841)) = box12133_1_gram67_run0 := by decide +kernel

private theorem box12133_1_gram67_run : box12133_1_gram65_right.bind (run row12133Orientation.signs 13 0xb3212130321021baba85b5a1ba71a25151a9ba8551a4a941a841) = box12133_1_gram67_run0 :=
  box12133_1_gram67_run0_eq

def box12133_1_gram67 : Tree 12 := .close 13 0xb3212130321021baba85b5a1ba71a25151a9ba8551a4a941a841
private theorem box12133_1_gram67_checked : box12133_1_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram67_run (by decide +kernel)

def box12133_1_gram65 : Tree 12 := .split 29 0x72b6b27172b6b27172b6b27172b6b27154b872b6b571b27172b675a15183b231b3985398b7a1ba819381ba41b731b498b198938491844381a841 1 10 (26546110524811) box12133_1_gram66 box12133_1_gram67
private theorem box12133_1_gram65_checked : box12133_1_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram65_run box12133_1_gram65_left_eq box12133_1_gram65_right_eq box12133_1_gram66_checked box12133_1_gram67_checked

private def box12133_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram64_right.bind (run row12133Orientation.signs 17 0x54b887b3b243b731b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_1_gram68_run0 : Option (Grid 12) := box12133_1_gram68_run0Rows.map Grid.ofRows
private theorem box12133_1_gram68_run0_eq : (box12133_1_gram64_right.bind (run row12133Orientation.signs 17 0x54b887b3b243b731b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_1_gram68_run0 := by decide +kernel

private theorem box12133_1_gram68_run : box12133_1_gram64_right.bind (run row12133Orientation.signs 17 0x54b887b3b243b731b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_1_gram68_run0 :=
  box12133_1_gram68_run0_eq

private def box12133_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram68_run0 0 0 1 10 (26546110524811) false).map Grid.toRows)
private def box12133_1_gram68_left : Option (Grid 12) := box12133_1_gram68_leftRows.map Grid.ofRows
private theorem box12133_1_gram68_left_eq : splitChild? row12133Orientation.signs box12133_1_gram68_run0 0 0 1 10 (26546110524811) false = box12133_1_gram68_left := by decide +kernel

private def box12133_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram68_run0 0 0 1 10 (26546110524811) true).map Grid.toRows)
private def box12133_1_gram68_right : Option (Grid 12) := box12133_1_gram68_rightRows.map Grid.ofRows
private theorem box12133_1_gram68_right_eq : splitChild? row12133Orientation.signs box12133_1_gram68_run0 0 0 1 10 (26546110524811) true = box12133_1_gram68_right := by decide +kernel

private def box12133_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram68_left.bind (run row12133Orientation.signs 24 0x3120218772b682a5b7a187a1a871b271a27172b6ba8587b3b7a1b5a1ba71a871b27172b6ba8587b3b7a1a871ba41a841))).map Grid.toRows)
private def box12133_1_gram69_run0 : Option (Grid 12) := box12133_1_gram69_run0Rows.map Grid.ofRows
private theorem box12133_1_gram69_run0_eq : (box12133_1_gram68_left.bind (run row12133Orientation.signs 24 0x3120218772b682a5b7a187a1a871b271a27172b6ba8587b3b7a1b5a1ba71a871b27172b6ba8587b3b7a1a871ba41a841)) = box12133_1_gram69_run0 := by decide +kernel

private theorem box12133_1_gram69_run : box12133_1_gram68_left.bind (run row12133Orientation.signs 24 0x3120218772b682a5b7a187a1a871b271a27172b6ba8587b3b7a1b5a1ba71a871b27172b6ba8587b3b7a1a871ba41a841) = box12133_1_gram69_run0 :=
  box12133_1_gram69_run0_eq

def box12133_1_gram69 : Tree 12 := .close 24 0x3120218772b682a5b7a187a1a871b271a27172b6ba8587b3b7a1b5a1ba71a871b27172b6ba8587b3b7a1a871ba41a841
private theorem box12133_1_gram69_checked : box12133_1_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram69_run (by decide +kernel)

private def box12133_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram68_right.bind (run row12133Orientation.signs 12 0x3120217572b6b7a175a1b2a1ba71a251ba8551a4ba84a841))).map Grid.toRows)
private def box12133_1_gram70_run0 : Option (Grid 12) := box12133_1_gram70_run0Rows.map Grid.ofRows
private theorem box12133_1_gram70_run0_eq : (box12133_1_gram68_right.bind (run row12133Orientation.signs 12 0x3120217572b6b7a175a1b2a1ba71a251ba8551a4ba84a841)) = box12133_1_gram70_run0 := by decide +kernel

private theorem box12133_1_gram70_run : box12133_1_gram68_right.bind (run row12133Orientation.signs 12 0x3120217572b6b7a175a1b2a1ba71a251ba8551a4ba84a841) = box12133_1_gram70_run0 :=
  box12133_1_gram70_run0_eq

def box12133_1_gram70 : Tree 12 := .close 12 0x3120217572b6b7a175a1b2a1ba71a251ba8551a4ba84a841
private theorem box12133_1_gram70_checked : box12133_1_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram70_run (by decide +kernel)

def box12133_1_gram68 : Tree 12 := .split 17 0x54b887b3b243b731b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (26546110524811) box12133_1_gram69 box12133_1_gram70
private theorem box12133_1_gram68_checked : box12133_1_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram64_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram68_run box12133_1_gram68_left_eq box12133_1_gram68_right_eq box12133_1_gram69_checked box12133_1_gram70_checked

def box12133_1_gram64 : Tree 12 := .split 1 0x8031 4 8 (34420373934180) box12133_1_gram65 box12133_1_gram68
private theorem box12133_1_gram64_checked : box12133_1_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram60_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram64_run box12133_1_gram64_left_eq box12133_1_gram64_right_eq box12133_1_gram65_checked box12133_1_gram68_checked

def box12133_1_gram60 : Tree 12 := .split 1 0x42a1 1 8 (135135560875757) box12133_1_gram61 box12133_1_gram64
private theorem box12133_1_gram60_checked : box12133_1_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram59_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram60_run box12133_1_gram60_left_eq box12133_1_gram60_right_eq box12133_1_gram61_checked box12133_1_gram64_checked

private theorem box12133_1_gram71_run : box12133_1_gram59_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram59_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram59_right

private def box12133_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram59_right 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram71_left : Option (Grid 12) := box12133_1_gram71_leftRows.map Grid.ofRows
private theorem box12133_1_gram71_left_eq : splitChild? row12133Orientation.signs box12133_1_gram59_right 0 0 1 8 (135135560875757) false = box12133_1_gram71_left := by decide +kernel

private def box12133_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram59_right 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram71_right : Option (Grid 12) := box12133_1_gram71_rightRows.map Grid.ofRows
private theorem box12133_1_gram71_right_eq : splitChild? row12133Orientation.signs box12133_1_gram59_right 0 0 1 8 (135135560875757) true = box12133_1_gram71_right := by decide +kernel

private def box12133_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram71_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_1_gram72_run0 : Option (Grid 12) := box12133_1_gram72_run0Rows.map Grid.ofRows
private theorem box12133_1_gram72_run0_eq : (box12133_1_gram71_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_1_gram72_run0 := by decide +kernel

private theorem box12133_1_gram72_run : box12133_1_gram71_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_1_gram72_run0 :=
  box12133_1_gram72_run0_eq

private def box12133_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram72_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram72_left : Option (Grid 12) := box12133_1_gram72_leftRows.map Grid.ofRows
private theorem box12133_1_gram72_left_eq : splitChild? row12133Orientation.signs box12133_1_gram72_run0 0 0 4 8 (34420373934180) false = box12133_1_gram72_left := by decide +kernel

private def box12133_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram72_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram72_right : Option (Grid 12) := box12133_1_gram72_rightRows.map Grid.ofRows
private theorem box12133_1_gram72_right_eq : splitChild? row12133Orientation.signs box12133_1_gram72_run0 0 0 4 8 (34420373934180) true = box12133_1_gram72_right := by decide +kernel

private def box12133_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram72_left.bind (run row12133Orientation.signs 32 0x821082a521a5a2b1a2712130321021b772b6ba85b7a1b5a1b2a1ba85a285b5a18240213042a53240421054b842a5ba85b5a1213051a954b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4ba71a941b731b5803240421051b8b4985498b198b0989184908442a1ba814081a841))).map Grid.toRows)
private def box12133_1_gram73_run0 : Option (Grid 12) := box12133_1_gram73_run0Rows.map Grid.ofRows
private theorem box12133_1_gram73_run0_eq : (box12133_1_gram72_left.bind (run row12133Orientation.signs 32 0x821082a521a5a2b1a2712130321021b772b6ba85b7a1b5a1b2a1ba85a285b5a18240213042a53240421054b842a5ba85b5a1213051a954b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4ba71a941b731b5803240421051b8b4985498b198b0989184908442a1ba814081a841)) = box12133_1_gram73_run0 := by decide +kernel

private def box12133_1_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram73_run0.bind (run row12133Orientation.signs 23 0x821082a521a5a2b1a2712130321021b772b6ba85b7a1b5a1b2a1ba85a285b5a18240213042a53240421054b842a5))).map Grid.toRows)
private def box12133_1_gram73_run32 : Option (Grid 12) := box12133_1_gram73_run32Rows.map Grid.ofRows
private theorem box12133_1_gram73_run32_eq : (box12133_1_gram73_run0.bind (run row12133Orientation.signs 23 0x821082a521a5a2b1a2712130321021b772b6ba85b7a1b5a1b2a1ba85a285b5a18240213042a53240421054b842a5)) = box12133_1_gram73_run32 := by decide +kernel

private theorem box12133_1_gram73_run : box12133_1_gram72_left.bind (run row12133Orientation.signs 55 0x821082a521a5a2b1a2712130321021b772b6ba85b7a1b5a1b2a1ba85a285b5a18240213042a53240421054b842a5ba85b5a1213051a954b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4ba71a941b731b5803240421051b8b4985498b198b0989184908442a1ba814081a841) = box12133_1_gram73_run32 :=
  run_from_eq row12133Orientation.signs 32 23 0x821082a521a5a2b1a2712130321021b772b6ba85b7a1b5a1b2a1ba85a285b5a18240213042a53240421054b842a5ba85b5a1213051a954b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4ba71a941b731b5803240421051b8b4985498b198b0989184908442a1ba814081a841 box12133_1_gram73_run0_eq (box12133_1_gram73_run32_eq)

def box12133_1_gram73 : Tree 12 := .close 55 0x821082a521a5a2b1a2712130321021b772b6ba85b7a1b5a1b2a1ba85a285b5a18240213042a53240421054b842a5ba85b5a1213051a954b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4ba71a941b731b5803240421051b8b4985498b198b0989184908442a1ba814081a841
private theorem box12133_1_gram73_checked : box12133_1_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram72_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram73_run (by decide +kernel)

private def box12133_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram72_right.bind (run row12133Orientation.signs 32 0x703272b132b1b7212130321021b772b6b7a670b3b7a1b2a1ba712130b7a6ba85a285b384b184b084ba71b731b580824032404210b498b198b0989184908442a1ba8143814081a841))).map Grid.toRows)
private def box12133_1_gram74_run0 : Option (Grid 12) := box12133_1_gram74_run0Rows.map Grid.ofRows
private theorem box12133_1_gram74_run0_eq : (box12133_1_gram72_right.bind (run row12133Orientation.signs 32 0x703272b132b1b7212130321021b772b6b7a670b3b7a1b2a1ba712130b7a6ba85a285b384b184b084ba71b731b580824032404210b498b198b0989184908442a1ba8143814081a841)) = box12133_1_gram74_run0 := by decide +kernel

private def box12133_1_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram74_run0.bind (run row12133Orientation.signs 4 0x703272b132b1b721))).map Grid.toRows)
private def box12133_1_gram74_run32 : Option (Grid 12) := box12133_1_gram74_run32Rows.map Grid.ofRows
private theorem box12133_1_gram74_run32_eq : (box12133_1_gram74_run0.bind (run row12133Orientation.signs 4 0x703272b132b1b721)) = box12133_1_gram74_run32 := by decide +kernel

private theorem box12133_1_gram74_run : box12133_1_gram72_right.bind (run row12133Orientation.signs 36 0x703272b132b1b7212130321021b772b6b7a670b3b7a1b2a1ba712130b7a6ba85a285b384b184b084ba71b731b580824032404210b498b198b0989184908442a1ba8143814081a841) = box12133_1_gram74_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x703272b132b1b7212130321021b772b6b7a670b3b7a1b2a1ba712130b7a6ba85a285b384b184b084ba71b731b580824032404210b498b198b0989184908442a1ba8143814081a841 box12133_1_gram74_run0_eq (box12133_1_gram74_run32_eq)

def box12133_1_gram74 : Tree 12 := .close 36 0x703272b132b1b7212130321021b772b6b7a670b3b7a1b2a1ba712130b7a6ba85a285b384b184b084ba71b731b580824032404210b498b198b0989184908442a1ba8143814081a841
private theorem box12133_1_gram74_checked : box12133_1_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram72_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram74_run (by decide +kernel)

def box12133_1_gram72 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (34420373934180) box12133_1_gram73 box12133_1_gram74
private theorem box12133_1_gram72_checked : box12133_1_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram71_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram72_run box12133_1_gram72_left_eq box12133_1_gram72_right_eq box12133_1_gram73_checked box12133_1_gram74_checked

private def box12133_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram71_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031))).map Grid.toRows)
private def box12133_1_gram75_run0 : Option (Grid 12) := box12133_1_gram75_run0Rows.map Grid.ofRows
private theorem box12133_1_gram75_run0_eq : (box12133_1_gram71_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031)) = box12133_1_gram75_run0 := by decide +kernel

private theorem box12133_1_gram75_run : box12133_1_gram71_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031) = box12133_1_gram75_run0 :=
  box12133_1_gram75_run0_eq

private def box12133_1_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram75_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram75_left : Option (Grid 12) := box12133_1_gram75_leftRows.map Grid.ofRows
private theorem box12133_1_gram75_left_eq : splitChild? row12133Orientation.signs box12133_1_gram75_run0 0 0 4 8 (34420373934180) false = box12133_1_gram75_left := by decide +kernel

private def box12133_1_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram75_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram75_right : Option (Grid 12) := box12133_1_gram75_rightRows.map Grid.ofRows
private theorem box12133_1_gram75_right_eq : splitChild? row12133Orientation.signs box12133_1_gram75_run0 0 0 4 8 (34420373934180) true = box12133_1_gram75_right := by decide +kernel

private def box12133_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram75_left.bind (run row12133Orientation.signs 32 0xb172b76272b172a1a251b231b7212130321021ba72b6ba85b7a1b5a1b2a1a25151a9ba8551a45183b5a154b8b3985398ba85b5a19381ba71a941b73151b8b498b198ba8551a4938491845483ba814381a841))).map Grid.toRows)
private def box12133_1_gram76_run0 : Option (Grid 12) := box12133_1_gram76_run0Rows.map Grid.ofRows
private theorem box12133_1_gram76_run0_eq : (box12133_1_gram75_left.bind (run row12133Orientation.signs 32 0xb172b76272b172a1a251b231b7212130321021ba72b6ba85b7a1b5a1b2a1a25151a9ba8551a45183b5a154b8b3985398ba85b5a19381ba71a941b73151b8b498b198ba8551a4938491845483ba814381a841)) = box12133_1_gram76_run0 := by decide +kernel

private def box12133_1_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram76_run0.bind (run row12133Orientation.signs 9 0xb172b76272b172a1a251b231b72121303210))).map Grid.toRows)
private def box12133_1_gram76_run32 : Option (Grid 12) := box12133_1_gram76_run32Rows.map Grid.ofRows
private theorem box12133_1_gram76_run32_eq : (box12133_1_gram76_run0.bind (run row12133Orientation.signs 9 0xb172b76272b172a1a251b231b72121303210)) = box12133_1_gram76_run32 := by decide +kernel

private theorem box12133_1_gram76_run : box12133_1_gram75_left.bind (run row12133Orientation.signs 41 0xb172b76272b172a1a251b231b7212130321021ba72b6ba85b7a1b5a1b2a1a25151a9ba8551a45183b5a154b8b3985398ba85b5a19381ba71a941b73151b8b498b198ba8551a4938491845483ba814381a841) = box12133_1_gram76_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0xb172b76272b172a1a251b231b7212130321021ba72b6ba85b7a1b5a1b2a1a25151a9ba8551a45183b5a154b8b3985398ba85b5a19381ba71a941b73151b8b498b198ba8551a4938491845483ba814381a841 box12133_1_gram76_run0_eq (box12133_1_gram76_run32_eq)

def box12133_1_gram76 : Tree 12 := .close 41 0xb172b76272b172a1a251b231b7212130321021ba72b6ba85b7a1b5a1b2a1a25151a9ba8551a45183b5a154b8b3985398ba85b5a19381ba71a941b73151b8b498b198ba8551a4938491845483ba814381a841
private theorem box12133_1_gram76_checked : box12133_1_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram75_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram76_run (by decide +kernel)

private def box12133_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram75_right.bind (run row12133Orientation.signs 24 0xb052b2a1b5815081a251ba8551a454b8b5a1ba41ba8551a4ba84b184b084518354b8b49853985098938443814081a841))).map Grid.toRows)
private def box12133_1_gram77_run0 : Option (Grid 12) := box12133_1_gram77_run0Rows.map Grid.ofRows
private theorem box12133_1_gram77_run0_eq : (box12133_1_gram75_right.bind (run row12133Orientation.signs 24 0xb052b2a1b5815081a251ba8551a454b8b5a1ba41ba8551a4ba84b184b084518354b8b49853985098938443814081a841)) = box12133_1_gram77_run0 := by decide +kernel

private theorem box12133_1_gram77_run : box12133_1_gram75_right.bind (run row12133Orientation.signs 24 0xb052b2a1b5815081a251ba8551a454b8b5a1ba41ba8551a4ba84b184b084518354b8b49853985098938443814081a841) = box12133_1_gram77_run0 :=
  box12133_1_gram77_run0_eq

def box12133_1_gram77 : Tree 12 := .close 24 0xb052b2a1b5815081a251ba8551a454b8b5a1ba41ba8551a4ba84b184b084518354b8b49853985098938443814081a841
private theorem box12133_1_gram77_checked : box12133_1_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram75_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram77_run (by decide +kernel)

def box12133_1_gram75 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918443818031 4 8 (34420373934180) box12133_1_gram76 box12133_1_gram77
private theorem box12133_1_gram75_checked : box12133_1_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram75_run box12133_1_gram75_left_eq box12133_1_gram75_right_eq box12133_1_gram76_checked box12133_1_gram77_checked

def box12133_1_gram71 : Tree 12 := .split 0 0x0 1 8 (135135560875757) box12133_1_gram72 box12133_1_gram75
private theorem box12133_1_gram71_checked : box12133_1_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram59_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram71_run box12133_1_gram71_left_eq box12133_1_gram71_right_eq box12133_1_gram72_checked box12133_1_gram75_checked

def box12133_1_gram59 : Tree 12 := .split 1 0x9184 1 10 (38411486819982) box12133_1_gram60 box12133_1_gram71
private theorem box12133_1_gram59_checked : box12133_1_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram59_run box12133_1_gram59_left_eq box12133_1_gram59_right_eq box12133_1_gram60_checked box12133_1_gram71_checked

private def box12133_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram58_right.bind (run row12133Orientation.signs 8 0xb580ba84b084b4985398938443814081))).map Grid.toRows)
private def box12133_1_gram78_run0 : Option (Grid 12) := box12133_1_gram78_run0Rows.map Grid.ofRows
private theorem box12133_1_gram78_run0_eq : (box12133_1_gram58_right.bind (run row12133Orientation.signs 8 0xb580ba84b084b4985398938443814081)) = box12133_1_gram78_run0 := by decide +kernel

private theorem box12133_1_gram78_run : box12133_1_gram58_right.bind (run row12133Orientation.signs 8 0xb580ba84b084b4985398938443814081) = box12133_1_gram78_run0 :=
  box12133_1_gram78_run0_eq

private def box12133_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram78_run0 0 0 1 10 (38411486819982) false).map Grid.toRows)
private def box12133_1_gram78_left : Option (Grid 12) := box12133_1_gram78_leftRows.map Grid.ofRows
private theorem box12133_1_gram78_left_eq : splitChild? row12133Orientation.signs box12133_1_gram78_run0 0 0 1 10 (38411486819982) false = box12133_1_gram78_left := by decide +kernel

private def box12133_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram78_run0 0 0 1 10 (38411486819982) true).map Grid.toRows)
private def box12133_1_gram78_right : Option (Grid 12) := box12133_1_gram78_rightRows.map Grid.ofRows
private theorem box12133_1_gram78_right_eq : splitChild? row12133Orientation.signs box12133_1_gram78_run0 0 0 1 10 (38411486819982) true = box12133_1_gram78_right := by decide +kernel

private def box12133_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram78_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_1_gram79_run0 : Option (Grid 12) := box12133_1_gram79_run0Rows.map Grid.ofRows
private theorem box12133_1_gram79_run0_eq : (box12133_1_gram78_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_1_gram79_run0 := by decide +kernel

private theorem box12133_1_gram79_run : box12133_1_gram78_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_1_gram79_run0 :=
  box12133_1_gram79_run0_eq

private def box12133_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram79_run0 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram79_left : Option (Grid 12) := box12133_1_gram79_leftRows.map Grid.ofRows
private theorem box12133_1_gram79_left_eq : splitChild? row12133Orientation.signs box12133_1_gram79_run0 0 0 1 8 (135135560875757) false = box12133_1_gram79_left := by decide +kernel

private def box12133_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram79_run0 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram79_right : Option (Grid 12) := box12133_1_gram79_rightRows.map Grid.ofRows
private theorem box12133_1_gram79_right_eq : splitChild? row12133Orientation.signs box12133_1_gram79_run0 0 0 1 8 (135135560875757) true = box12133_1_gram79_right := by decide +kernel

private def box12133_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram79_left.bind (run row12133Orientation.signs 20 0xb32121402130b120321021b772b642b3b243b7a1ba41b73132404210b198b3849184b08443814081))).map Grid.toRows)
private def box12133_1_gram80_run0 : Option (Grid 12) := box12133_1_gram80_run0Rows.map Grid.ofRows
private theorem box12133_1_gram80_run0_eq : (box12133_1_gram79_left.bind (run row12133Orientation.signs 20 0xb32121402130b120321021b772b642b3b243b7a1ba41b73132404210b198b3849184b08443814081)) = box12133_1_gram80_run0 := by decide +kernel

private theorem box12133_1_gram80_run : box12133_1_gram79_left.bind (run row12133Orientation.signs 20 0xb32121402130b120321021b772b642b3b243b7a1ba41b73132404210b198b3849184b08443814081) = box12133_1_gram80_run0 :=
  box12133_1_gram80_run0_eq

def box12133_1_gram80 : Tree 12 := .close 20 0xb32121402130b120321021b772b642b3b243b7a1ba41b73132404210b198b3849184b08443814081
private theorem box12133_1_gram80_checked : box12133_1_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram79_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram80_run (by decide +kernel)

private def box12133_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram79_right.bind (run row12133Orientation.signs 32 0x60b26072b0626032b2a1ba71a271a2512130321021b7518772b6b7a6ba8587b470b3b173b7a1b5a175a17481ba71a871b271518772b68795ba85b7a1ba81a871b571b271975172b6879575a197515183b243b7a175a1ba41b73142105398b19897b4b38493849184b084518343814081a8418031))).map Grid.toRows)
private def box12133_1_gram81_run0 : Option (Grid 12) := box12133_1_gram81_run0Rows.map Grid.ofRows
private theorem box12133_1_gram81_run0_eq : (box12133_1_gram79_right.bind (run row12133Orientation.signs 32 0x60b26072b0626032b2a1ba71a271a2512130321021b7518772b6b7a6ba8587b470b3b173b7a1b5a175a17481ba71a871b271518772b68795ba85b7a1ba81a871b571b271975172b6879575a197515183b243b7a175a1ba41b73142105398b19897b4b38493849184b084518343814081a8418031)) = box12133_1_gram81_run0 := by decide +kernel

private def box12133_1_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram81_run0.bind (run row12133Orientation.signs 26 0x60b26072b0626032b2a1ba71a271a2512130321021b7518772b6b7a6ba8587b470b3b173b7a1b5a175a17481ba71a871b2715187))).map Grid.toRows)
private def box12133_1_gram81_run32 : Option (Grid 12) := box12133_1_gram81_run32Rows.map Grid.ofRows
private theorem box12133_1_gram81_run32_eq : (box12133_1_gram81_run0.bind (run row12133Orientation.signs 26 0x60b26072b0626032b2a1ba71a271a2512130321021b7518772b6b7a6ba8587b470b3b173b7a1b5a175a17481ba71a871b2715187)) = box12133_1_gram81_run32 := by decide +kernel

private theorem box12133_1_gram81_run : box12133_1_gram79_right.bind (run row12133Orientation.signs 58 0x60b26072b0626032b2a1ba71a271a2512130321021b7518772b6b7a6ba8587b470b3b173b7a1b5a175a17481ba71a871b271518772b68795ba85b7a1ba81a871b571b271975172b6879575a197515183b243b7a175a1ba41b73142105398b19897b4b38493849184b084518343814081a8418031) = box12133_1_gram81_run32 :=
  run_from_eq row12133Orientation.signs 32 26 0x60b26072b0626032b2a1ba71a271a2512130321021b7518772b6b7a6ba8587b470b3b173b7a1b5a175a17481ba71a871b271518772b68795ba85b7a1ba81a871b571b271975172b6879575a197515183b243b7a175a1ba41b73142105398b19897b4b38493849184b084518343814081a8418031 box12133_1_gram81_run0_eq (box12133_1_gram81_run32_eq)

def box12133_1_gram81 : Tree 12 := .close 58 0x60b26072b0626032b2a1ba71a271a2512130321021b7518772b6b7a6ba8587b470b3b173b7a1b5a175a17481ba71a871b271518772b68795ba85b7a1ba81a871b571b271975172b6879575a197515183b243b7a175a1ba41b73142105398b19897b4b38493849184b084518343814081a8418031
private theorem box12133_1_gram81_checked : box12133_1_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram79_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram81_run (by decide +kernel)

def box12133_1_gram79 : Tree 12 := .split 1 0x42a1 1 8 (135135560875757) box12133_1_gram80 box12133_1_gram81
private theorem box12133_1_gram79_checked : box12133_1_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram78_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram79_run box12133_1_gram79_left_eq box12133_1_gram79_right_eq box12133_1_gram80_checked box12133_1_gram81_checked

private def box12133_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram78_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_1_gram82_run0 : Option (Grid 12) := box12133_1_gram82_run0Rows.map Grid.ofRows
private theorem box12133_1_gram82_run0_eq : (box12133_1_gram78_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_1_gram82_run0 := by decide +kernel

private theorem box12133_1_gram82_run : box12133_1_gram78_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_1_gram82_run0 :=
  box12133_1_gram82_run0_eq

private def box12133_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram82_run0 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram82_left : Option (Grid 12) := box12133_1_gram82_leftRows.map Grid.ofRows
private theorem box12133_1_gram82_left_eq : splitChild? row12133Orientation.signs box12133_1_gram82_run0 0 0 1 8 (135135560875757) false = box12133_1_gram82_left := by decide +kernel

private def box12133_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram82_run0 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram82_right : Option (Grid 12) := box12133_1_gram82_rightRows.map Grid.ofRows
private theorem box12133_1_gram82_right_eq : splitChild? row12133Orientation.signs box12133_1_gram82_run0 0 0 1 8 (135135560875757) true = box12133_1_gram82_right := by decide +kernel

private def box12133_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram82_left.bind (run row12133Orientation.signs 32 0xb152b13232b1b371b271b7212130321021b772b65183b243b7a1b731b5805380324042105398b1985098ba8590b4ba84b38493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_1_gram83_run0 : Option (Grid 12) := box12133_1_gram83_run0Rows.map Grid.ofRows
private theorem box12133_1_gram83_run0_eq : (box12133_1_gram82_left.bind (run row12133Orientation.signs 32 0xb152b13232b1b371b271b7212130321021b772b65183b243b7a1b731b5805380324042105398b1985098ba8590b4ba84b38493849184b08443814081a8418031)) = box12133_1_gram83_run0 := by decide +kernel

private theorem box12133_1_gram83_run : box12133_1_gram82_left.bind (run row12133Orientation.signs 32 0xb152b13232b1b371b271b7212130321021b772b65183b243b7a1b731b5805380324042105398b1985098ba8590b4ba84b38493849184b08443814081a8418031) = box12133_1_gram83_run0 :=
  box12133_1_gram83_run0_eq

def box12133_1_gram83 : Tree 12 := .close 32 0xb152b13232b1b371b271b7212130321021b772b65183b243b7a1b731b5805380324042105398b1985098ba8590b4ba84b38493849184b08443814081a8418031
private theorem box12133_1_gram83_checked : box12133_1_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram82_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram83_run (by decide +kernel)

private def box12133_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram82_right.bind (run row12133Orientation.signs 5 0xb580b084518340818031))).map Grid.toRows)
private def box12133_1_gram84_run0 : Option (Grid 12) := box12133_1_gram84_run0Rows.map Grid.ofRows
private theorem box12133_1_gram84_run0_eq : (box12133_1_gram82_right.bind (run row12133Orientation.signs 5 0xb580b084518340818031)) = box12133_1_gram84_run0 := by decide +kernel

private theorem box12133_1_gram84_run : box12133_1_gram82_right.bind (run row12133Orientation.signs 5 0xb580b084518340818031) = box12133_1_gram84_run0 :=
  box12133_1_gram84_run0_eq

private def box12133_1_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram84_run0 0 0 4 8 (73899653343260) false).map Grid.toRows)
private def box12133_1_gram84_left : Option (Grid 12) := box12133_1_gram84_leftRows.map Grid.ofRows
private theorem box12133_1_gram84_left_eq : splitChild? row12133Orientation.signs box12133_1_gram84_run0 0 0 4 8 (73899653343260) false = box12133_1_gram84_left := by decide +kernel

private def box12133_1_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram84_run0 0 0 4 8 (73899653343260) true).map Grid.toRows)
private def box12133_1_gram84_right : Option (Grid 12) := box12133_1_gram84_rightRows.map Grid.ofRows
private theorem box12133_1_gram84_right_eq : splitChild? row12133Orientation.signs box12133_1_gram84_run0 0 0 4 8 (73899653343260) true = box12133_1_gram84_right := by decide +kernel

private def box12133_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram84_left.bind (run row12133Orientation.signs 23 0x21a551a4a2b12130321054b821b772b6b7a6ba85b243b7a1b5a1ba414210b498b198ba85ba84b38491844381a841))).map Grid.toRows)
private def box12133_1_gram85_run0 : Option (Grid 12) := box12133_1_gram85_run0Rows.map Grid.ofRows
private theorem box12133_1_gram85_run0_eq : (box12133_1_gram84_left.bind (run row12133Orientation.signs 23 0x21a551a4a2b12130321054b821b772b6b7a6ba85b243b7a1b5a1ba414210b498b198ba85ba84b38491844381a841)) = box12133_1_gram85_run0 := by decide +kernel

private theorem box12133_1_gram85_run : box12133_1_gram84_left.bind (run row12133Orientation.signs 23 0x21a551a4a2b12130321054b821b772b6b7a6ba85b243b7a1b5a1ba414210b498b198ba85ba84b38491844381a841) = box12133_1_gram85_run0 :=
  box12133_1_gram85_run0_eq

def box12133_1_gram85 : Tree 12 := .close 23 0x21a551a4a2b12130321054b821b772b6b7a6ba85b243b7a1b5a1ba414210b498b198ba85ba84b38491844381a841
private theorem box12133_1_gram85_checked : box12133_1_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram84_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram85_run (by decide +kernel)

private def box12133_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram84_right.bind (run row12133Orientation.signs 16 0x312021b772b6b7a671b3a652a2b1b7a1b2a1ba71b731b198ba85ba849184a841))).map Grid.toRows)
private def box12133_1_gram86_run0 : Option (Grid 12) := box12133_1_gram86_run0Rows.map Grid.ofRows
private theorem box12133_1_gram86_run0_eq : (box12133_1_gram84_right.bind (run row12133Orientation.signs 16 0x312021b772b6b7a671b3a652a2b1b7a1b2a1ba71b731b198ba85ba849184a841)) = box12133_1_gram86_run0 := by decide +kernel

private theorem box12133_1_gram86_run : box12133_1_gram84_right.bind (run row12133Orientation.signs 16 0x312021b772b6b7a671b3a652a2b1b7a1b2a1ba71b731b198ba85ba849184a841) = box12133_1_gram86_run0 :=
  box12133_1_gram86_run0_eq

def box12133_1_gram86 : Tree 12 := .close 16 0x312021b772b6b7a671b3a652a2b1b7a1b2a1ba71b731b198ba85ba849184a841
private theorem box12133_1_gram86_checked : box12133_1_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram84_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram86_run (by decide +kernel)

def box12133_1_gram84 : Tree 12 := .split 5 0xb580b084518340818031 4 8 (73899653343260) box12133_1_gram85 box12133_1_gram86
private theorem box12133_1_gram84_checked : box12133_1_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram82_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram84_run box12133_1_gram84_left_eq box12133_1_gram84_right_eq box12133_1_gram85_checked box12133_1_gram86_checked

def box12133_1_gram82 : Tree 12 := .split 1 0x42a1 1 8 (135135560875757) box12133_1_gram83 box12133_1_gram84
private theorem box12133_1_gram82_checked : box12133_1_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram78_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram82_run box12133_1_gram82_left_eq box12133_1_gram82_right_eq box12133_1_gram83_checked box12133_1_gram84_checked

def box12133_1_gram78 : Tree 12 := .split 8 0xb580ba84b084b4985398938443814081 1 10 (38411486819982) box12133_1_gram79 box12133_1_gram82
private theorem box12133_1_gram78_checked : box12133_1_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram58_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram78_run box12133_1_gram78_left_eq box12133_1_gram78_right_eq box12133_1_gram79_checked box12133_1_gram82_checked

def box12133_1_gram58 : Tree 12 := .split 1 0x8031 4 8 (54160013638720) box12133_1_gram59 box12133_1_gram78
theorem box12133_1_gram58_checked : box12133_1_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram58_run box12133_1_gram58_left_eq box12133_1_gram58_right_eq box12133_1_gram59_checked box12133_1_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
