module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram59_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram60_run0 : Option (Grid 11) := box17503_0_gram60_run0Rows.map Grid.ofRows
private theorem box17503_0_gram60_run0_eq : (box17503_0_gram59_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram60_run0 := by decide +kernel

private theorem box17503_0_gram60_run : box17503_0_gram59_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram60_run0 :=
  box17503_0_gram60_run0_eq

private def box17503_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram60_run0 0 0 1 10 (64583784694397) false).map Grid.toRows)
private def box17503_0_gram60_left : Option (Grid 11) := box17503_0_gram60_leftRows.map Grid.ofRows
private theorem box17503_0_gram60_left_eq : splitChild? row17503Orientation.signs box17503_0_gram60_run0 0 0 1 10 (64583784694397) false = box17503_0_gram60_left := by decide +kernel

private def box17503_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram60_run0 0 0 1 10 (64583784694397) true).map Grid.toRows)
private def box17503_0_gram60_right : Option (Grid 11) := box17503_0_gram60_rightRows.map Grid.ofRows
private theorem box17503_0_gram60_right_eq : splitChild? row17503Orientation.signs box17503_0_gram60_run0 0 0 1 10 (64583784694397) true = box17503_0_gram60_right := by decide +kernel

private def box17503_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram60_left.bind (run row17503Orientation.signs 2 0x84a172a1))).map Grid.toRows)
private def box17503_0_gram61_run0 : Option (Grid 11) := box17503_0_gram61_run0Rows.map Grid.ofRows
private theorem box17503_0_gram61_run0_eq : (box17503_0_gram60_left.bind (run row17503Orientation.signs 2 0x84a172a1)) = box17503_0_gram61_run0 := by decide +kernel

private theorem box17503_0_gram61_run : box17503_0_gram60_left.bind (run row17503Orientation.signs 2 0x84a172a1) = box17503_0_gram61_run0 :=
  box17503_0_gram61_run0_eq

private def box17503_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram61_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram61_left : Option (Grid 11) := box17503_0_gram61_leftRows.map Grid.ofRows
private theorem box17503_0_gram61_left_eq : splitChild? row17503Orientation.signs box17503_0_gram61_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram61_left := by decide +kernel

private def box17503_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram61_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram61_right : Option (Grid 11) := box17503_0_gram61_rightRows.map Grid.ofRows
private theorem box17503_0_gram61_right_eq : splitChild? row17503Orientation.signs box17503_0_gram61_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram61_right := by decide +kernel

private def box17503_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram61_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_0_gram62_run0 : Option (Grid 11) := box17503_0_gram62_run0Rows.map Grid.ofRows
private theorem box17503_0_gram62_run0_eq : (box17503_0_gram61_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_0_gram62_run0 := by decide +kernel

private theorem box17503_0_gram62_run : box17503_0_gram61_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_0_gram62_run0 :=
  box17503_0_gram62_run0_eq

private def box17503_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram62_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram62_left : Option (Grid 11) := box17503_0_gram62_leftRows.map Grid.ofRows
private theorem box17503_0_gram62_left_eq : splitChild? row17503Orientation.signs box17503_0_gram62_run0 0 0 1 8 (119229662738392) false = box17503_0_gram62_left := by decide +kernel

private def box17503_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram62_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram62_right : Option (Grid 11) := box17503_0_gram62_rightRows.map Grid.ofRows
private theorem box17503_0_gram62_right_eq : splitChild? row17503Orientation.signs box17503_0_gram62_run0 0 0 1 8 (119229662738392) true = box17503_0_gram62_right := by decide +kernel

private def box17503_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram62_left.bind (run row17503Orientation.signs 8 0x9281823121808230321021a9927697a192a172a1a98180312180))).map Grid.toRows)
private def box17503_0_gram63_run0 : Option (Grid 11) := box17503_0_gram63_run0Rows.map Grid.ofRows
private theorem box17503_0_gram63_run0_eq : (box17503_0_gram62_left.bind (run row17503Orientation.signs 8 0x9281823121808230321021a9927697a192a172a1a98180312180)) = box17503_0_gram63_run0 := by decide +kernel

private def box17503_0_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram63_run0.bind (run row17503Orientation.signs 5 0x92818231218082303210))).map Grid.toRows)
private def box17503_0_gram63_run8 : Option (Grid 11) := box17503_0_gram63_run8Rows.map Grid.ofRows
private theorem box17503_0_gram63_run8_eq : (box17503_0_gram63_run0.bind (run row17503Orientation.signs 5 0x92818231218082303210)) = box17503_0_gram63_run8 := by decide +kernel

private theorem box17503_0_gram63_run : box17503_0_gram62_left.bind (run row17503Orientation.signs 13 0x9281823121808230321021a9927697a192a172a1a98180312180) = box17503_0_gram63_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9281823121808230321021a9927697a192a172a1a98180312180 box17503_0_gram63_run0_eq (box17503_0_gram63_run8_eq)

def box17503_0_gram63 : Tree 11 := .close 13 0x9281823121808230321021a9927697a192a172a1a98180312180
private theorem box17503_0_gram63_checked : box17503_0_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram62_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram63_run (by decide +kernel)

private def box17503_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram62_right.bind (run row17503Orientation.signs 8 0x9052a041403150a892764381a04140319184908397a184a1a981938143818031))).map Grid.toRows)
private def box17503_0_gram64_run0 : Option (Grid 11) := box17503_0_gram64_run0Rows.map Grid.ofRows
private theorem box17503_0_gram64_run0_eq : (box17503_0_gram62_right.bind (run row17503Orientation.signs 8 0x9052a041403150a892764381a04140319184908397a184a1a981938143818031)) = box17503_0_gram64_run0 := by decide +kernel

private def box17503_0_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram64_run0.bind (run row17503Orientation.signs 8 0x9052a041403150a892764381a0414031))).map Grid.toRows)
private def box17503_0_gram64_run8 : Option (Grid 11) := box17503_0_gram64_run8Rows.map Grid.ofRows
private theorem box17503_0_gram64_run8_eq : (box17503_0_gram64_run0.bind (run row17503Orientation.signs 8 0x9052a041403150a892764381a0414031)) = box17503_0_gram64_run8 := by decide +kernel

private theorem box17503_0_gram64_run : box17503_0_gram62_right.bind (run row17503Orientation.signs 16 0x9052a041403150a892764381a04140319184908397a184a1a981938143818031) = box17503_0_gram64_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9052a041403150a892764381a04140319184908397a184a1a981938143818031 box17503_0_gram64_run0_eq (box17503_0_gram64_run8_eq)

private def box17503_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram64_run8 0 0 1 10 (51577403264202) false).map Grid.toRows)
private def box17503_0_gram64_left : Option (Grid 11) := box17503_0_gram64_leftRows.map Grid.ofRows
private theorem box17503_0_gram64_left_eq : splitChild? row17503Orientation.signs box17503_0_gram64_run8 0 0 1 10 (51577403264202) false = box17503_0_gram64_left := by decide +kernel

private def box17503_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram64_run8 0 0 1 10 (51577403264202) true).map Grid.toRows)
private def box17503_0_gram64_right : Option (Grid 11) := box17503_0_gram64_rightRows.map Grid.ofRows
private theorem box17503_0_gram64_right_eq : splitChild? row17503Orientation.signs box17503_0_gram64_run8 0 0 1 10 (51577403264202) true = box17503_0_gram64_right := by decide +kernel

private def box17503_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram64_left.bind (run row17503Orientation.signs 8 0x81323281823121802130321021a9927697a172a1a981))).map Grid.toRows)
private def box17503_0_gram65_run0 : Option (Grid 11) := box17503_0_gram65_run0Rows.map Grid.ofRows
private theorem box17503_0_gram65_run0_eq : (box17503_0_gram64_left.bind (run row17503Orientation.signs 8 0x81323281823121802130321021a9927697a172a1a981)) = box17503_0_gram65_run0 := by decide +kernel

private def box17503_0_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram65_run0.bind (run row17503Orientation.signs 3 0x813232818231))).map Grid.toRows)
private def box17503_0_gram65_run8 : Option (Grid 11) := box17503_0_gram65_run8Rows.map Grid.ofRows
private theorem box17503_0_gram65_run8_eq : (box17503_0_gram65_run0.bind (run row17503Orientation.signs 3 0x813232818231)) = box17503_0_gram65_run8 := by decide +kernel

private theorem box17503_0_gram65_run : box17503_0_gram64_left.bind (run row17503Orientation.signs 11 0x81323281823121802130321021a9927697a172a1a981) = box17503_0_gram65_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x81323281823121802130321021a9927697a172a1a981 box17503_0_gram65_run0_eq (box17503_0_gram65_run8_eq)

def box17503_0_gram65 : Tree 11 := .close 11 0x81323281823121802130321021a9927697a172a1a981
private theorem box17503_0_gram65_checked : box17503_0_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram64_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram65_run (by decide +kernel)

private def box17503_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram64_right.bind (run row17503Orientation.signs 8 0x8231218082302130321021a9927697a172a1a9802130321021a99276918497a184a172a190a1a981a081))).map Grid.toRows)
private def box17503_0_gram66_run0 : Option (Grid 11) := box17503_0_gram66_run0Rows.map Grid.ofRows
private theorem box17503_0_gram66_run0_eq : (box17503_0_gram64_right.bind (run row17503Orientation.signs 8 0x8231218082302130321021a9927697a172a1a9802130321021a99276918497a184a172a190a1a981a081)) = box17503_0_gram66_run0 := by decide +kernel

private def box17503_0_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram66_run0.bind (run row17503Orientation.signs 8 0x8231218082302130321021a9927697a172a1a9802130321021a9))).map Grid.toRows)
private def box17503_0_gram66_run8 : Option (Grid 11) := box17503_0_gram66_run8Rows.map Grid.ofRows
private theorem box17503_0_gram66_run8_eq : (box17503_0_gram66_run0.bind (run row17503Orientation.signs 8 0x8231218082302130321021a9927697a172a1a9802130321021a9)) = box17503_0_gram66_run8 := by decide +kernel

private def box17503_0_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram66_run8.bind (run row17503Orientation.signs 5 0x82312180823021303210))).map Grid.toRows)
private def box17503_0_gram66_run16 : Option (Grid 11) := box17503_0_gram66_run16Rows.map Grid.ofRows
private theorem box17503_0_gram66_run16_eq : (box17503_0_gram66_run8.bind (run row17503Orientation.signs 5 0x82312180823021303210)) = box17503_0_gram66_run16 := by decide +kernel

private theorem box17503_0_gram66_run : box17503_0_gram64_right.bind (run row17503Orientation.signs 21 0x8231218082302130321021a9927697a172a1a9802130321021a99276918497a184a172a190a1a981a081) = box17503_0_gram66_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8231218082302130321021a9927697a172a1a9802130321021a99276918497a184a172a190a1a981a081 box17503_0_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8231218082302130321021a9927697a172a1a9802130321021a9 box17503_0_gram66_run8_eq (box17503_0_gram66_run16_eq))

def box17503_0_gram66 : Tree 11 := .close 21 0x8231218082302130321021a9927697a172a1a9802130321021a99276918497a184a172a190a1a981a081
private theorem box17503_0_gram66_checked : box17503_0_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram64_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram66_run (by decide +kernel)

def box17503_0_gram64 : Tree 11 := .split 16 0x9052a041403150a892764381a04140319184908397a184a1a981938143818031 1 10 (51577403264202) box17503_0_gram65 box17503_0_gram66
private theorem box17503_0_gram64_checked : box17503_0_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram62_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram64_run box17503_0_gram64_left_eq box17503_0_gram64_right_eq box17503_0_gram65_checked box17503_0_gram66_checked

def box17503_0_gram62 : Tree 11 := .split 2 0x918484a1 1 8 (119229662738392) box17503_0_gram63 box17503_0_gram64
private theorem box17503_0_gram62_checked : box17503_0_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram62_run box17503_0_gram62_left_eq box17503_0_gram62_right_eq box17503_0_gram63_checked box17503_0_gram64_checked

private def box17503_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram61_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_0_gram67_run0 : Option (Grid 11) := box17503_0_gram67_run0Rows.map Grid.ofRows
private theorem box17503_0_gram67_run0_eq : (box17503_0_gram61_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_0_gram67_run0 := by decide +kernel

private theorem box17503_0_gram67_run : box17503_0_gram61_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_0_gram67_run0 :=
  box17503_0_gram67_run0_eq

private def box17503_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram67_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram67_left : Option (Grid 11) := box17503_0_gram67_leftRows.map Grid.ofRows
private theorem box17503_0_gram67_left_eq : splitChild? row17503Orientation.signs box17503_0_gram67_run0 0 0 1 8 (119229662738392) false = box17503_0_gram67_left := by decide +kernel

private def box17503_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram67_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram67_right : Option (Grid 11) := box17503_0_gram67_rightRows.map Grid.ofRows
private theorem box17503_0_gram67_right_eq : splitChild? row17503Orientation.signs box17503_0_gram67_run0 0 0 1 8 (119229662738392) true = box17503_0_gram67_right := by decide +kernel

private def box17503_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram67_left.bind (run row17503Orientation.signs 8 0x8210218782a5a285718387a182a172a180312180))).map Grid.toRows)
private def box17503_0_gram68_run0 : Option (Grid 11) := box17503_0_gram68_run0Rows.map Grid.ofRows
private theorem box17503_0_gram68_run0_eq : (box17503_0_gram67_left.bind (run row17503Orientation.signs 8 0x8210218782a5a285718387a182a172a180312180)) = box17503_0_gram68_run0 := by decide +kernel

private def box17503_0_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram68_run0.bind (run row17503Orientation.signs 2 0x82102187))).map Grid.toRows)
private def box17503_0_gram68_run8 : Option (Grid 11) := box17503_0_gram68_run8Rows.map Grid.ofRows
private theorem box17503_0_gram68_run8_eq : (box17503_0_gram68_run0.bind (run row17503Orientation.signs 2 0x82102187)) = box17503_0_gram68_run8 := by decide +kernel

private theorem box17503_0_gram68_run : box17503_0_gram67_left.bind (run row17503Orientation.signs 10 0x8210218782a5a285718387a182a172a180312180) = box17503_0_gram68_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8210218782a5a285718387a182a172a180312180 box17503_0_gram68_run0_eq (box17503_0_gram68_run8_eq)

def box17503_0_gram68 : Tree 11 := .close 10 0x8210218782a5a285718387a182a172a180312180
private theorem box17503_0_gram68_checked : box17503_0_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram68_run (by decide +kernel)

private def box17503_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram67_right.bind (run row17503Orientation.signs 8 0x51a8518353a887a3a381a341a041438140818031))).map Grid.toRows)
private def box17503_0_gram69_run0 : Option (Grid 11) := box17503_0_gram69_run0Rows.map Grid.ofRows
private theorem box17503_0_gram69_run0_eq : (box17503_0_gram67_right.bind (run row17503Orientation.signs 8 0x51a8518353a887a3a381a341a041438140818031)) = box17503_0_gram69_run0 := by decide +kernel

private def box17503_0_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram69_run0.bind (run row17503Orientation.signs 2 0x51a85183))).map Grid.toRows)
private def box17503_0_gram69_run8 : Option (Grid 11) := box17503_0_gram69_run8Rows.map Grid.ofRows
private theorem box17503_0_gram69_run8_eq : (box17503_0_gram69_run0.bind (run row17503Orientation.signs 2 0x51a85183)) = box17503_0_gram69_run8 := by decide +kernel

private theorem box17503_0_gram69_run : box17503_0_gram67_right.bind (run row17503Orientation.signs 10 0x51a8518353a887a3a381a341a041438140818031) = box17503_0_gram69_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a8518353a887a3a381a341a041438140818031 box17503_0_gram69_run0_eq (box17503_0_gram69_run8_eq)

private def box17503_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram69_run8 0 0 1 10 (51577403264202) false).map Grid.toRows)
private def box17503_0_gram69_left : Option (Grid 11) := box17503_0_gram69_leftRows.map Grid.ofRows
private theorem box17503_0_gram69_left_eq : splitChild? row17503Orientation.signs box17503_0_gram69_run8 0 0 1 10 (51577403264202) false = box17503_0_gram69_left := by decide +kernel

private def box17503_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram69_run8 0 0 1 10 (51577403264202) true).map Grid.toRows)
private def box17503_0_gram69_right : Option (Grid 11) := box17503_0_gram69_rightRows.map Grid.ofRows
private theorem box17503_0_gram69_right_eq : splitChild? row17503Orientation.signs box17503_0_gram69_run8 0 0 1 10 (51577403264202) true = box17503_0_gram69_right := by decide +kernel

private def box17503_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram69_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a97474a172a197817481a251827051879184708387a175a184a1))).map Grid.toRows)
private def box17503_0_gram70_run0 : Option (Grid 11) := box17503_0_gram70_run0Rows.map Grid.ofRows
private theorem box17503_0_gram70_run0_eq : (box17503_0_gram69_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a97474a172a197817481a251827051879184708387a175a184a1)) = box17503_0_gram70_run0 := by decide +kernel

private def box17503_0_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram70_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a97474a172a197817481))).map Grid.toRows)
private def box17503_0_gram70_run8 : Option (Grid 11) := box17503_0_gram70_run8Rows.map Grid.ofRows
private theorem box17503_0_gram70_run8_eq : (box17503_0_gram70_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a97474a172a197817481)) = box17503_0_gram70_run8 := by decide +kernel

private def box17503_0_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram70_run8.bind (run row17503Orientation.signs 3 0x321021a932a8))).map Grid.toRows)
private def box17503_0_gram70_run16 : Option (Grid 11) := box17503_0_gram70_run16Rows.map Grid.ofRows
private theorem box17503_0_gram70_run16_eq : (box17503_0_gram70_run8.bind (run row17503Orientation.signs 3 0x321021a932a8)) = box17503_0_gram70_run16 := by decide +kernel

private theorem box17503_0_gram70_run : box17503_0_gram69_left.bind (run row17503Orientation.signs 19 0x321021a932a8927682a5a285a97474a172a197817481a251827051879184708387a175a184a1) = box17503_0_gram70_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321021a932a8927682a5a285a97474a172a197817481a251827051879184708387a175a184a1 box17503_0_gram70_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a932a8927682a5a285a97474a172a197817481 box17503_0_gram70_run8_eq (box17503_0_gram70_run16_eq))

def box17503_0_gram70 : Tree 11 := .close 19 0x321021a932a8927682a5a285a97474a172a197817481a251827051879184708387a175a184a1
private theorem box17503_0_gram70_checked : box17503_0_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram69_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram70_run (by decide +kernel)

private def box17503_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram69_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a97497a174a182a172a197817481a251a98051879184908387a175a184a1a081))).map Grid.toRows)
private def box17503_0_gram71_run0 : Option (Grid 11) := box17503_0_gram71_run0Rows.map Grid.ofRows
private theorem box17503_0_gram71_run0_eq : (box17503_0_gram69_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a97497a174a182a172a197817481a251a98051879184908387a175a184a1a081)) = box17503_0_gram71_run0 := by decide +kernel

private def box17503_0_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram71_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a97497a174a182a172a197817481a251))).map Grid.toRows)
private def box17503_0_gram71_run8 : Option (Grid 11) := box17503_0_gram71_run8Rows.map Grid.ofRows
private theorem box17503_0_gram71_run8_eq : (box17503_0_gram71_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a97497a174a182a172a197817481a251)) = box17503_0_gram71_run8 := by decide +kernel

private def box17503_0_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram71_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276))).map Grid.toRows)
private def box17503_0_gram71_run16 : Option (Grid 11) := box17503_0_gram71_run16Rows.map Grid.ofRows
private theorem box17503_0_gram71_run16_eq : (box17503_0_gram71_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276)) = box17503_0_gram71_run16 := by decide +kernel

private theorem box17503_0_gram71_run : box17503_0_gram69_right.bind (run row17503Orientation.signs 22 0x218021308210321021a99276a97497a174a182a172a197817481a251a98051879184908387a175a184a1a081) = box17503_0_gram71_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x218021308210321021a99276a97497a174a182a172a197817481a251a98051879184908387a175a184a1a081 box17503_0_gram71_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x218021308210321021a99276a97497a174a182a172a197817481a251 box17503_0_gram71_run8_eq (box17503_0_gram71_run16_eq))

def box17503_0_gram71 : Tree 11 := .close 22 0x218021308210321021a99276a97497a174a182a172a197817481a251a98051879184908387a175a184a1a081
private theorem box17503_0_gram71_checked : box17503_0_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram69_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram71_run (by decide +kernel)

def box17503_0_gram69 : Tree 11 := .split 10 0x51a8518353a887a3a381a341a041438140818031 1 10 (51577403264202) box17503_0_gram70 box17503_0_gram71
private theorem box17503_0_gram69_checked : box17503_0_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram69_run box17503_0_gram69_left_eq box17503_0_gram69_right_eq box17503_0_gram70_checked box17503_0_gram71_checked

def box17503_0_gram67 : Tree 11 := .split 1 0x75a8 1 8 (119229662738392) box17503_0_gram68 box17503_0_gram69
private theorem box17503_0_gram67_checked : box17503_0_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram67_run box17503_0_gram67_left_eq box17503_0_gram67_right_eq box17503_0_gram68_checked box17503_0_gram69_checked

def box17503_0_gram61 : Tree 11 := .split 2 0x84a172a1 8 10 (-168634836135958) box17503_0_gram62 box17503_0_gram67
private theorem box17503_0_gram61_checked : box17503_0_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram60_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram61_run box17503_0_gram61_left_eq box17503_0_gram61_right_eq box17503_0_gram62_checked box17503_0_gram67_checked

private theorem box17503_0_gram72_run : box17503_0_gram60_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram60_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram60_right

private def box17503_0_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram60_right 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram72_left : Option (Grid 11) := box17503_0_gram72_leftRows.map Grid.ofRows
private theorem box17503_0_gram72_left_eq : splitChild? row17503Orientation.signs box17503_0_gram60_right 0 0 8 10 (-168634836135958) false = box17503_0_gram72_left := by decide +kernel

private def box17503_0_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram60_right 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram72_right : Option (Grid 11) := box17503_0_gram72_rightRows.map Grid.ofRows
private theorem box17503_0_gram72_right_eq : splitChild? row17503Orientation.signs box17503_0_gram60_right 0 0 8 10 (-168634836135958) true = box17503_0_gram72_right := by decide +kernel

private def box17503_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram72_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_0_gram73_run0 : Option (Grid 11) := box17503_0_gram73_run0Rows.map Grid.ofRows
private theorem box17503_0_gram73_run0_eq : (box17503_0_gram72_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_0_gram73_run0 := by decide +kernel

private theorem box17503_0_gram73_run : box17503_0_gram72_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_0_gram73_run0 :=
  box17503_0_gram73_run0_eq

private def box17503_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram73_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram73_left : Option (Grid 11) := box17503_0_gram73_leftRows.map Grid.ofRows
private theorem box17503_0_gram73_left_eq : splitChild? row17503Orientation.signs box17503_0_gram73_run0 0 0 1 8 (119229662738392) false = box17503_0_gram73_left := by decide +kernel

private def box17503_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram73_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram73_right : Option (Grid 11) := box17503_0_gram73_rightRows.map Grid.ofRows
private theorem box17503_0_gram73_right_eq : splitChild? row17503Orientation.signs box17503_0_gram73_run0 0 0 1 8 (119229662738392) true = box17503_0_gram73_right := by decide +kernel

private def box17503_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram73_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a28597a474a17481823132109184748384a1a981438187312180))).map Grid.toRows)
private def box17503_0_gram74_run0 : Option (Grid 11) := box17503_0_gram74_run0Rows.map Grid.ofRows
private theorem box17503_0_gram74_run0_eq : (box17503_0_gram73_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a28597a474a17481823132109184748384a1a981438187312180)) = box17503_0_gram74_run0 := by decide +kernel

private def box17503_0_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram74_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a28597a474a174818231))).map Grid.toRows)
private def box17503_0_gram74_run8 : Option (Grid 11) := box17503_0_gram74_run8Rows.map Grid.ofRows
private theorem box17503_0_gram74_run8_eq : (box17503_0_gram74_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a28597a474a174818231)) = box17503_0_gram74_run8 := by decide +kernel

private def box17503_0_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram74_run8.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_0_gram74_run16 : Option (Grid 11) := box17503_0_gram74_run16Rows.map Grid.ofRows
private theorem box17503_0_gram74_run16_eq : (box17503_0_gram74_run8.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_0_gram74_run16 := by decide +kernel

private theorem box17503_0_gram74_run : box17503_0_gram73_left.bind (run row17503Orientation.signs 18 0x9276976297a192a172a1a28597a474a17481823132109184748384a1a981438187312180) = box17503_0_gram74_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9276976297a192a172a1a28597a474a17481823132109184748384a1a981438187312180 box17503_0_gram74_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9276976297a192a172a1a28597a474a174818231 box17503_0_gram74_run8_eq (box17503_0_gram74_run16_eq))

def box17503_0_gram74 : Tree 11 := .close 18 0x9276976297a192a172a1a28597a474a17481823132109184748384a1a981438187312180
private theorem box17503_0_gram74_checked : box17503_0_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram73_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram74_run (by decide +kernel)

private def box17503_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram73_right.bind (run row17503Orientation.signs 6 0x9083938143819184a0818031))).map Grid.toRows)
private def box17503_0_gram75_run0 : Option (Grid 11) := box17503_0_gram75_run0Rows.map Grid.ofRows
private theorem box17503_0_gram75_run0_eq : (box17503_0_gram73_right.bind (run row17503Orientation.signs 6 0x9083938143819184a0818031)) = box17503_0_gram75_run0 := by decide +kernel

private theorem box17503_0_gram75_run : box17503_0_gram73_right.bind (run row17503Orientation.signs 6 0x9083938143819184a0818031) = box17503_0_gram75_run0 :=
  box17503_0_gram75_run0_eq

private def box17503_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram75_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram75_left : Option (Grid 11) := box17503_0_gram75_leftRows.map Grid.ofRows
private theorem box17503_0_gram75_left_eq : splitChild? row17503Orientation.signs box17503_0_gram75_run0 0 0 1 10 (77590166124592) false = box17503_0_gram75_left := by decide +kernel

private def box17503_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram75_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram75_right : Option (Grid 11) := box17503_0_gram75_rightRows.map Grid.ofRows
private theorem box17503_0_gram75_right_eq : splitChild? row17503Orientation.signs box17503_0_gram75_run0 0 0 1 10 (77590166124592) true = box17503_0_gram75_right := by decide +kernel

private def box17503_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram75_left.bind (run row17503Orientation.signs 8 0x54a190a1a67161945183a98053a864a7a67474a172a190a1a37142a064a771a474a17481a341a041403174834381a94151a8918487a184a1))).map Grid.toRows)
private def box17503_0_gram76_run0 : Option (Grid 11) := box17503_0_gram76_run0Rows.map Grid.ofRows
private theorem box17503_0_gram76_run0_eq : (box17503_0_gram75_left.bind (run row17503Orientation.signs 8 0x54a190a1a67161945183a98053a864a7a67474a172a190a1a37142a064a771a474a17481a341a041403174834381a94151a8918487a184a1)) = box17503_0_gram76_run0 := by decide +kernel

private def box17503_0_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram76_run0.bind (run row17503Orientation.signs 8 0x54a190a1a67161945183a98053a864a7a67474a172a190a1a37142a064a771a474a17481a341a041))).map Grid.toRows)
private def box17503_0_gram76_run8 : Option (Grid 11) := box17503_0_gram76_run8Rows.map Grid.ofRows
private theorem box17503_0_gram76_run8_eq : (box17503_0_gram76_run0.bind (run row17503Orientation.signs 8 0x54a190a1a67161945183a98053a864a7a67474a172a190a1a37142a064a771a474a17481a341a041)) = box17503_0_gram76_run8 := by decide +kernel

private def box17503_0_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram76_run8.bind (run row17503Orientation.signs 8 0x54a190a1a67161945183a98053a864a7a67474a172a190a1))).map Grid.toRows)
private def box17503_0_gram76_run16 : Option (Grid 11) := box17503_0_gram76_run16Rows.map Grid.ofRows
private theorem box17503_0_gram76_run16_eq : (box17503_0_gram76_run8.bind (run row17503Orientation.signs 8 0x54a190a1a67161945183a98053a864a7a67474a172a190a1)) = box17503_0_gram76_run16 := by decide +kernel

private def box17503_0_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram76_run16.bind (run row17503Orientation.signs 4 0x54a190a1a6716194))).map Grid.toRows)
private def box17503_0_gram76_run24 : Option (Grid 11) := box17503_0_gram76_run24Rows.map Grid.ofRows
private theorem box17503_0_gram76_run24_eq : (box17503_0_gram76_run16.bind (run row17503Orientation.signs 4 0x54a190a1a6716194)) = box17503_0_gram76_run24 := by decide +kernel

private theorem box17503_0_gram76_run : box17503_0_gram75_left.bind (run row17503Orientation.signs 28 0x54a190a1a67161945183a98053a864a7a67474a172a190a1a37142a064a771a474a17481a341a041403174834381a94151a8918487a184a1) = box17503_0_gram76_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x54a190a1a67161945183a98053a864a7a67474a172a190a1a37142a064a771a474a17481a341a041403174834381a94151a8918487a184a1 box17503_0_gram76_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x54a190a1a67161945183a98053a864a7a67474a172a190a1a37142a064a771a474a17481a341a041 box17503_0_gram76_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x54a190a1a67161945183a98053a864a7a67474a172a190a1 box17503_0_gram76_run16_eq (box17503_0_gram76_run24_eq)))

private def box17503_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram76_run24 0 0 8 10 (-181641217566153) false).map Grid.toRows)
private def box17503_0_gram76_left : Option (Grid 11) := box17503_0_gram76_leftRows.map Grid.ofRows
private theorem box17503_0_gram76_left_eq : splitChild? row17503Orientation.signs box17503_0_gram76_run24 0 0 8 10 (-181641217566153) false = box17503_0_gram76_left := by decide +kernel

private def box17503_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram76_run24 0 0 8 10 (-181641217566153) true).map Grid.toRows)
private def box17503_0_gram76_right : Option (Grid 11) := box17503_0_gram76_rightRows.map Grid.ofRows
private theorem box17503_0_gram76_right_eq : splitChild? row17503Orientation.signs box17503_0_gram76_run24 0 0 8 10 (-181641217566153) true = box17503_0_gram76_right := by decide +kernel

private def box17503_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram76_left.bind (run row17503Orientation.signs 8 0x52a1a2717261a2512180824021305120321061a921a991a851a850a87296429692767183504397a187a184a192a140a1a081a980))).map Grid.toRows)
private def box17503_0_gram77_run0 : Option (Grid 11) := box17503_0_gram77_run0Rows.map Grid.ofRows
private theorem box17503_0_gram77_run0_eq : (box17503_0_gram76_left.bind (run row17503Orientation.signs 8 0x52a1a2717261a2512180824021305120321061a921a991a851a850a87296429692767183504397a187a184a192a140a1a081a980)) = box17503_0_gram77_run0 := by decide +kernel

private def box17503_0_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram77_run0.bind (run row17503Orientation.signs 8 0x52a1a2717261a2512180824021305120321061a921a991a851a850a87296429692767183))).map Grid.toRows)
private def box17503_0_gram77_run8 : Option (Grid 11) := box17503_0_gram77_run8Rows.map Grid.ofRows
private theorem box17503_0_gram77_run8_eq : (box17503_0_gram77_run0.bind (run row17503Orientation.signs 8 0x52a1a2717261a2512180824021305120321061a921a991a851a850a87296429692767183)) = box17503_0_gram77_run8 := by decide +kernel

private def box17503_0_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram77_run8.bind (run row17503Orientation.signs 8 0x52a1a2717261a2512180824021305120321061a9))).map Grid.toRows)
private def box17503_0_gram77_run16 : Option (Grid 11) := box17503_0_gram77_run16Rows.map Grid.ofRows
private theorem box17503_0_gram77_run16_eq : (box17503_0_gram77_run8.bind (run row17503Orientation.signs 8 0x52a1a2717261a2512180824021305120321061a9)) = box17503_0_gram77_run16 := by decide +kernel

private def box17503_0_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram77_run16.bind (run row17503Orientation.signs 2 0x52a1a271))).map Grid.toRows)
private def box17503_0_gram77_run24 : Option (Grid 11) := box17503_0_gram77_run24Rows.map Grid.ofRows
private theorem box17503_0_gram77_run24_eq : (box17503_0_gram77_run16.bind (run row17503Orientation.signs 2 0x52a1a271)) = box17503_0_gram77_run24 := by decide +kernel

private theorem box17503_0_gram77_run : box17503_0_gram76_left.bind (run row17503Orientation.signs 26 0x52a1a2717261a2512180824021305120321061a921a991a851a850a87296429692767183504397a187a184a192a140a1a081a980) = box17503_0_gram77_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x52a1a2717261a2512180824021305120321061a921a991a851a850a87296429692767183504397a187a184a192a140a1a081a980 box17503_0_gram77_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x52a1a2717261a2512180824021305120321061a921a991a851a850a87296429692767183 box17503_0_gram77_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x52a1a2717261a2512180824021305120321061a9 box17503_0_gram77_run16_eq (box17503_0_gram77_run24_eq)))

def box17503_0_gram77 : Tree 11 := .close 26 0x52a1a2717261a2512180824021305120321061a921a991a851a850a87296429692767183504397a187a184a192a140a1a081a980
private theorem box17503_0_gram77_checked : box17503_0_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram76_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram77_run (by decide +kernel)

private def box17503_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram76_right.bind (run row17503Orientation.signs 7 0x75a161205183605253a851a850a8))).map Grid.toRows)
private def box17503_0_gram78_run0 : Option (Grid 11) := box17503_0_gram78_run0Rows.map Grid.ofRows
private theorem box17503_0_gram78_run0_eq : (box17503_0_gram76_right.bind (run row17503Orientation.signs 7 0x75a161205183605253a851a850a8)) = box17503_0_gram78_run0 := by decide +kernel

private theorem box17503_0_gram78_run : box17503_0_gram76_right.bind (run row17503Orientation.signs 7 0x75a161205183605253a851a850a8) = box17503_0_gram78_run0 :=
  box17503_0_gram78_run0_eq

private def box17503_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram78_run0 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram78_left : Option (Grid 11) := box17503_0_gram78_leftRows.map Grid.ofRows
private theorem box17503_0_gram78_left_eq : splitChild? row17503Orientation.signs box17503_0_gram78_run0 0 0 1 8 (131799318781384) false = box17503_0_gram78_left := by decide +kernel

private def box17503_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram78_run0 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram78_right : Option (Grid 11) := box17503_0_gram78_rightRows.map Grid.ofRows
private theorem box17503_0_gram78_right_eq : splitChild? row17503Orientation.signs box17503_0_gram78_run0 0 0 1 8 (131799318781384) true = box17503_0_gram78_right := by decide +kernel

private def box17503_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram78_left.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a182312180))).map Grid.toRows)
private def box17503_0_gram79_run0 : Option (Grid 11) := box17503_0_gram79_run0Rows.map Grid.ofRows
private theorem box17503_0_gram79_run0_eq : (box17503_0_gram78_left.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a182312180)) = box17503_0_gram79_run0 := by decide +kernel

private theorem box17503_0_gram79_run : box17503_0_gram78_left.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a182312180) = box17503_0_gram79_run0 :=
  box17503_0_gram79_run0_eq

def box17503_0_gram79 : Tree 11 := .close 7 0x21a77296a28597a192a182312180
private theorem box17503_0_gram79_checked : box17503_0_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram78_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram79_run (by decide +kernel)

private def box17503_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram78_right.bind (run row17503Orientation.signs 8 0x726172512180824021306120321061a921a951a84296927661949184718397a187a192a160a140a1a981a0818031))).map Grid.toRows)
private def box17503_0_gram80_run0 : Option (Grid 11) := box17503_0_gram80_run0Rows.map Grid.ofRows
private theorem box17503_0_gram80_run0_eq : (box17503_0_gram78_right.bind (run row17503Orientation.signs 8 0x726172512180824021306120321061a921a951a84296927661949184718397a187a192a160a140a1a981a0818031)) = box17503_0_gram80_run0 := by decide +kernel

private def box17503_0_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram80_run0.bind (run row17503Orientation.signs 8 0x726172512180824021306120321061a921a951a842969276619491847183))).map Grid.toRows)
private def box17503_0_gram80_run8 : Option (Grid 11) := box17503_0_gram80_run8Rows.map Grid.ofRows
private theorem box17503_0_gram80_run8_eq : (box17503_0_gram80_run0.bind (run row17503Orientation.signs 8 0x726172512180824021306120321061a921a951a842969276619491847183)) = box17503_0_gram80_run8 := by decide +kernel

private def box17503_0_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram80_run8.bind (run row17503Orientation.signs 7 0x7261725121808240213061203210))).map Grid.toRows)
private def box17503_0_gram80_run16 : Option (Grid 11) := box17503_0_gram80_run16Rows.map Grid.ofRows
private theorem box17503_0_gram80_run16_eq : (box17503_0_gram80_run8.bind (run row17503Orientation.signs 7 0x7261725121808240213061203210)) = box17503_0_gram80_run16 := by decide +kernel

private theorem box17503_0_gram80_run : box17503_0_gram78_right.bind (run row17503Orientation.signs 23 0x726172512180824021306120321061a921a951a84296927661949184718397a187a192a160a140a1a981a0818031) = box17503_0_gram80_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x726172512180824021306120321061a921a951a84296927661949184718397a187a192a160a140a1a981a0818031 box17503_0_gram80_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x726172512180824021306120321061a921a951a842969276619491847183 box17503_0_gram80_run8_eq (box17503_0_gram80_run16_eq))

def box17503_0_gram80 : Tree 11 := .close 23 0x726172512180824021306120321061a921a951a84296927661949184718397a187a192a160a140a1a981a0818031
private theorem box17503_0_gram80_checked : box17503_0_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram78_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram80_run (by decide +kernel)

def box17503_0_gram78 : Tree 11 := .split 7 0x75a161205183605253a851a850a8 1 8 (131799318781384) box17503_0_gram79 box17503_0_gram80
private theorem box17503_0_gram78_checked : box17503_0_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram76_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram78_run box17503_0_gram78_left_eq box17503_0_gram78_right_eq box17503_0_gram79_checked box17503_0_gram80_checked

def box17503_0_gram76 : Tree 11 := .split 28 0x54a190a1a67161945183a98053a864a7a67474a172a190a1a37142a064a771a474a17481a341a041403174834381a94151a8918487a184a1 8 10 (-181641217566153) box17503_0_gram77 box17503_0_gram78
private theorem box17503_0_gram76_checked : box17503_0_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram75_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram76_run box17503_0_gram76_left_eq box17503_0_gram76_right_eq box17503_0_gram77_checked box17503_0_gram78_checked

private def box17503_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram75_right.bind (run row17503Orientation.signs 8 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194a674718387a174a164a771a4718387a174a1a94191a891a471a4748387a184a1))).map Grid.toRows)
private def box17503_0_gram81_run0 : Option (Grid 11) := box17503_0_gram81_run0Rows.map Grid.ofRows
private theorem box17503_0_gram81_run0_eq : (box17503_0_gram75_right.bind (run row17503Orientation.signs 8 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194a674718387a174a164a771a4718387a174a1a94191a891a471a4748387a184a1)) = box17503_0_gram81_run0 := by decide +kernel

private def box17503_0_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram81_run0.bind (run row17503Orientation.signs 8 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194a674718387a174a164a771a4718387a1))).map Grid.toRows)
private def box17503_0_gram81_run8 : Option (Grid 11) := box17503_0_gram81_run8Rows.map Grid.ofRows
private theorem box17503_0_gram81_run8_eq : (box17503_0_gram81_run0.bind (run row17503Orientation.signs 8 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194a674718387a174a164a771a4718387a1)) = box17503_0_gram81_run8 := by decide +kernel

private def box17503_0_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram81_run8.bind (run row17503Orientation.signs 8 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194))).map Grid.toRows)
private def box17503_0_gram81_run16 : Option (Grid 11) := box17503_0_gram81_run16Rows.map Grid.ofRows
private theorem box17503_0_gram81_run16_eq : (box17503_0_gram81_run8.bind (run row17503Orientation.signs 8 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194)) = box17503_0_gram81_run16 := by decide +kernel

private def box17503_0_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram81_run16.bind (run row17503Orientation.signs 8 0xa852a2717261823121802130321061a921a97296))).map Grid.toRows)
private def box17503_0_gram81_run24 : Option (Grid 11) := box17503_0_gram81_run24Rows.map Grid.ofRows
private theorem box17503_0_gram81_run24_eq : (box17503_0_gram81_run16.bind (run row17503Orientation.signs 8 0xa852a2717261823121802130321061a921a97296)) = box17503_0_gram81_run24 := by decide +kernel

private def box17503_0_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram81_run24.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_0_gram81_run32 : Option (Grid 11) := box17503_0_gram81_run32Rows.map Grid.ofRows
private theorem box17503_0_gram81_run32_eq : (box17503_0_gram81_run24.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_0_gram81_run32 := by decide +kernel

private theorem box17503_0_gram81_run : box17503_0_gram75_right.bind (run row17503Orientation.signs 34 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194a674718387a174a164a771a4718387a174a1a94191a891a471a4748387a184a1) = box17503_0_gram81_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194a674718387a174a164a771a4718387a174a1a94191a891a471a4748387a184a1 box17503_0_gram81_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194a674718387a174a164a771a4718387a1 box17503_0_gram81_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194 box17503_0_gram81_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a2717261823121802130321061a921a97296 box17503_0_gram81_run24_eq (box17503_0_gram81_run32_eq))))

def box17503_0_gram81 : Tree 11 := .close 34 0xa852a2717261823121802130321061a921a972969276619497a192a172a1a67164a76194a674718387a174a164a771a4718387a174a1a94191a891a471a4748387a184a1
private theorem box17503_0_gram81_checked : box17503_0_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram75_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram81_run (by decide +kernel)

def box17503_0_gram75 : Tree 11 := .split 6 0x9083938143819184a0818031 1 10 (77590166124592) box17503_0_gram76 box17503_0_gram81
private theorem box17503_0_gram75_checked : box17503_0_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram73_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram75_run box17503_0_gram75_left_eq box17503_0_gram75_right_eq box17503_0_gram76_checked box17503_0_gram81_checked

def box17503_0_gram73 : Tree 11 := .split 1 0x84a1 1 8 (119229662738392) box17503_0_gram74 box17503_0_gram75
private theorem box17503_0_gram73_checked : box17503_0_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram72_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram73_run box17503_0_gram73_left_eq box17503_0_gram73_right_eq box17503_0_gram74_checked box17503_0_gram75_checked

private def box17503_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram72_right.bind (run row17503Orientation.signs 3 0x75a853a8a385))).map Grid.toRows)
private def box17503_0_gram82_run0 : Option (Grid 11) := box17503_0_gram82_run0Rows.map Grid.ofRows
private theorem box17503_0_gram82_run0_eq : (box17503_0_gram72_right.bind (run row17503Orientation.signs 3 0x75a853a8a385)) = box17503_0_gram82_run0 := by decide +kernel

private theorem box17503_0_gram82_run : box17503_0_gram72_right.bind (run row17503Orientation.signs 3 0x75a853a8a385) = box17503_0_gram82_run0 :=
  box17503_0_gram82_run0_eq

private def box17503_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram82_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram82_left : Option (Grid 11) := box17503_0_gram82_leftRows.map Grid.ofRows
private theorem box17503_0_gram82_left_eq : splitChild? row17503Orientation.signs box17503_0_gram82_run0 0 0 1 8 (119229662738392) false = box17503_0_gram82_left := by decide +kernel

private def box17503_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram82_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram82_right : Option (Grid 11) := box17503_0_gram82_rightRows.map Grid.ofRows
private theorem box17503_0_gram82_right_eq : splitChild? row17503Orientation.signs box17503_0_gram82_run0 0 0 1 8 (119229662738392) true = box17503_0_gram82_right := by decide +kernel

private def box17503_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram82_left.bind (run row17503Orientation.signs 8 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a2802180612053a882a5a28582a1a0814081a0418231a32121803210918484a1408180312180))).map Grid.toRows)
private def box17503_0_gram83_run0 : Option (Grid 11) := box17503_0_gram83_run0Rows.map Grid.ofRows
private theorem box17503_0_gram83_run0_eq : (box17503_0_gram82_left.bind (run row17503Orientation.signs 8 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a2802180612053a882a5a28582a1a0814081a0418231a32121803210918484a1408180312180)) = box17503_0_gram83_run0 := by decide +kernel

private def box17503_0_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram83_run0.bind (run row17503Orientation.signs 8 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a2802180612053a882a5a28582a1a0814081a0418231))).map Grid.toRows)
private def box17503_0_gram83_run8 : Option (Grid 11) := box17503_0_gram83_run8Rows.map Grid.ofRows
private theorem box17503_0_gram83_run8_eq : (box17503_0_gram83_run0.bind (run row17503Orientation.signs 8 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a2802180612053a882a5a28582a1a0814081a0418231)) = box17503_0_gram83_run8 := by decide +kernel

private def box17503_0_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram83_run8.bind (run row17503Orientation.signs 8 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a28021806120))).map Grid.toRows)
private def box17503_0_gram83_run16 : Option (Grid 11) := box17503_0_gram83_run16Rows.map Grid.ofRows
private theorem box17503_0_gram83_run16_eq : (box17503_0_gram83_run8.bind (run row17503Orientation.signs 8 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a28021806120)) = box17503_0_gram83_run16 := by decide +kernel

private def box17503_0_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram83_run16.bind (run row17503Orientation.signs 8 0x217671a46194645354a265829182637274a192a172a142a174814381))).map Grid.toRows)
private def box17503_0_gram83_run24 : Option (Grid 11) := box17503_0_gram83_run24Rows.map Grid.ofRows
private theorem box17503_0_gram83_run24_eq : (box17503_0_gram83_run16.bind (run row17503Orientation.signs 8 0x217671a46194645354a265829182637274a192a172a142a174814381)) = box17503_0_gram83_run24 := by decide +kernel

private def box17503_0_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram83_run24.bind (run row17503Orientation.signs 6 0x217671a46194645354a26582))).map Grid.toRows)
private def box17503_0_gram83_run32 : Option (Grid 11) := box17503_0_gram83_run32Rows.map Grid.ofRows
private theorem box17503_0_gram83_run32_eq : (box17503_0_gram83_run24.bind (run row17503Orientation.signs 6 0x217671a46194645354a26582)) = box17503_0_gram83_run32 := by decide +kernel

private theorem box17503_0_gram83_run : box17503_0_gram82_left.bind (run row17503Orientation.signs 38 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a2802180612053a882a5a28582a1a0814081a0418231a32121803210918484a1408180312180) = box17503_0_gram83_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a2802180612053a882a5a28582a1a0814081a0418231a32121803210918484a1408180312180 box17503_0_gram83_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a2802180612053a882a5a28582a1a0814081a0418231 box17503_0_gram83_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a28021806120 box17503_0_gram83_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x217671a46194645354a265829182637274a192a172a142a174814381 box17503_0_gram83_run24_eq (box17503_0_gram83_run32_eq))))

def box17503_0_gram83 : Tree 11 := .close 38 0x217671a46194645354a265829182637274a192a172a142a174814381328184a082a042a0a980a2802180612053a882a5a28582a1a0814081a0418231a32121803210918484a1408180312180
private theorem box17503_0_gram83_checked : box17503_0_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram82_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram83_run (by decide +kernel)

private def box17503_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram82_right.bind (run row17503Orientation.signs 4 0x4381518384a18031))).map Grid.toRows)
private def box17503_0_gram84_run0 : Option (Grid 11) := box17503_0_gram84_run0Rows.map Grid.ofRows
private theorem box17503_0_gram84_run0_eq : (box17503_0_gram82_right.bind (run row17503Orientation.signs 4 0x4381518384a18031)) = box17503_0_gram84_run0 := by decide +kernel

private theorem box17503_0_gram84_run : box17503_0_gram82_right.bind (run row17503Orientation.signs 4 0x4381518384a18031) = box17503_0_gram84_run0 :=
  box17503_0_gram84_run0_eq

private def box17503_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram84_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram84_left : Option (Grid 11) := box17503_0_gram84_leftRows.map Grid.ofRows
private theorem box17503_0_gram84_left_eq : splitChild? row17503Orientation.signs box17503_0_gram84_run0 0 0 1 10 (77590166124592) false = box17503_0_gram84_left := by decide +kernel

private def box17503_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram84_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram84_right : Option (Grid 11) := box17503_0_gram84_rightRows.map Grid.ofRows
private theorem box17503_0_gram84_right_eq : splitChild? row17503Orientation.signs box17503_0_gram84_run0 0 0 1 10 (77590166124592) true = box17503_0_gram84_right := by decide +kernel

private def box17503_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram84_left.bind (run row17503Orientation.signs 8 0x51839083745354a140a193814381a081a03153a851a8918475a184a1a381a371a341))).map Grid.toRows)
private def box17503_0_gram85_run0 : Option (Grid 11) := box17503_0_gram85_run0Rows.map Grid.ofRows
private theorem box17503_0_gram85_run0_eq : (box17503_0_gram84_left.bind (run row17503Orientation.signs 8 0x51839083745354a140a193814381a081a03153a851a8918475a184a1a381a371a341)) = box17503_0_gram85_run0 := by decide +kernel

private def box17503_0_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram85_run0.bind (run row17503Orientation.signs 8 0x51839083745354a140a193814381a081a031))).map Grid.toRows)
private def box17503_0_gram85_run8 : Option (Grid 11) := box17503_0_gram85_run8Rows.map Grid.ofRows
private theorem box17503_0_gram85_run8_eq : (box17503_0_gram85_run0.bind (run row17503Orientation.signs 8 0x51839083745354a140a193814381a081a031)) = box17503_0_gram85_run8 := by decide +kernel

private def box17503_0_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram85_run8.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_0_gram85_run16 : Option (Grid 11) := box17503_0_gram85_run16Rows.map Grid.ofRows
private theorem box17503_0_gram85_run16_eq : (box17503_0_gram85_run8.bind (run row17503Orientation.signs 1 0x5183)) = box17503_0_gram85_run16 := by decide +kernel

private theorem box17503_0_gram85_run : box17503_0_gram84_left.bind (run row17503Orientation.signs 17 0x51839083745354a140a193814381a081a03153a851a8918475a184a1a381a371a341) = box17503_0_gram85_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x51839083745354a140a193814381a081a03153a851a8918475a184a1a381a371a341 box17503_0_gram85_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x51839083745354a140a193814381a081a031 box17503_0_gram85_run8_eq (box17503_0_gram85_run16_eq))

private def box17503_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram85_run16 0 0 8 10 (-155628454705763) false).map Grid.toRows)
private def box17503_0_gram85_left : Option (Grid 11) := box17503_0_gram85_leftRows.map Grid.ofRows
private theorem box17503_0_gram85_left_eq : splitChild? row17503Orientation.signs box17503_0_gram85_run16 0 0 8 10 (-155628454705763) false = box17503_0_gram85_left := by decide +kernel

private def box17503_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram85_run16 0 0 8 10 (-155628454705763) true).map Grid.toRows)
private def box17503_0_gram85_right : Option (Grid 11) := box17503_0_gram85_rightRows.map Grid.ofRows
private theorem box17503_0_gram85_right_eq : splitChild? row17503Orientation.signs box17503_0_gram85_run16 0 0 8 10 (-155628454705763) true = box17503_0_gram85_right := by decide +kernel

private def box17503_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram85_left.bind (run row17503Orientation.signs 8 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371a2517031215051a850a871a49184a97497a184a174a170a17481a08184a0a980))).map Grid.toRows)
private def box17503_0_gram86_run0 : Option (Grid 11) := box17503_0_gram86_run0Rows.map Grid.ofRows
private theorem box17503_0_gram86_run0_eq : (box17503_0_gram85_left.bind (run row17503Orientation.signs 8 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371a2517031215051a850a871a49184a97497a184a174a170a17481a08184a0a980)) = box17503_0_gram86_run0 := by decide +kernel

private def box17503_0_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram86_run0.bind (run row17503Orientation.signs 8 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371a2517031215051a850a871a49184a974))).map Grid.toRows)
private def box17503_0_gram86_run8 : Option (Grid 11) := box17503_0_gram86_run8Rows.map Grid.ofRows
private theorem box17503_0_gram86_run8_eq : (box17503_0_gram86_run0.bind (run row17503Orientation.signs 8 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371a2517031215051a850a871a49184a974)) = box17503_0_gram86_run8 := by decide +kernel

private def box17503_0_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram86_run8.bind (run row17503Orientation.signs 8 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371))).map Grid.toRows)
private def box17503_0_gram86_run16 : Option (Grid 11) := box17503_0_gram86_run16Rows.map Grid.ofRows
private theorem box17503_0_gram86_run16_eq : (box17503_0_gram86_run8.bind (run row17503Orientation.signs 8 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371)) = box17503_0_gram86_run16 := by decide +kernel

private def box17503_0_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram86_run16.bind (run row17503Orientation.signs 5 0xa2808230a210321021a9))).map Grid.toRows)
private def box17503_0_gram86_run24 : Option (Grid 11) := box17503_0_gram86_run24Rows.map Grid.ofRows
private theorem box17503_0_gram86_run24_eq : (box17503_0_gram86_run16.bind (run row17503Orientation.signs 5 0xa2808230a210321021a9)) = box17503_0_gram86_run24 := by decide +kernel

private theorem box17503_0_gram86_run : box17503_0_gram85_left.bind (run row17503Orientation.signs 29 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371a2517031215051a850a871a49184a97497a184a174a170a17481a08184a0a980) = box17503_0_gram86_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371a2517031215051a850a871a49184a97497a184a174a170a17481a08184a0a980 box17503_0_gram86_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371a2517031215051a850a871a49184a974 box17503_0_gram86_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371 box17503_0_gram86_run16_eq (box17503_0_gram86_run24_eq)))

def box17503_0_gram86 : Tree 11 := .close 29 0xa2808230a210321021a9927682a5a974a07397a174a172a1a371a2517031215051a850a871a49184a97497a184a174a170a17481a08184a0a980
private theorem box17503_0_gram86_checked : box17503_0_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram85_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram86_run (by decide +kernel)

private def box17503_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram85_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28582a172a19781a251a980215051a850a8918487a184a1a081))).map Grid.toRows)
private def box17503_0_gram87_run0 : Option (Grid 11) := box17503_0_gram87_run0Rows.map Grid.ofRows
private theorem box17503_0_gram87_run0_eq : (box17503_0_gram85_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28582a172a19781a251a980215051a850a8918487a184a1a081)) = box17503_0_gram87_run0 := by decide +kernel

private def box17503_0_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram87_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28582a172a19781a251))).map Grid.toRows)
private def box17503_0_gram87_run8 : Option (Grid 11) := box17503_0_gram87_run8Rows.map Grid.ofRows
private theorem box17503_0_gram87_run8_eq : (box17503_0_gram87_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28582a172a19781a251)) = box17503_0_gram87_run8 := by decide +kernel

private def box17503_0_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram87_run8.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_0_gram87_run16 : Option (Grid 11) := box17503_0_gram87_run16Rows.map Grid.ofRows
private theorem box17503_0_gram87_run16_eq : (box17503_0_gram87_run8.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_0_gram87_run16 := by decide +kernel

private theorem box17503_0_gram87_run : box17503_0_gram85_right.bind (run row17503Orientation.signs 18 0x321021a932a8927682a5a28582a172a19781a251a980215051a850a8918487a184a1a081) = box17503_0_gram87_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321021a932a8927682a5a28582a172a19781a251a980215051a850a8918487a184a1a081 box17503_0_gram87_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a932a8927682a5a28582a172a19781a251 box17503_0_gram87_run8_eq (box17503_0_gram87_run16_eq))

def box17503_0_gram87 : Tree 11 := .close 18 0x321021a932a8927682a5a28582a172a19781a251a980215051a850a8918487a184a1a081
private theorem box17503_0_gram87_checked : box17503_0_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram85_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram87_run (by decide +kernel)

def box17503_0_gram85 : Tree 11 := .split 17 0x51839083745354a140a193814381a081a03153a851a8918475a184a1a381a371a341 8 10 (-155628454705763) box17503_0_gram86 box17503_0_gram87
private theorem box17503_0_gram85_checked : box17503_0_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram84_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram85_run box17503_0_gram85_left_eq box17503_0_gram85_right_eq box17503_0_gram86_checked box17503_0_gram87_checked

private def box17503_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram84_right.bind (run row17503Orientation.signs 8 0x504354a1518353a8a341a0414381408151a891a484a1a371))).map Grid.toRows)
private def box17503_0_gram88_run0 : Option (Grid 11) := box17503_0_gram88_run0Rows.map Grid.ofRows
private theorem box17503_0_gram88_run0_eq : (box17503_0_gram84_right.bind (run row17503Orientation.signs 8 0x504354a1518353a8a341a0414381408151a891a484a1a371)) = box17503_0_gram88_run0 := by decide +kernel

private def box17503_0_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram88_run0.bind (run row17503Orientation.signs 4 0x504354a1518353a8))).map Grid.toRows)
private def box17503_0_gram88_run8 : Option (Grid 11) := box17503_0_gram88_run8Rows.map Grid.ofRows
private theorem box17503_0_gram88_run8_eq : (box17503_0_gram88_run0.bind (run row17503Orientation.signs 4 0x504354a1518353a8)) = box17503_0_gram88_run8 := by decide +kernel

private theorem box17503_0_gram88_run : box17503_0_gram84_right.bind (run row17503Orientation.signs 12 0x504354a1518353a8a341a0414381408151a891a484a1a371) = box17503_0_gram88_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504354a1518353a8a341a0414381408151a891a484a1a371 box17503_0_gram88_run0_eq (box17503_0_gram88_run8_eq)

private def box17503_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram88_run8 0 0 8 10 (-155628454705763) false).map Grid.toRows)
private def box17503_0_gram88_left : Option (Grid 11) := box17503_0_gram88_leftRows.map Grid.ofRows
private theorem box17503_0_gram88_left_eq : splitChild? row17503Orientation.signs box17503_0_gram88_run8 0 0 8 10 (-155628454705763) false = box17503_0_gram88_left := by decide +kernel

private def box17503_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram88_run8 0 0 8 10 (-155628454705763) true).map Grid.toRows)
private def box17503_0_gram88_right : Option (Grid 11) := box17503_0_gram88_rightRows.map Grid.ofRows
private theorem box17503_0_gram88_right_eq : splitChild? row17503Orientation.signs box17503_0_gram88_run8 0 0 8 10 (-155628454705763) true = box17503_0_gram88_right := by decide +kernel

private def box17503_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram88_left.bind (run row17503Orientation.signs 8 0x64a7a67474a1612064a7a38571a49083605274a17481938150a89184748387a184a1a081))).map Grid.toRows)
private def box17503_0_gram89_run0 : Option (Grid 11) := box17503_0_gram89_run0Rows.map Grid.ofRows
private theorem box17503_0_gram89_run0_eq : (box17503_0_gram88_left.bind (run row17503Orientation.signs 8 0x64a7a67474a1612064a7a38571a49083605274a17481938150a89184748387a184a1a081)) = box17503_0_gram89_run0 := by decide +kernel

private def box17503_0_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram89_run0.bind (run row17503Orientation.signs 8 0x64a7a67474a1612064a7a38571a49083605274a1))).map Grid.toRows)
private def box17503_0_gram89_run8 : Option (Grid 11) := box17503_0_gram89_run8Rows.map Grid.ofRows
private theorem box17503_0_gram89_run8_eq : (box17503_0_gram89_run0.bind (run row17503Orientation.signs 8 0x64a7a67474a1612064a7a38571a49083605274a1)) = box17503_0_gram89_run8 := by decide +kernel

private def box17503_0_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram89_run8.bind (run row17503Orientation.signs 2 0x64a7a674))).map Grid.toRows)
private def box17503_0_gram89_run16 : Option (Grid 11) := box17503_0_gram89_run16Rows.map Grid.ofRows
private theorem box17503_0_gram89_run16_eq : (box17503_0_gram89_run8.bind (run row17503Orientation.signs 2 0x64a7a674)) = box17503_0_gram89_run16 := by decide +kernel

private theorem box17503_0_gram89_run : box17503_0_gram88_left.bind (run row17503Orientation.signs 18 0x64a7a67474a1612064a7a38571a49083605274a17481938150a89184748387a184a1a081) = box17503_0_gram89_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x64a7a67474a1612064a7a38571a49083605274a17481938150a89184748387a184a1a081 box17503_0_gram89_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x64a7a67474a1612064a7a38571a49083605274a1 box17503_0_gram89_run8_eq (box17503_0_gram89_run16_eq))

private def box17503_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram89_run16 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram89_left : Option (Grid 11) := box17503_0_gram89_leftRows.map Grid.ofRows
private theorem box17503_0_gram89_left_eq : splitChild? row17503Orientation.signs box17503_0_gram89_run16 0 0 1 8 (131799318781384) false = box17503_0_gram89_left := by decide +kernel

private def box17503_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram89_run16 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram89_right : Option (Grid 11) := box17503_0_gram89_rightRows.map Grid.ofRows
private theorem box17503_0_gram89_right_eq : splitChild? row17503Orientation.signs box17503_0_gram89_run16 0 0 1 8 (131799318781384) true = box17503_0_gram89_right := by decide +kernel

private def box17503_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram89_left.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a28597a187a192a1a981a38182312180))).map Grid.toRows)
private def box17503_0_gram90_run0 : Option (Grid 11) := box17503_0_gram90_run0Rows.map Grid.ofRows
private theorem box17503_0_gram90_run0_eq : (box17503_0_gram89_left.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a28597a187a192a1a981a38182312180)) = box17503_0_gram90_run0 := by decide +kernel

private def box17503_0_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram90_run0.bind (run row17503Orientation.signs 5 0x321032a82187729682a5))).map Grid.toRows)
private def box17503_0_gram90_run8 : Option (Grid 11) := box17503_0_gram90_run8Rows.map Grid.ofRows
private theorem box17503_0_gram90_run8_eq : (box17503_0_gram90_run0.bind (run row17503Orientation.signs 5 0x321032a82187729682a5)) = box17503_0_gram90_run8 := by decide +kernel

private theorem box17503_0_gram90_run : box17503_0_gram89_left.bind (run row17503Orientation.signs 13 0x321032a82187729682a5a28597a187a192a1a981a38182312180) = box17503_0_gram90_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a82187729682a5a28597a187a192a1a981a38182312180 box17503_0_gram90_run0_eq (box17503_0_gram90_run8_eq)

def box17503_0_gram90 : Tree 11 := .close 13 0x321032a82187729682a5a28597a187a192a1a981a38182312180
private theorem box17503_0_gram90_checked : box17503_0_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram89_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram90_run (by decide +kernel)

private def box17503_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram89_right.bind (run row17503Orientation.signs 8 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a9802180215075a853a851a850a8518761949184718387a184a170a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram91_run0 : Option (Grid 11) := box17503_0_gram91_run0Rows.map Grid.ofRows
private theorem box17503_0_gram91_run0_eq : (box17503_0_gram89_right.bind (run row17503Orientation.signs 8 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a9802180215075a853a851a850a8518761949184718387a184a170a1a381a0818031)) = box17503_0_gram91_run0 := by decide +kernel

private def box17503_0_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram91_run0.bind (run row17503Orientation.signs 8 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a9802180215075a853a851a850a851876194))).map Grid.toRows)
private def box17503_0_gram91_run8 : Option (Grid 11) := box17503_0_gram91_run8Rows.map Grid.ofRows
private theorem box17503_0_gram91_run8_eq : (box17503_0_gram91_run0.bind (run row17503Orientation.signs 8 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a9802180215075a853a851a850a851876194)) = box17503_0_gram91_run8 := by decide +kernel

private def box17503_0_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram91_run8.bind (run row17503Orientation.signs 8 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a980))).map Grid.toRows)
private def box17503_0_gram91_run16 : Option (Grid 11) := box17503_0_gram91_run16Rows.map Grid.ofRows
private theorem box17503_0_gram91_run16_eq : (box17503_0_gram91_run8.bind (run row17503Orientation.signs 8 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a980)) = box17503_0_gram91_run16 := by decide +kernel

private def box17503_0_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram91_run16.bind (run row17503Orientation.signs 8 0x4093405390625062605254a192a190a160a140a1))).map Grid.toRows)
private def box17503_0_gram91_run24 : Option (Grid 11) := box17503_0_gram91_run24Rows.map Grid.ofRows
private theorem box17503_0_gram91_run24_eq : (box17503_0_gram91_run16.bind (run row17503Orientation.signs 8 0x4093405390625062605254a192a190a160a140a1)) = box17503_0_gram91_run24 := by decide +kernel

private def box17503_0_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram91_run24.bind (run row17503Orientation.signs 2 0x40934053))).map Grid.toRows)
private def box17503_0_gram91_run32 : Option (Grid 11) := box17503_0_gram91_run32Rows.map Grid.ofRows
private theorem box17503_0_gram91_run32_eq : (box17503_0_gram91_run24.bind (run row17503Orientation.signs 2 0x40934053)) = box17503_0_gram91_run32 := by decide +kernel

private theorem box17503_0_gram91_run : box17503_0_gram89_right.bind (run row17503Orientation.signs 34 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a9802180215075a853a851a850a8518761949184718387a184a170a1a381a0818031) = box17503_0_gram91_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a9802180215075a853a851a850a8518761949184718387a184a170a1a381a0818031 box17503_0_gram91_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a9802180215075a853a851a850a851876194 box17503_0_gram91_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a980 box17503_0_gram91_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4093405390625062605254a192a190a160a140a1 box17503_0_gram91_run24_eq (box17503_0_gram91_run32_eq))))

def box17503_0_gram91 : Tree 11 := .close 34 0x4093405390625062605254a192a190a160a140a193814381a6716571a071a2517031a9802180215075a853a851a850a8518761949184718387a184a170a1a381a0818031
private theorem box17503_0_gram91_checked : box17503_0_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram89_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram91_run (by decide +kernel)

def box17503_0_gram89 : Tree 11 := .split 18 0x64a7a67474a1612064a7a38571a49083605274a17481938150a89184748387a184a1a081 1 8 (131799318781384) box17503_0_gram90 box17503_0_gram91
private theorem box17503_0_gram89_checked : box17503_0_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram88_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram89_run box17503_0_gram89_left_eq box17503_0_gram89_right_eq box17503_0_gram90_checked box17503_0_gram91_checked

private def box17503_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram88_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572a19781a3718271a25172518731a980215075a851a850a8518771a4908387a174a174819381a081918487a3a08384a1a381))).map Grid.toRows)
private def box17503_0_gram92_run0 : Option (Grid 11) := box17503_0_gram92_run0Rows.map Grid.ofRows
private theorem box17503_0_gram92_run0_eq : (box17503_0_gram88_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572a19781a3718271a25172518731a980215075a851a850a8518771a4908387a174a174819381a081918487a3a08384a1a381)) = box17503_0_gram92_run0 := by decide +kernel

private def box17503_0_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram92_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572a19781a3718271a25172518731a980215075a851a850a8518771a4908387a174a1))).map Grid.toRows)
private def box17503_0_gram92_run8 : Option (Grid 11) := box17503_0_gram92_run8Rows.map Grid.ofRows
private theorem box17503_0_gram92_run8_eq : (box17503_0_gram92_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572a19781a3718271a25172518731a980215075a851a850a8518771a4908387a174a1)) = box17503_0_gram92_run8 := by decide +kernel

private def box17503_0_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram92_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572a19781a3718271a25172518731a9802150))).map Grid.toRows)
private def box17503_0_gram92_run16 : Option (Grid 11) := box17503_0_gram92_run16Rows.map Grid.ofRows
private theorem box17503_0_gram92_run16_eq : (box17503_0_gram92_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572a19781a3718271a25172518731a9802150)) = box17503_0_gram92_run16 := by decide +kernel

private def box17503_0_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram92_run16.bind (run row17503Orientation.signs 6 0x312021a932a89276a28572a1))).map Grid.toRows)
private def box17503_0_gram92_run24 : Option (Grid 11) := box17503_0_gram92_run24Rows.map Grid.ofRows
private theorem box17503_0_gram92_run24_eq : (box17503_0_gram92_run16.bind (run row17503Orientation.signs 6 0x312021a932a89276a28572a1)) = box17503_0_gram92_run24 := by decide +kernel

private theorem box17503_0_gram92_run : box17503_0_gram88_right.bind (run row17503Orientation.signs 30 0x312021a932a89276a28572a19781a3718271a25172518731a980215075a851a850a8518771a4908387a174a174819381a081918487a3a08384a1a381) = box17503_0_gram92_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312021a932a89276a28572a19781a3718271a25172518731a980215075a851a850a8518771a4908387a174a174819381a081918487a3a08384a1a381 box17503_0_gram92_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a932a89276a28572a19781a3718271a25172518731a980215075a851a850a8518771a4908387a174a1 box17503_0_gram92_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a89276a28572a19781a3718271a25172518731a9802150 box17503_0_gram92_run16_eq (box17503_0_gram92_run24_eq)))

def box17503_0_gram92 : Tree 11 := .close 30 0x312021a932a89276a28572a19781a3718271a25172518731a980215075a851a850a8518771a4908387a174a174819381a081918487a3a08384a1a381
private theorem box17503_0_gram92_checked : box17503_0_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram88_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram92_run (by decide +kernel)

def box17503_0_gram88 : Tree 11 := .split 12 0x504354a1518353a8a341a0414381408151a891a484a1a371 8 10 (-155628454705763) box17503_0_gram89 box17503_0_gram92
private theorem box17503_0_gram88_checked : box17503_0_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram84_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram88_run box17503_0_gram88_left_eq box17503_0_gram88_right_eq box17503_0_gram89_checked box17503_0_gram92_checked

def box17503_0_gram84 : Tree 11 := .split 4 0x4381518384a18031 1 10 (77590166124592) box17503_0_gram85 box17503_0_gram88
private theorem box17503_0_gram84_checked : box17503_0_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram82_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram84_run box17503_0_gram84_left_eq box17503_0_gram84_right_eq box17503_0_gram85_checked box17503_0_gram88_checked

def box17503_0_gram82 : Tree 11 := .split 3 0x75a853a8a385 1 8 (119229662738392) box17503_0_gram83 box17503_0_gram84
private theorem box17503_0_gram82_checked : box17503_0_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram72_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram82_run box17503_0_gram82_left_eq box17503_0_gram82_right_eq box17503_0_gram83_checked box17503_0_gram84_checked

def box17503_0_gram72 : Tree 11 := .split 0 0x0 8 10 (-168634836135958) box17503_0_gram73 box17503_0_gram82
private theorem box17503_0_gram72_checked : box17503_0_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram60_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram72_run box17503_0_gram72_left_eq box17503_0_gram72_right_eq box17503_0_gram73_checked box17503_0_gram82_checked

def box17503_0_gram60 : Tree 11 := .split 1 0x8031 1 10 (64583784694397) box17503_0_gram61 box17503_0_gram72
theorem box17503_0_gram60_checked : box17503_0_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram60_run box17503_0_gram60_left_eq box17503_0_gram60_right_eq box17503_0_gram61_checked box17503_0_gram72_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
