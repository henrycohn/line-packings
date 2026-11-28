module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds

/-! # Gram checks for row 17156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_12_gram56_run : box17156_12_gram0_right.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram0_right :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram0_right

private def box17156_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram0_right 0 0 1 2 (81729521715704) false).map Grid.toRows)
private def box17156_12_gram56_left : Option (Grid 12) := box17156_12_gram56_leftRows.map Grid.ofRows
private theorem box17156_12_gram56_left_eq : splitChild? row17156Orientation.signs box17156_12_gram0_right 0 0 1 2 (81729521715704) false = box17156_12_gram56_left := by decide +kernel

private def box17156_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram0_right 0 0 1 2 (81729521715704) true).map Grid.toRows)
private def box17156_12_gram56_right : Option (Grid 12) := box17156_12_gram56_rightRows.map Grid.ofRows
private theorem box17156_12_gram56_right_eq : splitChild? row17156Orientation.signs box17156_12_gram0_right 0 0 1 2 (81729521715704) true = box17156_12_gram56_right := by decide +kernel

private def box17156_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram56_left.bind (run row17156Orientation.signs 2 0x43104021))).map Grid.toRows)
private def box17156_12_gram57_run0 : Option (Grid 12) := box17156_12_gram57_run0Rows.map Grid.ofRows
private theorem box17156_12_gram57_run0_eq : (box17156_12_gram56_left.bind (run row17156Orientation.signs 2 0x43104021)) = box17156_12_gram57_run0 := by decide +kernel

private theorem box17156_12_gram57_run : box17156_12_gram56_left.bind (run row17156Orientation.signs 2 0x43104021) = box17156_12_gram57_run0 :=
  box17156_12_gram57_run0_eq

private def box17156_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram57_run0 0 0 1 6 (-75137100611486) false).map Grid.toRows)
private def box17156_12_gram57_left : Option (Grid 12) := box17156_12_gram57_leftRows.map Grid.ofRows
private theorem box17156_12_gram57_left_eq : splitChild? row17156Orientation.signs box17156_12_gram57_run0 0 0 1 6 (-75137100611486) false = box17156_12_gram57_left := by decide +kernel

private def box17156_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram57_run0 0 0 1 6 (-75137100611486) true).map Grid.toRows)
private def box17156_12_gram57_right : Option (Grid 12) := box17156_12_gram57_rightRows.map Grid.ofRows
private theorem box17156_12_gram57_right_eq : splitChild? row17156Orientation.signs box17156_12_gram57_run0 0 0 1 6 (-75137100611486) true = box17156_12_gram57_right := by decide +kernel

private theorem box17156_12_gram58_run : box17156_12_gram57_left.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram57_left :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram57_left

private def box17156_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram57_left 0 0 1 2 (54158841600081) false).map Grid.toRows)
private def box17156_12_gram58_left : Option (Grid 12) := box17156_12_gram58_leftRows.map Grid.ofRows
private theorem box17156_12_gram58_left_eq : splitChild? row17156Orientation.signs box17156_12_gram57_left 0 0 1 2 (54158841600081) false = box17156_12_gram58_left := by decide +kernel

private def box17156_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram57_left 0 0 1 2 (54158841600081) true).map Grid.toRows)
private def box17156_12_gram58_right : Option (Grid 12) := box17156_12_gram58_rightRows.map Grid.ofRows
private theorem box17156_12_gram58_right_eq : splitChild? row17156Orientation.signs box17156_12_gram57_left 0 0 1 2 (54158841600081) true = box17156_12_gram58_right := by decide +kernel

private def box17156_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram58_left.bind (run row17156Orientation.signs 3 0x634143213210))).map Grid.toRows)
private def box17156_12_gram59_run0 : Option (Grid 12) := box17156_12_gram59_run0Rows.map Grid.ofRows
private theorem box17156_12_gram59_run0_eq : (box17156_12_gram58_left.bind (run row17156Orientation.signs 3 0x634143213210)) = box17156_12_gram59_run0 := by decide +kernel

private theorem box17156_12_gram59_run : box17156_12_gram58_left.bind (run row17156Orientation.signs 3 0x634143213210) = box17156_12_gram59_run0 :=
  box17156_12_gram59_run0_eq

private def box17156_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram59_run0 0 0 1 6 (-97379342164345) false).map Grid.toRows)
private def box17156_12_gram59_left : Option (Grid 12) := box17156_12_gram59_leftRows.map Grid.ofRows
private theorem box17156_12_gram59_left_eq : splitChild? row17156Orientation.signs box17156_12_gram59_run0 0 0 1 6 (-97379342164345) false = box17156_12_gram59_left := by decide +kernel

private def box17156_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram59_run0 0 0 1 6 (-97379342164345) true).map Grid.toRows)
private def box17156_12_gram59_right : Option (Grid 12) := box17156_12_gram59_rightRows.map Grid.ofRows
private theorem box17156_12_gram59_right_eq : splitChild? row17156Orientation.signs box17156_12_gram59_run0 0 0 1 6 (-97379342164345) true = box17156_12_gram59_right := by decide +kernel

private def box17156_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram59_left.bind (run row17156Orientation.signs 15 0x62a7a621a276a67171627164743273647352326163416321432132616310))).map Grid.toRows)
private def box17156_12_gram60_run0 : Option (Grid 12) := box17156_12_gram60_run0Rows.map Grid.ofRows
private theorem box17156_12_gram60_run0_eq : (box17156_12_gram59_left.bind (run row17156Orientation.signs 15 0x62a7a621a276a67171627164743273647352326163416321432132616310)) = box17156_12_gram60_run0 := by decide +kernel

private theorem box17156_12_gram60_run : box17156_12_gram59_left.bind (run row17156Orientation.signs 15 0x62a7a621a276a67171627164743273647352326163416321432132616310) = box17156_12_gram60_run0 :=
  box17156_12_gram60_run0_eq

def box17156_12_gram60 : Tree 12 := .close 15 0x62a7a621a276a67171627164743273647352326163416321432132616310
private theorem box17156_12_gram60_checked : box17156_12_gram60.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram60_run (by decide +kernel)

private def box17156_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram59_right.bind (run row17156Orientation.signs 3 0x306163416310))).map Grid.toRows)
private def box17156_12_gram61_run0 : Option (Grid 12) := box17156_12_gram61_run0Rows.map Grid.ofRows
private theorem box17156_12_gram61_run0_eq : (box17156_12_gram59_right.bind (run row17156Orientation.signs 3 0x306163416310)) = box17156_12_gram61_run0 := by decide +kernel

private theorem box17156_12_gram61_run : box17156_12_gram59_right.bind (run row17156Orientation.signs 3 0x306163416310) = box17156_12_gram61_run0 :=
  box17156_12_gram61_run0_eq

def box17156_12_gram61 : Tree 12 := .close 3 0x306163416310
private theorem box17156_12_gram61_checked : box17156_12_gram61.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram61_run (by decide +kernel)

def box17156_12_gram59 : Tree 12 := .split 3 0x634143213210 1 6 (-97379342164345) box17156_12_gram60 box17156_12_gram61
private theorem box17156_12_gram59_checked : box17156_12_gram59.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram59_run box17156_12_gram59_left_eq box17156_12_gram59_right_eq box17156_12_gram60_checked box17156_12_gram61_checked

private def box17156_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram58_right.bind (run row17156Orientation.signs 3 0x634143213210))).map Grid.toRows)
private def box17156_12_gram62_run0 : Option (Grid 12) := box17156_12_gram62_run0Rows.map Grid.ofRows
private theorem box17156_12_gram62_run0_eq : (box17156_12_gram58_right.bind (run row17156Orientation.signs 3 0x634143213210)) = box17156_12_gram62_run0 := by decide +kernel

private theorem box17156_12_gram62_run : box17156_12_gram58_right.bind (run row17156Orientation.signs 3 0x634143213210) = box17156_12_gram62_run0 :=
  box17156_12_gram62_run0_eq

private def box17156_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram62_run0 0 0 1 6 (-97379342164345) false).map Grid.toRows)
private def box17156_12_gram62_left : Option (Grid 12) := box17156_12_gram62_leftRows.map Grid.ofRows
private theorem box17156_12_gram62_left_eq : splitChild? row17156Orientation.signs box17156_12_gram62_run0 0 0 1 6 (-97379342164345) false = box17156_12_gram62_left := by decide +kernel

private def box17156_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram62_run0 0 0 1 6 (-97379342164345) true).map Grid.toRows)
private def box17156_12_gram62_right : Option (Grid 12) := box17156_12_gram62_rightRows.map Grid.ofRows
private theorem box17156_12_gram62_right_eq : splitChild? row17156Orientation.signs box17156_12_gram62_run0 0 0 1 6 (-97379342164345) true = box17156_12_gram62_right := by decide +kernel

private theorem box17156_12_gram63_run : box17156_12_gram62_left.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram62_left :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram62_left

private def box17156_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram62_left 0 0 1 2 (67944181657892) false).map Grid.toRows)
private def box17156_12_gram63_left : Option (Grid 12) := box17156_12_gram63_leftRows.map Grid.ofRows
private theorem box17156_12_gram63_left_eq : splitChild? row17156Orientation.signs box17156_12_gram62_left 0 0 1 2 (67944181657892) false = box17156_12_gram63_left := by decide +kernel

private def box17156_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram62_left 0 0 1 2 (67944181657892) true).map Grid.toRows)
private def box17156_12_gram63_right : Option (Grid 12) := box17156_12_gram63_rightRows.map Grid.ofRows
private theorem box17156_12_gram63_right_eq : splitChild? row17156Orientation.signs box17156_12_gram62_left 0 0 1 2 (67944181657892) true = box17156_12_gram63_right := by decide +kernel

private def box17156_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram63_left.bind (run row17156Orientation.signs 6 0x316060316321634143213210))).map Grid.toRows)
private def box17156_12_gram64_run0 : Option (Grid 12) := box17156_12_gram64_run0Rows.map Grid.ofRows
private theorem box17156_12_gram64_run0_eq : (box17156_12_gram63_left.bind (run row17156Orientation.signs 6 0x316060316321634143213210)) = box17156_12_gram64_run0 := by decide +kernel

private theorem box17156_12_gram64_run : box17156_12_gram63_left.bind (run row17156Orientation.signs 6 0x316060316321634143213210) = box17156_12_gram64_run0 :=
  box17156_12_gram64_run0_eq

def box17156_12_gram64 : Tree 12 := .close 6 0x316060316321634143213210
private theorem box17156_12_gram64_checked : box17156_12_gram64.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram64_run (by decide +kernel)

private def box17156_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram63_right.bind (run row17156Orientation.signs 10 0x6031b24370525142513250326341432140213210))).map Grid.toRows)
private def box17156_12_gram65_run0 : Option (Grid 12) := box17156_12_gram65_run0Rows.map Grid.ofRows
private theorem box17156_12_gram65_run0_eq : (box17156_12_gram63_right.bind (run row17156Orientation.signs 10 0x6031b24370525142513250326341432140213210)) = box17156_12_gram65_run0 := by decide +kernel

private theorem box17156_12_gram65_run : box17156_12_gram63_right.bind (run row17156Orientation.signs 10 0x6031b24370525142513250326341432140213210) = box17156_12_gram65_run0 :=
  box17156_12_gram65_run0_eq

private def box17156_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram65_run0 0 0 1 6 (-108500462940775) false).map Grid.toRows)
private def box17156_12_gram65_left : Option (Grid 12) := box17156_12_gram65_leftRows.map Grid.ofRows
private theorem box17156_12_gram65_left_eq : splitChild? row17156Orientation.signs box17156_12_gram65_run0 0 0 1 6 (-108500462940775) false = box17156_12_gram65_left := by decide +kernel

private def box17156_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram65_run0 0 0 1 6 (-108500462940775) true).map Grid.toRows)
private def box17156_12_gram65_right : Option (Grid 12) := box17156_12_gram65_rightRows.map Grid.ofRows
private theorem box17156_12_gram65_right_eq : splitChild? row17156Orientation.signs box17156_12_gram65_run0 0 0 1 6 (-108500462940775) true = box17156_12_gram65_right := by decide +kernel

private def box17156_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram65_left.bind (run row17156Orientation.signs 32 0x51a7518771a5a1b4ba84b15484a251a2843254328132513282a1a2718721a521a5b85187716453a2a38287a1a271a52185217421a321a5b882b5a1b4b2a4a164a672b132813282a1a2718521b1a682b5b2a4a1647164a67282a18571a271ba6174217164827387a1742174207120a164a6727032a27173627120a27673647164706474327362a6416310))).map Grid.toRows)
private def box17156_12_gram66_run0 : Option (Grid 12) := box17156_12_gram66_run0Rows.map Grid.ofRows
private theorem box17156_12_gram66_run0_eq : (box17156_12_gram65_left.bind (run row17156Orientation.signs 32 0x51a7518771a5a1b4ba84b15484a251a2843254328132513282a1a2718721a521a5b85187716453a2a38287a1a271a52185217421a321a5b882b5a1b4b2a4a164a672b132813282a1a2718521b1a682b5b2a4a1647164a67282a18571a271ba6174217164827387a1742174207120a164a6727032a27173627120a27673647164706474327362a6416310)) = box17156_12_gram66_run0 := by decide +kernel

private def box17156_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram66_run0.bind (run row17156Orientation.signs 32 0x51a7518771a5a1b4ba84b15484a251a2843254328132513282a1a2718721a521a5b85187716453a2a38287a1a271a52185217421a321a5b882b5a1b4b2a4a164a672b132813282a1a271))).map Grid.toRows)
private def box17156_12_gram66_run32 : Option (Grid 12) := box17156_12_gram66_run32Rows.map Grid.ofRows
private theorem box17156_12_gram66_run32_eq : (box17156_12_gram66_run0.bind (run row17156Orientation.signs 32 0x51a7518771a5a1b4ba84b15484a251a2843254328132513282a1a2718721a521a5b85187716453a2a38287a1a271a52185217421a321a5b882b5a1b4b2a4a164a672b132813282a1a271)) = box17156_12_gram66_run32 := by decide +kernel

private def box17156_12_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram66_run32.bind (run row17156Orientation.signs 5 0x51a7518771a5a1b4ba84))).map Grid.toRows)
private def box17156_12_gram66_run64 : Option (Grid 12) := box17156_12_gram66_run64Rows.map Grid.ofRows
private theorem box17156_12_gram66_run64_eq : (box17156_12_gram66_run32.bind (run row17156Orientation.signs 5 0x51a7518771a5a1b4ba84)) = box17156_12_gram66_run64 := by decide +kernel

private theorem box17156_12_gram66_run : box17156_12_gram65_left.bind (run row17156Orientation.signs 69 0x51a7518771a5a1b4ba84b15484a251a2843254328132513282a1a2718721a521a5b85187716453a2a38287a1a271a52185217421a321a5b882b5a1b4b2a4a164a672b132813282a1a2718521b1a682b5b2a4a1647164a67282a18571a271ba6174217164827387a1742174207120a164a6727032a27173627120a27673647164706474327362a6416310) = box17156_12_gram66_run64 :=
  run_from_eq row17156Orientation.signs 32 37 0x51a7518771a5a1b4ba84b15484a251a2843254328132513282a1a2718721a521a5b85187716453a2a38287a1a271a52185217421a321a5b882b5a1b4b2a4a164a672b132813282a1a2718521b1a682b5b2a4a1647164a67282a18571a271ba6174217164827387a1742174207120a164a6727032a27173627120a27673647164706474327362a6416310 box17156_12_gram66_run0_eq (run_from_eq row17156Orientation.signs 32 5 0x51a7518771a5a1b4ba84b15484a251a2843254328132513282a1a2718721a521a5b85187716453a2a38287a1a271a52185217421a321a5b882b5a1b4b2a4a164a672b132813282a1a271 box17156_12_gram66_run32_eq (box17156_12_gram66_run64_eq))

def box17156_12_gram66 : Tree 12 := .close 69 0x51a7518771a5a1b4ba84b15484a251a2843254328132513282a1a2718721a521a5b85187716453a2a38287a1a271a52185217421a321a5b882b5a1b4b2a4a164a672b132813282a1a2718521b1a682b5b2a4a1647164a67282a18571a271ba6174217164827387a1742174207120a164a6727032a27173627120a27673647164706474327362a6416310
private theorem box17156_12_gram66_checked : box17156_12_gram66.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram66_run (by decide +kernel)

private def box17156_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram65_right.bind (run row17156Orientation.signs 3 0x643163216310))).map Grid.toRows)
private def box17156_12_gram67_run0 : Option (Grid 12) := box17156_12_gram67_run0Rows.map Grid.ofRows
private theorem box17156_12_gram67_run0_eq : (box17156_12_gram65_right.bind (run row17156Orientation.signs 3 0x643163216310)) = box17156_12_gram67_run0 := by decide +kernel

private theorem box17156_12_gram67_run : box17156_12_gram65_right.bind (run row17156Orientation.signs 3 0x643163216310) = box17156_12_gram67_run0 :=
  box17156_12_gram67_run0_eq

def box17156_12_gram67 : Tree 12 := .close 3 0x643163216310
private theorem box17156_12_gram67_checked : box17156_12_gram67.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram67_run (by decide +kernel)

def box17156_12_gram65 : Tree 12 := .split 10 0x6031b24370525142513250326341432140213210 1 6 (-108500462940775) box17156_12_gram66 box17156_12_gram67
private theorem box17156_12_gram65_checked : box17156_12_gram65.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram65_run box17156_12_gram65_left_eq box17156_12_gram65_right_eq box17156_12_gram66_checked box17156_12_gram67_checked

def box17156_12_gram63 : Tree 12 := .split 0 0x0 1 2 (67944181657892) box17156_12_gram64 box17156_12_gram65
private theorem box17156_12_gram63_checked : box17156_12_gram63.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram63_run box17156_12_gram63_left_eq box17156_12_gram63_right_eq box17156_12_gram64_checked box17156_12_gram65_checked

private def box17156_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram62_right.bind (run row17156Orientation.signs 6 0x603232616341603163216310))).map Grid.toRows)
private def box17156_12_gram68_run0 : Option (Grid 12) := box17156_12_gram68_run0Rows.map Grid.ofRows
private theorem box17156_12_gram68_run0_eq : (box17156_12_gram62_right.bind (run row17156Orientation.signs 6 0x603232616341603163216310)) = box17156_12_gram68_run0 := by decide +kernel

private theorem box17156_12_gram68_run : box17156_12_gram62_right.bind (run row17156Orientation.signs 6 0x603232616341603163216310) = box17156_12_gram68_run0 :=
  box17156_12_gram68_run0_eq

def box17156_12_gram68 : Tree 12 := .close 6 0x603232616341603163216310
private theorem box17156_12_gram68_checked : box17156_12_gram68.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram68_run (by decide +kernel)

def box17156_12_gram62 : Tree 12 := .split 3 0x634143213210 1 6 (-97379342164345) box17156_12_gram63 box17156_12_gram68
private theorem box17156_12_gram62_checked : box17156_12_gram62.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram62_run box17156_12_gram62_left_eq box17156_12_gram62_right_eq box17156_12_gram63_checked box17156_12_gram68_checked

def box17156_12_gram58 : Tree 12 := .split 0 0x0 1 2 (54158841600081) box17156_12_gram59 box17156_12_gram62
private theorem box17156_12_gram58_checked : box17156_12_gram58.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram58_run box17156_12_gram58_left_eq box17156_12_gram58_right_eq box17156_12_gram59_checked box17156_12_gram62_checked

private def box17156_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram57_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_12_gram69_run0 : Option (Grid 12) := box17156_12_gram69_run0Rows.map Grid.ofRows
private theorem box17156_12_gram69_run0_eq : (box17156_12_gram57_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_12_gram69_run0 := by decide +kernel

private theorem box17156_12_gram69_run : box17156_12_gram57_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_12_gram69_run0 :=
  box17156_12_gram69_run0_eq

def box17156_12_gram69 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_12_gram69_checked : box17156_12_gram69.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram69_run (by decide +kernel)

def box17156_12_gram57 : Tree 12 := .split 2 0x43104021 1 6 (-75137100611486) box17156_12_gram58 box17156_12_gram69
private theorem box17156_12_gram57_checked : box17156_12_gram57.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram57_run box17156_12_gram57_left_eq box17156_12_gram57_right_eq box17156_12_gram58_checked box17156_12_gram69_checked

private def box17156_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram56_right.bind (run row17156Orientation.signs 10 0x4321705250322130321021303210514221303210))).map Grid.toRows)
private def box17156_12_gram70_run0 : Option (Grid 12) := box17156_12_gram70_run0Rows.map Grid.ofRows
private theorem box17156_12_gram70_run0_eq : (box17156_12_gram56_right.bind (run row17156Orientation.signs 10 0x4321705250322130321021303210514221303210)) = box17156_12_gram70_run0 := by decide +kernel

private theorem box17156_12_gram70_run : box17156_12_gram56_right.bind (run row17156Orientation.signs 10 0x4321705250322130321021303210514221303210) = box17156_12_gram70_run0 :=
  box17156_12_gram70_run0_eq

private def box17156_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram70_run0 0 0 1 6 (-75137100611486) false).map Grid.toRows)
private def box17156_12_gram70_left : Option (Grid 12) := box17156_12_gram70_leftRows.map Grid.ofRows
private theorem box17156_12_gram70_left_eq : splitChild? row17156Orientation.signs box17156_12_gram70_run0 0 0 1 6 (-75137100611486) false = box17156_12_gram70_left := by decide +kernel

private def box17156_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram70_run0 0 0 1 6 (-75137100611486) true).map Grid.toRows)
private def box17156_12_gram70_right : Option (Grid 12) := box17156_12_gram70_rightRows.map Grid.ofRows
private theorem box17156_12_gram70_right_eq : splitChild? row17156Orientation.signs box17156_12_gram70_run0 0 0 1 6 (-75137100611486) true = box17156_12_gram70_right := by decide +kernel

private theorem box17156_12_gram71_run : box17156_12_gram70_left.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram70_left :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram70_left

private def box17156_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram70_left 0 0 1 6 (-97379342164345) false).map Grid.toRows)
private def box17156_12_gram71_left : Option (Grid 12) := box17156_12_gram71_leftRows.map Grid.ofRows
private theorem box17156_12_gram71_left_eq : splitChild? row17156Orientation.signs box17156_12_gram70_left 0 0 1 6 (-97379342164345) false = box17156_12_gram71_left := by decide +kernel

private def box17156_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram70_left 0 0 1 6 (-97379342164345) true).map Grid.toRows)
private def box17156_12_gram71_right : Option (Grid 12) := box17156_12_gram71_rightRows.map Grid.ofRows
private theorem box17156_12_gram71_right_eq : splitChild? row17156Orientation.signs box17156_12_gram70_left 0 0 1 6 (-97379342164345) true = box17156_12_gram71_right := by decide +kernel

private def box17156_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram71_left.bind (run row17156Orientation.signs 1 0xa641))).map Grid.toRows)
private def box17156_12_gram72_run0 : Option (Grid 12) := box17156_12_gram72_run0Rows.map Grid.ofRows
private theorem box17156_12_gram72_run0_eq : (box17156_12_gram71_left.bind (run row17156Orientation.signs 1 0xa641)) = box17156_12_gram72_run0 := by decide +kernel

private theorem box17156_12_gram72_run : box17156_12_gram71_left.bind (run row17156Orientation.signs 1 0xa641) = box17156_12_gram72_run0 :=
  box17156_12_gram72_run0_eq

private def box17156_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram72_run0 0 0 1 2 (94462476935729) false).map Grid.toRows)
private def box17156_12_gram72_left : Option (Grid 12) := box17156_12_gram72_leftRows.map Grid.ofRows
private theorem box17156_12_gram72_left_eq : splitChild? row17156Orientation.signs box17156_12_gram72_run0 0 0 1 2 (94462476935729) false = box17156_12_gram72_left := by decide +kernel

private def box17156_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram72_run0 0 0 1 2 (94462476935729) true).map Grid.toRows)
private def box17156_12_gram72_right : Option (Grid 12) := box17156_12_gram72_rightRows.map Grid.ofRows
private theorem box17156_12_gram72_right_eq : splitChild? row17156Orientation.signs box17156_12_gram72_run0 0 0 1 2 (94462476935729) true = box17156_12_gram72_right := by decide +kernel

private def box17156_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram72_left.bind (run row17156Orientation.signs 32 0x82b5813282a18132852182b5852182b5b2a482a1a271ba61a16471647432a6717321712070328571732187a173a1a321a16471647432a671a271a521732171207064a672a5727432a27173217120a27671647064b2437432513282314321402173203210))).map Grid.toRows)
private def box17156_12_gram73_run0 : Option (Grid 12) := box17156_12_gram73_run0Rows.map Grid.ofRows
private theorem box17156_12_gram73_run0_eq : (box17156_12_gram72_left.bind (run row17156Orientation.signs 32 0x82b5813282a18132852182b5852182b5b2a482a1a271ba61a16471647432a6717321712070328571732187a173a1a321a16471647432a671a271a521732171207064a672a5727432a27173217120a27671647064b2437432513282314321402173203210)) = box17156_12_gram73_run0 := by decide +kernel

private def box17156_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram73_run0.bind (run row17156Orientation.signs 18 0x82b5813282a18132852182b5852182b5b2a482a1a271ba61a16471647432a67173217120))).map Grid.toRows)
private def box17156_12_gram73_run32 : Option (Grid 12) := box17156_12_gram73_run32Rows.map Grid.ofRows
private theorem box17156_12_gram73_run32_eq : (box17156_12_gram73_run0.bind (run row17156Orientation.signs 18 0x82b5813282a18132852182b5852182b5b2a482a1a271ba61a16471647432a67173217120)) = box17156_12_gram73_run32 := by decide +kernel

private theorem box17156_12_gram73_run : box17156_12_gram72_left.bind (run row17156Orientation.signs 50 0x82b5813282a18132852182b5852182b5b2a482a1a271ba61a16471647432a6717321712070328571732187a173a1a321a16471647432a671a271a521732171207064a672a5727432a27173217120a27671647064b2437432513282314321402173203210) = box17156_12_gram73_run32 :=
  run_from_eq row17156Orientation.signs 32 18 0x82b5813282a18132852182b5852182b5b2a482a1a271ba61a16471647432a6717321712070328571732187a173a1a321a16471647432a671a271a521732171207064a672a5727432a27173217120a27671647064b2437432513282314321402173203210 box17156_12_gram73_run0_eq (box17156_12_gram73_run32_eq)

private def box17156_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram73_run32 0 0 1 6 (-108500462940775) false).map Grid.toRows)
private def box17156_12_gram73_left : Option (Grid 12) := box17156_12_gram73_leftRows.map Grid.ofRows
private theorem box17156_12_gram73_left_eq : splitChild? row17156Orientation.signs box17156_12_gram73_run32 0 0 1 6 (-108500462940775) false = box17156_12_gram73_left := by decide +kernel

private def box17156_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram73_run32 0 0 1 6 (-108500462940775) true).map Grid.toRows)
private def box17156_12_gram73_right : Option (Grid 12) := box17156_12_gram73_rightRows.map Grid.ofRows
private theorem box17156_12_gram73_right_eq : splitChild? row17156Orientation.signs box17156_12_gram73_run32 0 0 1 6 (-108500462940775) true = box17156_12_gram73_right := by decide +kernel

private def box17156_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram73_left.bind (run row17156Orientation.signs 32 0x51a7518771a5a1b4b15451a25432513287a1a5b853a2a382a5218521a321a5b8b1a682b58132513282a1a2718521a16453a2a382813282a1a671a571a271a5b882b5716474618521))).map Grid.toRows)
private def box17156_12_gram74_run0 : Option (Grid 12) := box17156_12_gram74_run0Rows.map Grid.ofRows
private theorem box17156_12_gram74_run0_eq : (box17156_12_gram73_left.bind (run row17156Orientation.signs 32 0x51a7518771a5a1b4b15451a25432513287a1a5b853a2a382a5218521a321a5b8b1a682b58132513282a1a2718521a16453a2a382813282a1a671a571a271a5b882b5716474618521)) = box17156_12_gram74_run0 := by decide +kernel

private def box17156_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram74_run0.bind (run row17156Orientation.signs 4 0x51a7518771a5a1b4))).map Grid.toRows)
private def box17156_12_gram74_run32 : Option (Grid 12) := box17156_12_gram74_run32Rows.map Grid.ofRows
private theorem box17156_12_gram74_run32_eq : (box17156_12_gram74_run0.bind (run row17156Orientation.signs 4 0x51a7518771a5a1b4)) = box17156_12_gram74_run32 := by decide +kernel

private theorem box17156_12_gram74_run : box17156_12_gram73_left.bind (run row17156Orientation.signs 36 0x51a7518771a5a1b4b15451a25432513287a1a5b853a2a382a5218521a321a5b8b1a682b58132513282a1a2718521a16453a2a382813282a1a671a571a271a5b882b5716474618521) = box17156_12_gram74_run32 :=
  run_from_eq row17156Orientation.signs 32 4 0x51a7518771a5a1b4b15451a25432513287a1a5b853a2a382a5218521a321a5b8b1a682b58132513282a1a2718521a16453a2a382813282a1a671a571a271a5b882b5716474618521 box17156_12_gram74_run0_eq (box17156_12_gram74_run32_eq)

def box17156_12_gram74 : Tree 12 := .close 36 0x51a7518771a5a1b4b15451a25432513287a1a5b853a2a382a5218521a321a5b8b1a682b58132513282a1a2718521a16453a2a382813282a1a671a571a271a5b882b5716474618521
private theorem box17156_12_gram74_checked : box17156_12_gram74.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram73_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram74_run (by decide +kernel)

private def box17156_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram73_right.bind (run row17156Orientation.signs 32 0xa175a1b451b4b15451a2543251324361a5216310a5b8a276427651b4b1a4a16453a2a382a6717461a6416031a5218521a321a5b8b1a6a27682b5a1647164b2435432813282a1a671ba6174614361a641634185216310))).map Grid.toRows)
private def box17156_12_gram75_run0 : Option (Grid 12) := box17156_12_gram75_run0Rows.map Grid.ofRows
private theorem box17156_12_gram75_run0_eq : (box17156_12_gram73_right.bind (run row17156Orientation.signs 32 0xa175a1b451b4b15451a2543251324361a5216310a5b8a276427651b4b1a4a16453a2a382a6717461a6416031a5218521a321a5b8b1a6a27682b5a1647164b2435432813282a1a671ba6174614361a641634185216310)) = box17156_12_gram75_run0 := by decide +kernel

private def box17156_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram75_run0.bind (run row17156Orientation.signs 11 0xa175a1b451b4b15451a2543251324361a5216310a5b8))).map Grid.toRows)
private def box17156_12_gram75_run32 : Option (Grid 12) := box17156_12_gram75_run32Rows.map Grid.ofRows
private theorem box17156_12_gram75_run32_eq : (box17156_12_gram75_run0.bind (run row17156Orientation.signs 11 0xa175a1b451b4b15451a2543251324361a5216310a5b8)) = box17156_12_gram75_run32 := by decide +kernel

private theorem box17156_12_gram75_run : box17156_12_gram73_right.bind (run row17156Orientation.signs 43 0xa175a1b451b4b15451a2543251324361a5216310a5b8a276427651b4b1a4a16453a2a382a6717461a6416031a5218521a321a5b8b1a6a27682b5a1647164b2435432813282a1a671ba6174614361a641634185216310) = box17156_12_gram75_run32 :=
  run_from_eq row17156Orientation.signs 32 11 0xa175a1b451b4b15451a2543251324361a5216310a5b8a276427651b4b1a4a16453a2a382a6717461a6416031a5218521a321a5b8b1a6a27682b5a1647164b2435432813282a1a671ba6174614361a641634185216310 box17156_12_gram75_run0_eq (box17156_12_gram75_run32_eq)

def box17156_12_gram75 : Tree 12 := .close 43 0xa175a1b451b4b15451a2543251324361a5216310a5b8a276427651b4b1a4a16453a2a382a6717461a6416031a5218521a321a5b8b1a6a27682b5a1647164b2435432813282a1a671ba6174614361a641634185216310
private theorem box17156_12_gram75_checked : box17156_12_gram75.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram75_run (by decide +kernel)

def box17156_12_gram73 : Tree 12 := .split 50 0x82b5813282a18132852182b5852182b5b2a482a1a271ba61a16471647432a6717321712070328571732187a173a1a321a16471647432a671a271a521732171207064a672a5727432a27173217120a27671647064b2437432513282314321402173203210 1 6 (-108500462940775) box17156_12_gram74 box17156_12_gram75
private theorem box17156_12_gram73_checked : box17156_12_gram73.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram72_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram73_run box17156_12_gram73_left_eq box17156_12_gram73_right_eq box17156_12_gram74_checked box17156_12_gram75_checked

private def box17156_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram72_right.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432b1328132513287a182a1a271852173214321213071203210b1a682b5b2a4a164b243513282a1a6718571a271ba614321213071203210a16471647432513287a1a67173217021213071203210716470648632743282a1a27173216321432140212130732071203210a27671647064514274328231432140212130732042103210))).map Grid.toRows)
private def box17156_12_gram76_run0 : Option (Grid 12) := box17156_12_gram76_run0Rows.map Grid.ofRows
private theorem box17156_12_gram76_run0_eq : (box17156_12_gram72_right.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432b1328132513287a182a1a271852173214321213071203210b1a682b5b2a4a164b243513282a1a6718571a271ba614321213071203210a16471647432513287a1a67173217021213071203210716470648632743282a1a27173216321432140212130732071203210a27671647064514274328231432140212130732042103210)) = box17156_12_gram76_run0 := by decide +kernel

private def box17156_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram76_run0.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432b1328132513287a182a1a271852173214321213071203210b1a682b5b2a4a164b243513282a1a6718571a271ba614321213071203210a16471647432513287a1))).map Grid.toRows)
private def box17156_12_gram76_run32 : Option (Grid 12) := box17156_12_gram76_run32Rows.map Grid.ofRows
private theorem box17156_12_gram76_run32_eq : (box17156_12_gram76_run0.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432b1328132513287a182a1a271852173214321213071203210b1a682b5b2a4a164b243513282a1a6718571a271ba614321213071203210a16471647432513287a1)) = box17156_12_gram76_run32 := by decide +kernel

private def box17156_12_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram76_run32.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432))).map Grid.toRows)
private def box17156_12_gram76_run64 : Option (Grid 12) := box17156_12_gram76_run64Rows.map Grid.ofRows
private theorem box17156_12_gram76_run64_eq : (box17156_12_gram76_run32.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432)) = box17156_12_gram76_run64 := by decide +kernel

private def box17156_12_gram76_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram76_run64.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a164))).map Grid.toRows)
private def box17156_12_gram76_run96 : Option (Grid 12) := box17156_12_gram76_run96Rows.map Grid.ofRows
private theorem box17156_12_gram76_run96_eq : (box17156_12_gram76_run64.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a164)) = box17156_12_gram76_run96 := by decide +kernel

private def box17156_12_gram76_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram76_run96.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975))).map Grid.toRows)
private def box17156_12_gram76_run128 : Option (Grid 12) := box17156_12_gram76_run128Rows.map Grid.ofRows
private theorem box17156_12_gram76_run128_eq : (box17156_12_gram76_run96.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975)) = box17156_12_gram76_run128 := by decide +kernel

private def box17156_12_gram76_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram76_run128.bind (run row17156Orientation.signs 12 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a87186))).map Grid.toRows)
private def box17156_12_gram76_run160 : Option (Grid 12) := box17156_12_gram76_run160Rows.map Grid.ofRows
private theorem box17156_12_gram76_run160_eq : (box17156_12_gram76_run128.bind (run row17156Orientation.signs 12 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a87186)) = box17156_12_gram76_run160 := by decide +kernel

private theorem box17156_12_gram76_run : box17156_12_gram72_right.bind (run row17156Orientation.signs 172 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432b1328132513287a182a1a271852173214321213071203210b1a682b5b2a4a164b243513282a1a6718571a271ba614321213071203210a16471647432513287a1a67173217021213071203210716470648632743282a1a27173216321432140212130732071203210a27671647064514274328231432140212130732042103210) = box17156_12_gram76_run160 :=
  run_from_eq row17156Orientation.signs 32 140 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432b1328132513287a182a1a271852173214321213071203210b1a682b5b2a4a164b243513282a1a6718571a271ba614321213071203210a16471647432513287a1a67173217021213071203210716470648632743282a1a27173216321432140212130732071203210a27671647064514274328231432140212130732042103210 box17156_12_gram76_run0_eq (run_from_eq row17156Orientation.signs 32 108 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432b1328132513287a182a1a271852173214321213071203210b1a682b5b2a4a164b243513282a1a6718571a271ba614321213071203210a16471647432513287a1 box17156_12_gram76_run32_eq (run_from_eq row17156Orientation.signs 32 76 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432 box17156_12_gram76_run64_eq (run_from_eq row17156Orientation.signs 32 44 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a164 box17156_12_gram76_run96_eq (run_from_eq row17156Orientation.signs 32 12 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975 box17156_12_gram76_run128_eq (box17156_12_gram76_run160_eq)))))

def box17156_12_gram76 : Tree 12 := .close 172 0xa983a96363a2a382a672a372a27173b963b9b7a8b3a8718682b5a295b975a1b4b2a4ba84a164869392839863b26384a28732b132813287a1a9719871a6718671a571a27182718521a32173b963b9a5b8b7a8b3a882b5b975a1b4b2a4ba84a9839163b24384a263728762b132813287a182a18671a2718521a32173214321b96071203210b7a88762813287a182a182b5a1b4b7a4b2a4a1648693b132813282a19871a6718671a271852192302130712082b5a1b4b2a4a1649163b2436372b062b132813287a182a1a6718571a271321082b5a1b4b2a48432b1328132513287a182a1a271852173214321213071203210b1a682b5b2a4a164b243513282a1a6718571a271ba614321213071203210a16471647432513287a1a67173217021213071203210716470648632743282a1a27173216321432140212130732071203210a27671647064514274328231432140212130732042103210
private theorem box17156_12_gram76_checked : box17156_12_gram76.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram76_run (by decide +kernel)

def box17156_12_gram72 : Tree 12 := .split 1 0xa641 1 2 (94462476935729) box17156_12_gram73 box17156_12_gram76
private theorem box17156_12_gram72_checked : box17156_12_gram72.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram72_run box17156_12_gram72_left_eq box17156_12_gram72_right_eq box17156_12_gram73_checked box17156_12_gram76_checked

private def box17156_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram71_right.bind (run row17156Orientation.signs 23 0x10b8b1a4a164a671ba617120b1a671a6a1647064a6717420712071647064a67274324031a27673624361a6416310))).map Grid.toRows)
private def box17156_12_gram77_run0 : Option (Grid 12) := box17156_12_gram77_run0Rows.map Grid.ofRows
private theorem box17156_12_gram77_run0_eq : (box17156_12_gram71_right.bind (run row17156Orientation.signs 23 0x10b8b1a4a164a671ba617120b1a671a6a1647064a6717420712071647064a67274324031a27673624361a6416310)) = box17156_12_gram77_run0 := by decide +kernel

private theorem box17156_12_gram77_run : box17156_12_gram71_right.bind (run row17156Orientation.signs 23 0x10b8b1a4a164a671ba617120b1a671a6a1647064a6717420712071647064a67274324031a27673624361a6416310) = box17156_12_gram77_run0 :=
  box17156_12_gram77_run0_eq

def box17156_12_gram77 : Tree 12 := .close 23 0x10b8b1a4a164a671ba617120b1a671a6a1647064a6717420712071647064a67274324031a27673624361a6416310
private theorem box17156_12_gram77_checked : box17156_12_gram77.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram77_run (by decide +kernel)

def box17156_12_gram71 : Tree 12 := .split 0 0x0 1 6 (-97379342164345) box17156_12_gram72 box17156_12_gram77
private theorem box17156_12_gram71_checked : box17156_12_gram71.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram71_run box17156_12_gram71_left_eq box17156_12_gram71_right_eq box17156_12_gram72_checked box17156_12_gram77_checked

private def box17156_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram70_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_12_gram78_run0 : Option (Grid 12) := box17156_12_gram78_run0Rows.map Grid.ofRows
private theorem box17156_12_gram78_run0_eq : (box17156_12_gram70_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_12_gram78_run0 := by decide +kernel

private theorem box17156_12_gram78_run : box17156_12_gram70_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_12_gram78_run0 :=
  box17156_12_gram78_run0_eq

def box17156_12_gram78 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_12_gram78_checked : box17156_12_gram78.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram78_run (by decide +kernel)

def box17156_12_gram70 : Tree 12 := .split 10 0x4321705250322130321021303210514221303210 1 6 (-75137100611486) box17156_12_gram71 box17156_12_gram78
private theorem box17156_12_gram70_checked : box17156_12_gram70.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram70_run box17156_12_gram70_left_eq box17156_12_gram70_right_eq box17156_12_gram71_checked box17156_12_gram78_checked

def box17156_12_gram56 : Tree 12 := .split 0 0x0 1 2 (81729521715704) box17156_12_gram57 box17156_12_gram70
theorem box17156_12_gram56_checked : box17156_12_gram56.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram56_run box17156_12_gram56_left_eq box17156_12_gram56_right_eq box17156_12_gram57_checked box17156_12_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
