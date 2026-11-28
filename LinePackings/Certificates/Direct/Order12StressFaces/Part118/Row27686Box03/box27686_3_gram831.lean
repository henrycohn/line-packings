module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram763_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_3_gram831_run0 : Option (Grid 12) := box27686_3_gram831_run0Rows.map Grid.ofRows
private theorem box27686_3_gram831_run0_eq : (box27686_3_gram763_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_3_gram831_run0 := by decide +kernel

private theorem box27686_3_gram831_run : box27686_3_gram763_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_3_gram831_run0 :=
  box27686_3_gram831_run0_eq

private def box27686_3_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram831_run0 0 0 3 7 (83357684625590) false).map Grid.toRows)
private def box27686_3_gram831_left : Option (Grid 12) := box27686_3_gram831_leftRows.map Grid.ofRows
private theorem box27686_3_gram831_left_eq : splitChild? row27686Orientation.signs box27686_3_gram831_run0 0 0 3 7 (83357684625590) false = box27686_3_gram831_left := by decide +kernel

private def box27686_3_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram831_run0 0 0 3 7 (83357684625590) true).map Grid.toRows)
private def box27686_3_gram831_right : Option (Grid 12) := box27686_3_gram831_rightRows.map Grid.ofRows
private theorem box27686_3_gram831_right_eq : splitChild? row27686Orientation.signs box27686_3_gram831_run0 0 0 3 7 (83357684625590) true = box27686_3_gram831_right := by decide +kernel

private def box27686_3_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram831_left.bind (run row27686Orientation.signs 17 0x21a7a273213032102130321021a7a27332a02130a27332a0a273a0313270a0727031))).map Grid.toRows)
private def box27686_3_gram832_run0 : Option (Grid 12) := box27686_3_gram832_run0Rows.map Grid.ofRows
private theorem box27686_3_gram832_run0_eq : (box27686_3_gram831_left.bind (run row27686Orientation.signs 17 0x21a7a273213032102130321021a7a27332a02130a27332a0a273a0313270a0727031)) = box27686_3_gram832_run0 := by decide +kernel

private theorem box27686_3_gram832_run : box27686_3_gram831_left.bind (run row27686Orientation.signs 17 0x21a7a273213032102130321021a7a27332a02130a27332a0a273a0313270a0727031) = box27686_3_gram832_run0 :=
  box27686_3_gram832_run0_eq

private def box27686_3_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram832_run0 0 0 1 7 (-41610598189799) false).map Grid.toRows)
private def box27686_3_gram832_left : Option (Grid 12) := box27686_3_gram832_leftRows.map Grid.ofRows
private theorem box27686_3_gram832_left_eq : splitChild? row27686Orientation.signs box27686_3_gram832_run0 0 0 1 7 (-41610598189799) false = box27686_3_gram832_left := by decide +kernel

private def box27686_3_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram832_run0 0 0 1 7 (-41610598189799) true).map Grid.toRows)
private def box27686_3_gram832_right : Option (Grid 12) := box27686_3_gram832_rightRows.map Grid.ofRows
private theorem box27686_3_gram832_right_eq : splitChild? row27686Orientation.signs box27686_3_gram832_run0 0 0 1 7 (-41610598189799) true = box27686_3_gram832_right := by decide +kernel

private def box27686_3_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram832_left.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
private def box27686_3_gram833_run0 : Option (Grid 12) := box27686_3_gram833_run0Rows.map Grid.ofRows
private theorem box27686_3_gram833_run0_eq : (box27686_3_gram832_left.bind (run row27686Orientation.signs 1 0xa371)) = box27686_3_gram833_run0 := by decide +kernel

private theorem box27686_3_gram833_run : box27686_3_gram832_left.bind (run row27686Orientation.signs 1 0xa371) = box27686_3_gram833_run0 :=
  box27686_3_gram833_run0_eq

private def box27686_3_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram833_run0 0 0 1 10 (171725327188467) false).map Grid.toRows)
private def box27686_3_gram833_left : Option (Grid 12) := box27686_3_gram833_leftRows.map Grid.ofRows
private theorem box27686_3_gram833_left_eq : splitChild? row27686Orientation.signs box27686_3_gram833_run0 0 0 1 10 (171725327188467) false = box27686_3_gram833_left := by decide +kernel

private def box27686_3_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram833_run0 0 0 1 10 (171725327188467) true).map Grid.toRows)
private def box27686_3_gram833_right : Option (Grid 12) := box27686_3_gram833_rightRows.map Grid.ofRows
private theorem box27686_3_gram833_right_eq : splitChild? row27686Orientation.signs box27686_3_gram833_run0 0 0 1 10 (171725327188467) true = box27686_3_gram833_right := by decide +kernel

private def box27686_3_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram833_left.bind (run row27686Orientation.signs 20 0x2173321021a7a273321021a7a2732173a0515031321021a7a273507353717051321021a7a27375a1))).map Grid.toRows)
private def box27686_3_gram834_run0 : Option (Grid 12) := box27686_3_gram834_run0Rows.map Grid.ofRows
private theorem box27686_3_gram834_run0_eq : (box27686_3_gram833_left.bind (run row27686Orientation.signs 20 0x2173321021a7a273321021a7a2732173a0515031321021a7a273507353717051321021a7a27375a1)) = box27686_3_gram834_run0 := by decide +kernel

private theorem box27686_3_gram834_run : box27686_3_gram833_left.bind (run row27686Orientation.signs 20 0x2173321021a7a273321021a7a2732173a0515031321021a7a273507353717051321021a7a27375a1) = box27686_3_gram834_run0 :=
  box27686_3_gram834_run0_eq

private def box27686_3_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram834_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram834_left : Option (Grid 12) := box27686_3_gram834_leftRows.map Grid.ofRows
private theorem box27686_3_gram834_left_eq : splitChild? row27686Orientation.signs box27686_3_gram834_run0 0 0 3 7 (71240777592911) false = box27686_3_gram834_left := by decide +kernel

private def box27686_3_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram834_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram834_right : Option (Grid 12) := box27686_3_gram834_rightRows.map Grid.ofRows
private theorem box27686_3_gram834_right_eq : splitChild? row27686Orientation.signs box27686_3_gram834_run0 0 0 3 7 (71240777592911) true = box27686_3_gram834_right := by decide +kernel

private def box27686_3_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram834_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a32132a02130321032a721a7a273a072a37170313210))).map Grid.toRows)
private def box27686_3_gram835_run0 : Option (Grid 12) := box27686_3_gram835_run0Rows.map Grid.ofRows
private theorem box27686_3_gram835_run0_eq : (box27686_3_gram834_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a32132a02130321032a721a7a273a072a37170313210)) = box27686_3_gram835_run0 := by decide +kernel

private theorem box27686_3_gram835_run : box27686_3_gram834_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a32132a02130321032a721a7a273a072a37170313210) = box27686_3_gram835_run0 :=
  box27686_3_gram835_run0_eq

def box27686_3_gram835 : Tree 12 := .close 16 0x312032a721a7a273a372a32132a02130321032a721a7a273a072a37170313210
private theorem box27686_3_gram835_checked : box27686_3_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram834_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram835_run (by decide +kernel)

private def box27686_3_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram834_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210))).map Grid.toRows)
private def box27686_3_gram836_run0 : Option (Grid 12) := box27686_3_gram836_run0Rows.map Grid.ofRows
private theorem box27686_3_gram836_run0_eq : (box27686_3_gram834_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210)) = box27686_3_gram836_run0 := by decide +kernel

private theorem box27686_3_gram836_run : box27686_3_gram834_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210) = box27686_3_gram836_run0 :=
  box27686_3_gram836_run0_eq

def box27686_3_gram836 : Tree 12 := .close 7 0x312032a721a7a273a372a3713210
private theorem box27686_3_gram836_checked : box27686_3_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram834_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram836_run (by decide +kernel)

def box27686_3_gram834 : Tree 12 := .split 20 0x2173321021a7a273321021a7a2732173a0515031321021a7a273507353717051321021a7a27375a1 3 7 (71240777592911) box27686_3_gram835 box27686_3_gram836
private theorem box27686_3_gram834_checked : box27686_3_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram833_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram834_run box27686_3_gram834_left_eq box27686_3_gram834_right_eq box27686_3_gram835_checked box27686_3_gram836_checked

private def box27686_3_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram833_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_3_gram837_run0 : Option (Grid 12) := box27686_3_gram837_run0Rows.map Grid.ofRows
private theorem box27686_3_gram837_run0_eq : (box27686_3_gram833_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_3_gram837_run0 := by decide +kernel

private theorem box27686_3_gram837_run : box27686_3_gram833_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_3_gram837_run0 :=
  box27686_3_gram837_run0_eq

def box27686_3_gram837 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_3_gram837_checked : box27686_3_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram833_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram837_run (by decide +kernel)

def box27686_3_gram833 : Tree 12 := .split 1 0xa371 1 10 (171725327188467) box27686_3_gram834 box27686_3_gram837
private theorem box27686_3_gram833_checked : box27686_3_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram832_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram833_run box27686_3_gram833_left_eq box27686_3_gram833_right_eq box27686_3_gram834_checked box27686_3_gram837_checked

private def box27686_3_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram832_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210))).map Grid.toRows)
private def box27686_3_gram838_run0 : Option (Grid 12) := box27686_3_gram838_run0Rows.map Grid.ofRows
private theorem box27686_3_gram838_run0_eq : (box27686_3_gram832_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210)) = box27686_3_gram838_run0 := by decide +kernel

private theorem box27686_3_gram838_run : box27686_3_gram832_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210) = box27686_3_gram838_run0 :=
  box27686_3_gram838_run0_eq

def box27686_3_gram838 : Tree 12 := .close 6 0x312032a721a7a273a3713210
private theorem box27686_3_gram838_checked : box27686_3_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram832_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram838_run (by decide +kernel)

def box27686_3_gram832 : Tree 12 := .split 17 0x21a7a273213032102130321021a7a27332a02130a27332a0a273a0313270a0727031 1 7 (-41610598189799) box27686_3_gram833 box27686_3_gram838
private theorem box27686_3_gram832_checked : box27686_3_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram831_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram832_run box27686_3_gram832_left_eq box27686_3_gram832_right_eq box27686_3_gram833_checked box27686_3_gram838_checked

private def box27686_3_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram831_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372321021a7a273327121303210213032a7a273))).map Grid.toRows)
private def box27686_3_gram839_run0 : Option (Grid 12) := box27686_3_gram839_run0Rows.map Grid.ofRows
private theorem box27686_3_gram839_run0_eq : (box27686_3_gram831_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372321021a7a273327121303210213032a7a273)) = box27686_3_gram839_run0 := by decide +kernel

private theorem box27686_3_gram839_run : box27686_3_gram831_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372321021a7a273327121303210213032a7a273) = box27686_3_gram839_run0 :=
  box27686_3_gram839_run0_eq

def box27686_3_gram839 : Tree 12 := .close 13 0x312021a7a273a372321021a7a273327121303210213032a7a273
private theorem box27686_3_gram839_checked : box27686_3_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram831_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram839_run (by decide +kernel)

def box27686_3_gram831 : Tree 12 := .split 1 0xa351 3 7 (83357684625590) box27686_3_gram832 box27686_3_gram839
theorem box27686_3_gram831_checked : box27686_3_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram763_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram831_run box27686_3_gram831_left_eq box27686_3_gram831_right_eq box27686_3_gram832_checked box27686_3_gram839_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
