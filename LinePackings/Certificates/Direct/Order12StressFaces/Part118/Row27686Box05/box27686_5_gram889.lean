module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram815_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a471a351))).map Grid.toRows)
private def box27686_5_gram889_run0 : Option (Grid 12) := box27686_5_gram889_run0Rows.map Grid.ofRows
private theorem box27686_5_gram889_run0_eq : (box27686_5_gram815_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a471a351)) = box27686_5_gram889_run0 := by decide +kernel

private theorem box27686_5_gram889_run : box27686_5_gram815_right.bind (run row27686Orientation.signs 6 0x54a1a17575a375a1a471a351) = box27686_5_gram889_run0 :=
  box27686_5_gram889_run0_eq

private def box27686_5_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram889_run0 0 0 3 7 (83995899554822) false).map Grid.toRows)
private def box27686_5_gram889_left : Option (Grid 12) := box27686_5_gram889_leftRows.map Grid.ofRows
private theorem box27686_5_gram889_left_eq : splitChild? row27686Orientation.signs box27686_5_gram889_run0 0 0 3 7 (83995899554822) false = box27686_5_gram889_left := by decide +kernel

private def box27686_5_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram889_run0 0 0 3 7 (83995899554822) true).map Grid.toRows)
private def box27686_5_gram889_right : Option (Grid 12) := box27686_5_gram889_rightRows.map Grid.ofRows
private theorem box27686_5_gram889_right_eq : splitChild? row27686Orientation.signs box27686_5_gram889_run0 0 0 3 7 (83995899554822) true = box27686_5_gram889_right := by decide +kernel

private def box27686_5_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram889_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a273a072a0317031327071a57031))).map Grid.toRows)
private def box27686_5_gram890_run0 : Option (Grid 12) := box27686_5_gram890_run0Rows.map Grid.ofRows
private theorem box27686_5_gram890_run0_eq : (box27686_5_gram889_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a273a072a0317031327071a57031)) = box27686_5_gram890_run0 := by decide +kernel

private theorem box27686_5_gram890_run : box27686_5_gram889_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a273a072a0317031327071a57031) = box27686_5_gram890_run0 :=
  box27686_5_gram890_run0_eq

private def box27686_5_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram890_run0 0 0 1 7 (-42487329707794) false).map Grid.toRows)
private def box27686_5_gram890_left : Option (Grid 12) := box27686_5_gram890_leftRows.map Grid.ofRows
private theorem box27686_5_gram890_left_eq : splitChild? row27686Orientation.signs box27686_5_gram890_run0 0 0 1 7 (-42487329707794) false = box27686_5_gram890_left := by decide +kernel

private def box27686_5_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram890_run0 0 0 1 7 (-42487329707794) true).map Grid.toRows)
private def box27686_5_gram890_right : Option (Grid 12) := box27686_5_gram890_rightRows.map Grid.ofRows
private theorem box27686_5_gram890_right_eq : splitChild? row27686Orientation.signs box27686_5_gram890_run0 0 0 1 7 (-42487329707794) true = box27686_5_gram890_right := by decide +kernel

private def box27686_5_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram890_left.bind (run row27686Orientation.signs 4 0x21a72130a273a371))).map Grid.toRows)
private def box27686_5_gram891_run0 : Option (Grid 12) := box27686_5_gram891_run0Rows.map Grid.ofRows
private theorem box27686_5_gram891_run0_eq : (box27686_5_gram890_left.bind (run row27686Orientation.signs 4 0x21a72130a273a371)) = box27686_5_gram891_run0 := by decide +kernel

private theorem box27686_5_gram891_run : box27686_5_gram890_left.bind (run row27686Orientation.signs 4 0x21a72130a273a371) = box27686_5_gram891_run0 :=
  box27686_5_gram891_run0_eq

private def box27686_5_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram891_run0 0 0 1 10 (172290209709440) false).map Grid.toRows)
private def box27686_5_gram891_left : Option (Grid 12) := box27686_5_gram891_leftRows.map Grid.ofRows
private theorem box27686_5_gram891_left_eq : splitChild? row27686Orientation.signs box27686_5_gram891_run0 0 0 1 10 (172290209709440) false = box27686_5_gram891_left := by decide +kernel

private def box27686_5_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram891_run0 0 0 1 10 (172290209709440) true).map Grid.toRows)
private def box27686_5_gram891_right : Option (Grid 12) := box27686_5_gram891_rightRows.map Grid.ofRows
private theorem box27686_5_gram891_right_eq : splitChild? row27686Orientation.signs box27686_5_gram891_run0 0 0 1 10 (172290209709440) true = box27686_5_gram891_right := by decide +kernel

private def box27686_5_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram891_left.bind (run row27686Orientation.signs 32 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210))).map Grid.toRows)
private def box27686_5_gram892_run0 : Option (Grid 12) := box27686_5_gram892_run0Rows.map Grid.ofRows
private theorem box27686_5_gram892_run0_eq : (box27686_5_gram891_left.bind (run row27686Orientation.signs 32 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210)) = box27686_5_gram892_run0 := by decide +kernel

private def box27686_5_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram892_run0.bind (run row27686Orientation.signs 2 0x21a7a273))).map Grid.toRows)
private def box27686_5_gram892_run32 : Option (Grid 12) := box27686_5_gram892_run32Rows.map Grid.ofRows
private theorem box27686_5_gram892_run32_eq : (box27686_5_gram892_run0.bind (run row27686Orientation.signs 2 0x21a7a273)) = box27686_5_gram892_run32 := by decide +kernel

private theorem box27686_5_gram892_run : box27686_5_gram891_left.bind (run row27686Orientation.signs 34 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210) = box27686_5_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210 box27686_5_gram892_run0_eq (box27686_5_gram892_run32_eq)

private def box27686_5_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram892_run32 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram892_left : Option (Grid 12) := box27686_5_gram892_leftRows.map Grid.ofRows
private theorem box27686_5_gram892_left_eq : splitChild? row27686Orientation.signs box27686_5_gram892_run32 0 0 3 7 (71905870424373) false = box27686_5_gram892_left := by decide +kernel

private def box27686_5_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram892_run32 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram892_right : Option (Grid 12) := box27686_5_gram892_rightRows.map Grid.ofRows
private theorem box27686_5_gram892_right_eq : splitChild? row27686Orientation.signs box27686_5_gram892_run32 0 0 3 7 (71905870424373) true = box27686_5_gram892_right := by decide +kernel

private def box27686_5_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram892_left.bind (run row27686Orientation.signs 20 0xa372a3212130321032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210))).map Grid.toRows)
private def box27686_5_gram893_run0 : Option (Grid 12) := box27686_5_gram893_run0Rows.map Grid.ofRows
private theorem box27686_5_gram893_run0_eq : (box27686_5_gram892_left.bind (run row27686Orientation.signs 20 0xa372a3212130321032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210)) = box27686_5_gram893_run0 := by decide +kernel

private theorem box27686_5_gram893_run : box27686_5_gram892_left.bind (run row27686Orientation.signs 20 0xa372a3212130321032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210) = box27686_5_gram893_run0 :=
  box27686_5_gram893_run0_eq

def box27686_5_gram893 : Tree 12 := .close 20 0xa372a3212130321032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210
private theorem box27686_5_gram893_checked : box27686_5_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram892_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram893_run (by decide +kernel)

private def box27686_5_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram892_right.bind (run row27686Orientation.signs 14 0x21a7a273a3723271a3212130321032a721a7a2732173a372a3713210))).map Grid.toRows)
private def box27686_5_gram894_run0 : Option (Grid 12) := box27686_5_gram894_run0Rows.map Grid.ofRows
private theorem box27686_5_gram894_run0_eq : (box27686_5_gram892_right.bind (run row27686Orientation.signs 14 0x21a7a273a3723271a3212130321032a721a7a2732173a372a3713210)) = box27686_5_gram894_run0 := by decide +kernel

private theorem box27686_5_gram894_run : box27686_5_gram892_right.bind (run row27686Orientation.signs 14 0x21a7a273a3723271a3212130321032a721a7a2732173a372a3713210) = box27686_5_gram894_run0 :=
  box27686_5_gram894_run0_eq

def box27686_5_gram894 : Tree 12 := .close 14 0x21a7a273a3723271a3212130321032a721a7a2732173a372a3713210
private theorem box27686_5_gram894_checked : box27686_5_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram892_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram894_run (by decide +kernel)

def box27686_5_gram892 : Tree 12 := .split 34 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210 3 7 (71905870424373) box27686_5_gram893 box27686_5_gram894
private theorem box27686_5_gram892_checked : box27686_5_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram891_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram892_run box27686_5_gram892_left_eq box27686_5_gram892_right_eq box27686_5_gram893_checked box27686_5_gram894_checked

private def box27686_5_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram891_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210))).map Grid.toRows)
private def box27686_5_gram895_run0 : Option (Grid 12) := box27686_5_gram895_run0Rows.map Grid.ofRows
private theorem box27686_5_gram895_run0_eq : (box27686_5_gram891_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210)) = box27686_5_gram895_run0 := by decide +kernel

private theorem box27686_5_gram895_run : box27686_5_gram891_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210) = box27686_5_gram895_run0 :=
  box27686_5_gram895_run0_eq

def box27686_5_gram895 : Tree 12 := .close 6 0x312032a721a7a273a3713210
private theorem box27686_5_gram895_checked : box27686_5_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram891_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram895_run (by decide +kernel)

def box27686_5_gram891 : Tree 12 := .split 4 0x21a72130a273a371 1 10 (172290209709440) box27686_5_gram892 box27686_5_gram895
private theorem box27686_5_gram891_checked : box27686_5_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram890_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram891_run box27686_5_gram891_left_eq box27686_5_gram891_right_eq box27686_5_gram892_checked box27686_5_gram895_checked

private def box27686_5_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram890_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_5_gram896_run0 : Option (Grid 12) := box27686_5_gram896_run0Rows.map Grid.ofRows
private theorem box27686_5_gram896_run0_eq : (box27686_5_gram890_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_5_gram896_run0 := by decide +kernel

private theorem box27686_5_gram896_run : box27686_5_gram890_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_5_gram896_run0 :=
  box27686_5_gram896_run0_eq

def box27686_5_gram896 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_5_gram896_checked : box27686_5_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram890_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram896_run (by decide +kernel)

def box27686_5_gram890 : Tree 12 := .split 10 0x32a0a27332a0a273a072a0317031327071a57031 1 7 (-42487329707794) box27686_5_gram891 box27686_5_gram896
private theorem box27686_5_gram890_checked : box27686_5_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram889_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram890_run box27686_5_gram890_left_eq box27686_5_gram890_right_eq box27686_5_gram891_checked box27686_5_gram896_checked

private def box27686_5_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram889_right.bind (run row27686Orientation.signs 25 0xa372a3212130321021a7a273a3722130321032a721a7a2733271a35153412130321032a75471a3515341213043a732a7a273))).map Grid.toRows)
private def box27686_5_gram897_run0 : Option (Grid 12) := box27686_5_gram897_run0Rows.map Grid.ofRows
private theorem box27686_5_gram897_run0_eq : (box27686_5_gram889_right.bind (run row27686Orientation.signs 25 0xa372a3212130321021a7a273a3722130321032a721a7a2733271a35153412130321032a75471a3515341213043a732a7a273)) = box27686_5_gram897_run0 := by decide +kernel

private theorem box27686_5_gram897_run : box27686_5_gram889_right.bind (run row27686Orientation.signs 25 0xa372a3212130321021a7a273a3722130321032a721a7a2733271a35153412130321032a75471a3515341213043a732a7a273) = box27686_5_gram897_run0 :=
  box27686_5_gram897_run0_eq

def box27686_5_gram897 : Tree 12 := .close 25 0xa372a3212130321021a7a273a3722130321032a721a7a2733271a35153412130321032a75471a3515341213043a732a7a273
private theorem box27686_5_gram897_checked : box27686_5_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram889_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram897_run (by decide +kernel)

def box27686_5_gram889 : Tree 12 := .split 6 0x54a1a17575a375a1a471a351 3 7 (83995899554822) box27686_5_gram890 box27686_5_gram897
theorem box27686_5_gram889_checked : box27686_5_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram815_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram889_run box27686_5_gram889_left_eq box27686_5_gram889_right_eq box27686_5_gram890_checked box27686_5_gram897_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
