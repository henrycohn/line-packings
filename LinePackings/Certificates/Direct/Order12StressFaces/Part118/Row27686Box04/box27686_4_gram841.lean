module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram773_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_4_gram841_run0 : Option (Grid 12) := box27686_4_gram841_run0Rows.map Grid.ofRows
private theorem box27686_4_gram841_run0_eq : (box27686_4_gram773_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_4_gram841_run0 := by decide +kernel

private theorem box27686_4_gram841_run : box27686_4_gram773_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_4_gram841_run0 :=
  box27686_4_gram841_run0_eq

private def box27686_4_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram841_run0 0 0 3 7 (83676461988377) false).map Grid.toRows)
private def box27686_4_gram841_left : Option (Grid 12) := box27686_4_gram841_leftRows.map Grid.ofRows
private theorem box27686_4_gram841_left_eq : splitChild? row27686Orientation.signs box27686_4_gram841_run0 0 0 3 7 (83676461988377) false = box27686_4_gram841_left := by decide +kernel

private def box27686_4_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram841_run0 0 0 3 7 (83676461988377) true).map Grid.toRows)
private def box27686_4_gram841_right : Option (Grid 12) := box27686_4_gram841_rightRows.map Grid.ofRows
private theorem box27686_4_gram841_right_eq : splitChild? row27686Orientation.signs box27686_4_gram841_run0 0 0 3 7 (83676461988377) true = box27686_4_gram841_right := by decide +kernel

private def box27686_4_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram841_left.bind (run row27686Orientation.signs 10 0x32a0a273327070a2a03171a575a3a273a0727031))).map Grid.toRows)
private def box27686_4_gram842_run0 : Option (Grid 12) := box27686_4_gram842_run0Rows.map Grid.ofRows
private theorem box27686_4_gram842_run0_eq : (box27686_4_gram841_left.bind (run row27686Orientation.signs 10 0x32a0a273327070a2a03171a575a3a273a0727031)) = box27686_4_gram842_run0 := by decide +kernel

private theorem box27686_4_gram842_run : box27686_4_gram841_left.bind (run row27686Orientation.signs 10 0x32a0a273327070a2a03171a575a3a273a0727031) = box27686_4_gram842_run0 :=
  box27686_4_gram842_run0_eq

private def box27686_4_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram842_run0 0 0 1 7 (-42048572011528) false).map Grid.toRows)
private def box27686_4_gram842_left : Option (Grid 12) := box27686_4_gram842_leftRows.map Grid.ofRows
private theorem box27686_4_gram842_left_eq : splitChild? row27686Orientation.signs box27686_4_gram842_run0 0 0 1 7 (-42048572011528) false = box27686_4_gram842_left := by decide +kernel

private def box27686_4_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram842_run0 0 0 1 7 (-42048572011528) true).map Grid.toRows)
private def box27686_4_gram842_right : Option (Grid 12) := box27686_4_gram842_rightRows.map Grid.ofRows
private theorem box27686_4_gram842_right_eq : splitChild? row27686Orientation.signs box27686_4_gram842_run0 0 0 1 7 (-42048572011528) true = box27686_4_gram842_right := by decide +kernel

private def box27686_4_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram842_left.bind (run row27686Orientation.signs 4 0x21a72130a273a371))).map Grid.toRows)
private def box27686_4_gram843_run0 : Option (Grid 12) := box27686_4_gram843_run0Rows.map Grid.ofRows
private theorem box27686_4_gram843_run0_eq : (box27686_4_gram842_left.bind (run row27686Orientation.signs 4 0x21a72130a273a371)) = box27686_4_gram843_run0 := by decide +kernel

private theorem box27686_4_gram843_run : box27686_4_gram842_left.bind (run row27686Orientation.signs 4 0x21a72130a273a371) = box27686_4_gram843_run0 :=
  box27686_4_gram843_run0_eq

private def box27686_4_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram843_run0 0 0 1 10 (172007897668956) false).map Grid.toRows)
private def box27686_4_gram843_left : Option (Grid 12) := box27686_4_gram843_leftRows.map Grid.ofRows
private theorem box27686_4_gram843_left_eq : splitChild? row27686Orientation.signs box27686_4_gram843_run0 0 0 1 10 (172007897668956) false = box27686_4_gram843_left := by decide +kernel

private def box27686_4_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram843_run0 0 0 1 10 (172007897668956) true).map Grid.toRows)
private def box27686_4_gram843_right : Option (Grid 12) := box27686_4_gram843_rightRows.map Grid.ofRows
private theorem box27686_4_gram843_right_eq : splitChild? row27686Orientation.signs box27686_4_gram843_run0 0 0 1 10 (172007897668956) true = box27686_4_gram843_right := by decide +kernel

private def box27686_4_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram843_left.bind (run row27686Orientation.signs 31 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210))).map Grid.toRows)
private def box27686_4_gram844_run0 : Option (Grid 12) := box27686_4_gram844_run0Rows.map Grid.ofRows
private theorem box27686_4_gram844_run0_eq : (box27686_4_gram843_left.bind (run row27686Orientation.signs 31 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210)) = box27686_4_gram844_run0 := by decide +kernel

private theorem box27686_4_gram844_run : box27686_4_gram843_left.bind (run row27686Orientation.signs 31 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210) = box27686_4_gram844_run0 :=
  box27686_4_gram844_run0_eq

private def box27686_4_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram844_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram844_left : Option (Grid 12) := box27686_4_gram844_leftRows.map Grid.ofRows
private theorem box27686_4_gram844_left_eq : splitChild? row27686Orientation.signs box27686_4_gram844_run0 0 0 3 7 (71572960896630) false = box27686_4_gram844_left := by decide +kernel

private def box27686_4_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram844_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram844_right : Option (Grid 12) := box27686_4_gram844_rightRows.map Grid.ofRows
private theorem box27686_4_gram844_right_eq : splitChild? row27686Orientation.signs box27686_4_gram844_run0 0 0 3 7 (71572960896630) true = box27686_4_gram844_right := by decide +kernel

private def box27686_4_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram844_left.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210))).map Grid.toRows)
private def box27686_4_gram845_run0 : Option (Grid 12) := box27686_4_gram845_run0Rows.map Grid.ofRows
private theorem box27686_4_gram845_run0_eq : (box27686_4_gram844_left.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210)) = box27686_4_gram845_run0 := by decide +kernel

private theorem box27686_4_gram845_run : box27686_4_gram844_left.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210) = box27686_4_gram845_run0 :=
  box27686_4_gram845_run0_eq

def box27686_4_gram845 : Tree 12 := .close 17 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210
private theorem box27686_4_gram845_checked : box27686_4_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram844_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram845_run (by decide +kernel)

private def box27686_4_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram844_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210))).map Grid.toRows)
private def box27686_4_gram846_run0 : Option (Grid 12) := box27686_4_gram846_run0Rows.map Grid.ofRows
private theorem box27686_4_gram846_run0_eq : (box27686_4_gram844_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210)) = box27686_4_gram846_run0 := by decide +kernel

private theorem box27686_4_gram846_run : box27686_4_gram844_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210) = box27686_4_gram846_run0 :=
  box27686_4_gram846_run0_eq

def box27686_4_gram846 : Tree 12 := .close 7 0x312032a721a7a273a372a3713210
private theorem box27686_4_gram846_checked : box27686_4_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram844_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram846_run (by decide +kernel)

def box27686_4_gram844 : Tree 12 := .split 31 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210 3 7 (71572960896630) box27686_4_gram845 box27686_4_gram846
private theorem box27686_4_gram844_checked : box27686_4_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram843_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram844_run box27686_4_gram844_left_eq box27686_4_gram844_right_eq box27686_4_gram845_checked box27686_4_gram846_checked

private def box27686_4_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram843_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210))).map Grid.toRows)
private def box27686_4_gram847_run0 : Option (Grid 12) := box27686_4_gram847_run0Rows.map Grid.ofRows
private theorem box27686_4_gram847_run0_eq : (box27686_4_gram843_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210)) = box27686_4_gram847_run0 := by decide +kernel

private theorem box27686_4_gram847_run : box27686_4_gram843_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210) = box27686_4_gram847_run0 :=
  box27686_4_gram847_run0_eq

def box27686_4_gram847 : Tree 12 := .close 6 0x312032a721a7a273a3713210
private theorem box27686_4_gram847_checked : box27686_4_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram843_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram847_run (by decide +kernel)

def box27686_4_gram843 : Tree 12 := .split 4 0x21a72130a273a371 1 10 (172007897668956) box27686_4_gram844 box27686_4_gram847
private theorem box27686_4_gram843_checked : box27686_4_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram842_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram843_run box27686_4_gram843_left_eq box27686_4_gram843_right_eq box27686_4_gram844_checked box27686_4_gram847_checked

private def box27686_4_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram842_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_4_gram848_run0 : Option (Grid 12) := box27686_4_gram848_run0Rows.map Grid.ofRows
private theorem box27686_4_gram848_run0_eq : (box27686_4_gram842_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_4_gram848_run0 := by decide +kernel

private theorem box27686_4_gram848_run : box27686_4_gram842_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_4_gram848_run0 :=
  box27686_4_gram848_run0_eq

def box27686_4_gram848 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_4_gram848_checked : box27686_4_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram842_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram848_run (by decide +kernel)

def box27686_4_gram842 : Tree 12 := .split 10 0x32a0a273327070a2a03171a575a3a273a0727031 1 7 (-42048572011528) box27686_4_gram843 box27686_4_gram848
private theorem box27686_4_gram842_checked : box27686_4_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram841_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram842_run box27686_4_gram842_left_eq box27686_4_gram842_right_eq box27686_4_gram843_checked box27686_4_gram848_checked

private def box27686_4_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram841_right.bind (run row27686Orientation.signs 18 0x312032a721a7a273a372a3212130321021a7a17575a3a273327121303210213032a7a273))).map Grid.toRows)
private def box27686_4_gram849_run0 : Option (Grid 12) := box27686_4_gram849_run0Rows.map Grid.ofRows
private theorem box27686_4_gram849_run0_eq : (box27686_4_gram841_right.bind (run row27686Orientation.signs 18 0x312032a721a7a273a372a3212130321021a7a17575a3a273327121303210213032a7a273)) = box27686_4_gram849_run0 := by decide +kernel

private theorem box27686_4_gram849_run : box27686_4_gram841_right.bind (run row27686Orientation.signs 18 0x312032a721a7a273a372a3212130321021a7a17575a3a273327121303210213032a7a273) = box27686_4_gram849_run0 :=
  box27686_4_gram849_run0_eq

def box27686_4_gram849 : Tree 12 := .close 18 0x312032a721a7a273a372a3212130321021a7a17575a3a273327121303210213032a7a273
private theorem box27686_4_gram849_checked : box27686_4_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram841_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram849_run (by decide +kernel)

def box27686_4_gram841 : Tree 12 := .split 2 0x75a1a351 3 7 (83676461988377) box27686_4_gram842 box27686_4_gram849
theorem box27686_4_gram841_checked : box27686_4_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram773_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram841_run box27686_4_gram841_left_eq box27686_4_gram841_right_eq box27686_4_gram842_checked box27686_4_gram849_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
