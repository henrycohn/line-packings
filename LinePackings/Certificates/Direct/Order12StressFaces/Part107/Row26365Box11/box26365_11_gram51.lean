module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

/-! # Gram checks for row 26365 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram50_left.bind (run row26365Orientation.signs 1 0xa297))).map Grid.toRows)
private def box26365_11_gram51_run0 : Option (Grid 12) := box26365_11_gram51_run0Rows.map Grid.ofRows
private theorem box26365_11_gram51_run0_eq : (box26365_11_gram50_left.bind (run row26365Orientation.signs 1 0xa297)) = box26365_11_gram51_run0 := by decide +kernel

private theorem box26365_11_gram51_run : box26365_11_gram50_left.bind (run row26365Orientation.signs 1 0xa297) = box26365_11_gram51_run0 :=
  box26365_11_gram51_run0_eq

private def box26365_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram51_run0 0 0 2 4 (-123896344051505) false).map Grid.toRows)
private def box26365_11_gram51_left : Option (Grid 12) := box26365_11_gram51_leftRows.map Grid.ofRows
private theorem box26365_11_gram51_left_eq : splitChild? row26365Orientation.signs box26365_11_gram51_run0 0 0 2 4 (-123896344051505) false = box26365_11_gram51_left := by decide +kernel

private def box26365_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram51_run0 0 0 2 4 (-123896344051505) true).map Grid.toRows)
private def box26365_11_gram51_right : Option (Grid 12) := box26365_11_gram51_rightRows.map Grid.ofRows
private theorem box26365_11_gram51_right_eq : splitChild? row26365Orientation.signs box26365_11_gram51_run0 0 0 2 4 (-123896344051505) true = box26365_11_gram51_right := by decide +kernel

private def box26365_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram51_left.bind (run row26365Orientation.signs 20 0x5321a1865293a8215321a297a1655293704265a1a951a2515321a186529374929132a82132402140))).map Grid.toRows)
private def box26365_11_gram52_run0 : Option (Grid 12) := box26365_11_gram52_run0Rows.map Grid.ofRows
private theorem box26365_11_gram52_run0_eq : (box26365_11_gram51_left.bind (run row26365Orientation.signs 20 0x5321a1865293a8215321a297a1655293704265a1a951a2515321a186529374929132a82132402140)) = box26365_11_gram52_run0 := by decide +kernel

private theorem box26365_11_gram52_run : box26365_11_gram51_left.bind (run row26365Orientation.signs 20 0x5321a1865293a8215321a297a1655293704265a1a951a2515321a186529374929132a82132402140) = box26365_11_gram52_run0 :=
  box26365_11_gram52_run0_eq

private def box26365_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram52_run0 0 0 2 9 (-151119506641517) false).map Grid.toRows)
private def box26365_11_gram52_left : Option (Grid 12) := box26365_11_gram52_leftRows.map Grid.ofRows
private theorem box26365_11_gram52_left_eq : splitChild? row26365Orientation.signs box26365_11_gram52_run0 0 0 2 9 (-151119506641517) false = box26365_11_gram52_left := by decide +kernel

private def box26365_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram52_run0 0 0 2 9 (-151119506641517) true).map Grid.toRows)
private def box26365_11_gram52_right : Option (Grid 12) := box26365_11_gram52_rightRows.map Grid.ofRows
private theorem box26365_11_gram52_right_eq : splitChild? row26365Orientation.signs box26365_11_gram52_run0 0 0 2 9 (-151119506641517) true = box26365_11_gram52_right := by decide +kernel

private def box26365_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram52_left.bind (run row26365Orientation.signs 5 0x52935321914052939072))).map Grid.toRows)
private def box26365_11_gram53_run0 : Option (Grid 12) := box26365_11_gram53_run0Rows.map Grid.ofRows
private theorem box26365_11_gram53_run0_eq : (box26365_11_gram52_left.bind (run row26365Orientation.signs 5 0x52935321914052939072)) = box26365_11_gram53_run0 := by decide +kernel

private theorem box26365_11_gram53_run : box26365_11_gram52_left.bind (run row26365Orientation.signs 5 0x52935321914052939072) = box26365_11_gram53_run0 :=
  box26365_11_gram53_run0_eq

private def box26365_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram53_run0 0 0 2 4 (-131941142088590) false).map Grid.toRows)
private def box26365_11_gram53_left : Option (Grid 12) := box26365_11_gram53_leftRows.map Grid.ofRows
private theorem box26365_11_gram53_left_eq : splitChild? row26365Orientation.signs box26365_11_gram53_run0 0 0 2 4 (-131941142088590) false = box26365_11_gram53_left := by decide +kernel

private def box26365_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram53_run0 0 0 2 4 (-131941142088590) true).map Grid.toRows)
private def box26365_11_gram53_right : Option (Grid 12) := box26365_11_gram53_rightRows.map Grid.ofRows
private theorem box26365_11_gram53_right_eq : splitChild? row26365Orientation.signs box26365_11_gram53_run0 0 0 2 4 (-131941142088590) true = box26365_11_gram53_right := by decide +kernel

private def box26365_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram53_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_11_gram54_run0 : Option (Grid 12) := box26365_11_gram54_run0Rows.map Grid.ofRows
private theorem box26365_11_gram54_run0_eq : (box26365_11_gram53_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_11_gram54_run0 := by decide +kernel

private theorem box26365_11_gram54_run : box26365_11_gram53_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_11_gram54_run0 :=
  box26365_11_gram54_run0_eq

def box26365_11_gram54 : Tree 12 := .close 1 0x4120
private theorem box26365_11_gram54_checked : box26365_11_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram54_run (by decide +kernel)

private def box26365_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram53_right.bind (run row26365Orientation.signs 14 0xa321a297b287a165a74265a18761a2517196a1867194619496427642))).map Grid.toRows)
private def box26365_11_gram55_run0 : Option (Grid 12) := box26365_11_gram55_run0Rows.map Grid.ofRows
private theorem box26365_11_gram55_run0_eq : (box26365_11_gram53_right.bind (run row26365Orientation.signs 14 0xa321a297b287a165a74265a18761a2517196a1867194619496427642)) = box26365_11_gram55_run0 := by decide +kernel

private theorem box26365_11_gram55_run : box26365_11_gram53_right.bind (run row26365Orientation.signs 14 0xa321a297b287a165a74265a18761a2517196a1867194619496427642) = box26365_11_gram55_run0 :=
  box26365_11_gram55_run0_eq

private def box26365_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram55_run0 0 0 2 9 (-156829667379536) false).map Grid.toRows)
private def box26365_11_gram55_left : Option (Grid 12) := box26365_11_gram55_leftRows.map Grid.ofRows
private theorem box26365_11_gram55_left_eq : splitChild? row26365Orientation.signs box26365_11_gram55_run0 0 0 2 9 (-156829667379536) false = box26365_11_gram55_left := by decide +kernel

private def box26365_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram55_run0 0 0 2 9 (-156829667379536) true).map Grid.toRows)
private def box26365_11_gram55_right : Option (Grid 12) := box26365_11_gram55_rightRows.map Grid.ofRows
private theorem box26365_11_gram55_right_eq : splitChild? row26365Orientation.signs box26365_11_gram55_run0 0 0 2 9 (-156829667379536) true = box26365_11_gram55_right := by decide +kernel

private def box26365_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram55_left.bind (run row26365Orientation.signs 32 0x82b7b2818761714082b7b1a67196a186b1a591a5a19561947092a962b5328761a2519041a297b2877196a18691a571946194529387b2a962a7428761a25153219140a297b287a18671946194529387b2769274929072a96296429042))).map Grid.toRows)
private def box26365_11_gram56_run0 : Option (Grid 12) := box26365_11_gram56_run0Rows.map Grid.ofRows
private theorem box26365_11_gram56_run0_eq : (box26365_11_gram55_left.bind (run row26365Orientation.signs 32 0x82b7b2818761714082b7b1a67196a186b1a591a5a19561947092a962b5328761a2519041a297b2877196a18691a571946194529387b2a962a7428761a25153219140a297b287a18671946194529387b2769274929072a96296429042)) = box26365_11_gram56_run0 := by decide +kernel

private def box26365_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram56_run0.bind (run row26365Orientation.signs 14 0x82b7b2818761714082b7b1a67196a186b1a591a5a19561947092a962))).map Grid.toRows)
private def box26365_11_gram56_run32 : Option (Grid 12) := box26365_11_gram56_run32Rows.map Grid.ofRows
private theorem box26365_11_gram56_run32_eq : (box26365_11_gram56_run0.bind (run row26365Orientation.signs 14 0x82b7b2818761714082b7b1a67196a186b1a591a5a19561947092a962)) = box26365_11_gram56_run32 := by decide +kernel

private theorem box26365_11_gram56_run : box26365_11_gram55_left.bind (run row26365Orientation.signs 46 0x82b7b2818761714082b7b1a67196a186b1a591a5a19561947092a962b5328761a2519041a297b2877196a18691a571946194529387b2a962a7428761a25153219140a297b287a18671946194529387b2769274929072a96296429042) = box26365_11_gram56_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x82b7b2818761714082b7b1a67196a186b1a591a5a19561947092a962b5328761a2519041a297b2877196a18691a571946194529387b2a962a7428761a25153219140a297b287a18671946194529387b2769274929072a96296429042 box26365_11_gram56_run0_eq (box26365_11_gram56_run32_eq)

def box26365_11_gram56 : Tree 12 := .close 46 0x82b7b2818761714082b7b1a67196a186b1a591a5a19561947092a962b5328761a2519041a297b2877196a18691a571946194529387b2a962a7428761a25153219140a297b287a18671946194529387b2769274929072a96296429042
private theorem box26365_11_gram56_checked : box26365_11_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram56_run (by decide +kernel)

private def box26365_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram55_right.bind (run row26365Orientation.signs 22 0x91a6a18691a5a1956194a953a962a25153219140a297a386a18691a5a39563946194529363929072a9629642))).map Grid.toRows)
private def box26365_11_gram57_run0 : Option (Grid 12) := box26365_11_gram57_run0Rows.map Grid.ofRows
private theorem box26365_11_gram57_run0_eq : (box26365_11_gram55_right.bind (run row26365Orientation.signs 22 0x91a6a18691a5a1956194a953a962a25153219140a297a386a18691a5a39563946194529363929072a9629642)) = box26365_11_gram57_run0 := by decide +kernel

private theorem box26365_11_gram57_run : box26365_11_gram55_right.bind (run row26365Orientation.signs 22 0x91a6a18691a5a1956194a953a962a25153219140a297a386a18691a5a39563946194529363929072a9629642) = box26365_11_gram57_run0 :=
  box26365_11_gram57_run0_eq

def box26365_11_gram57 : Tree 12 := .close 22 0x91a6a18691a5a1956194a953a962a25153219140a297a386a18691a5a39563946194529363929072a9629642
private theorem box26365_11_gram57_checked : box26365_11_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram57_run (by decide +kernel)

def box26365_11_gram55 : Tree 12 := .split 14 0xa321a297b287a165a74265a18761a2517196a1867194619496427642 2 9 (-156829667379536) box26365_11_gram56 box26365_11_gram57
private theorem box26365_11_gram55_checked : box26365_11_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram55_run box26365_11_gram55_left_eq box26365_11_gram55_right_eq box26365_11_gram56_checked box26365_11_gram57_checked

def box26365_11_gram53 : Tree 12 := .split 5 0x52935321914052939072 2 4 (-131941142088590) box26365_11_gram54 box26365_11_gram55
private theorem box26365_11_gram53_checked : box26365_11_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram53_run box26365_11_gram53_left_eq box26365_11_gram53_right_eq box26365_11_gram54_checked box26365_11_gram55_checked

private def box26365_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram52_right.bind (run row26365Orientation.signs 30 0x91a5a9629041a29791a5a953a962a321a297a195a953a962a321a29791a5a195a953a962a321a297a953a251a3219140a38663945293639290729642))).map Grid.toRows)
private def box26365_11_gram58_run0 : Option (Grid 12) := box26365_11_gram58_run0Rows.map Grid.ofRows
private theorem box26365_11_gram58_run0_eq : (box26365_11_gram52_right.bind (run row26365Orientation.signs 30 0x91a5a9629041a29791a5a953a962a321a297a195a953a962a321a29791a5a195a953a962a321a297a953a251a3219140a38663945293639290729642)) = box26365_11_gram58_run0 := by decide +kernel

private theorem box26365_11_gram58_run : box26365_11_gram52_right.bind (run row26365Orientation.signs 30 0x91a5a9629041a29791a5a953a962a321a297a195a953a962a321a29791a5a195a953a962a321a297a953a251a3219140a38663945293639290729642) = box26365_11_gram58_run0 :=
  box26365_11_gram58_run0_eq

private def box26365_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram58_run0 0 0 2 4 (-131941142088590) false).map Grid.toRows)
private def box26365_11_gram58_left : Option (Grid 12) := box26365_11_gram58_leftRows.map Grid.ofRows
private theorem box26365_11_gram58_left_eq : splitChild? row26365Orientation.signs box26365_11_gram58_run0 0 0 2 4 (-131941142088590) false = box26365_11_gram58_left := by decide +kernel

private def box26365_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram58_run0 0 0 2 4 (-131941142088590) true).map Grid.toRows)
private def box26365_11_gram58_right : Option (Grid 12) := box26365_11_gram58_rightRows.map Grid.ofRows
private theorem box26365_11_gram58_right_eq : splitChild? row26365Orientation.signs box26365_11_gram58_run0 0 0 2 4 (-131941142088590) true = box26365_11_gram58_right := by decide +kernel

private def box26365_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram58_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_11_gram59_run0 : Option (Grid 12) := box26365_11_gram59_run0Rows.map Grid.ofRows
private theorem box26365_11_gram59_run0_eq : (box26365_11_gram58_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_11_gram59_run0 := by decide +kernel

private theorem box26365_11_gram59_run : box26365_11_gram58_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_11_gram59_run0 :=
  box26365_11_gram59_run0_eq

def box26365_11_gram59 : Tree 12 := .close 1 0x4120
private theorem box26365_11_gram59_checked : box26365_11_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram59_run (by decide +kernel)

private def box26365_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram58_right.bind (run row26365Orientation.signs 12 0xa195a962a261a251a18691a5a19561942194a96296429140))).map Grid.toRows)
private def box26365_11_gram60_run0 : Option (Grid 12) := box26365_11_gram60_run0Rows.map Grid.ofRows
private theorem box26365_11_gram60_run0_eq : (box26365_11_gram58_right.bind (run row26365Orientation.signs 12 0xa195a962a261a251a18691a5a19561942194a96296429140)) = box26365_11_gram60_run0 := by decide +kernel

private theorem box26365_11_gram60_run : box26365_11_gram58_right.bind (run row26365Orientation.signs 12 0xa195a962a261a251a18691a5a19561942194a96296429140) = box26365_11_gram60_run0 :=
  box26365_11_gram60_run0_eq

def box26365_11_gram60 : Tree 12 := .close 12 0xa195a962a261a251a18691a5a19561942194a96296429140
private theorem box26365_11_gram60_checked : box26365_11_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram60_run (by decide +kernel)

def box26365_11_gram58 : Tree 12 := .split 30 0x91a5a9629041a29791a5a953a962a321a297a195a953a962a321a29791a5a195a953a962a321a297a953a251a3219140a38663945293639290729642 2 4 (-131941142088590) box26365_11_gram59 box26365_11_gram60
private theorem box26365_11_gram58_checked : box26365_11_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram58_run box26365_11_gram58_left_eq box26365_11_gram58_right_eq box26365_11_gram59_checked box26365_11_gram60_checked

def box26365_11_gram52 : Tree 12 := .split 20 0x5321a1865293a8215321a297a1655293704265a1a951a2515321a186529374929132a82132402140 2 9 (-151119506641517) box26365_11_gram53 box26365_11_gram58
private theorem box26365_11_gram52_checked : box26365_11_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram52_run box26365_11_gram52_left_eq box26365_11_gram52_right_eq box26365_11_gram53_checked box26365_11_gram58_checked

private theorem box26365_11_gram61_run : box26365_11_gram51_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram51_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram51_right

private def box26365_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram51_right 0 0 2 9 (-151119506641517) false).map Grid.toRows)
private def box26365_11_gram61_left : Option (Grid 12) := box26365_11_gram61_leftRows.map Grid.ofRows
private theorem box26365_11_gram61_left_eq : splitChild? row26365Orientation.signs box26365_11_gram51_right 0 0 2 9 (-151119506641517) false = box26365_11_gram61_left := by decide +kernel

private def box26365_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram51_right 0 0 2 9 (-151119506641517) true).map Grid.toRows)
private def box26365_11_gram61_right : Option (Grid 12) := box26365_11_gram61_rightRows.map Grid.ofRows
private theorem box26365_11_gram61_right_eq : splitChild? row26365Orientation.signs box26365_11_gram51_right 0 0 2 9 (-151119506641517) true = box26365_11_gram61_right := by decide +kernel

private def box26365_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram61_left.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_11_gram62_run0 : Option (Grid 12) := box26365_11_gram62_run0Rows.map Grid.ofRows
private theorem box26365_11_gram62_run0_eq : (box26365_11_gram61_left.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_11_gram62_run0 := by decide +kernel

private theorem box26365_11_gram62_run : box26365_11_gram61_left.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_11_gram62_run0 :=
  box26365_11_gram62_run0_eq

private def box26365_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram62_run0 0 0 2 4 (-115851546014421) false).map Grid.toRows)
private def box26365_11_gram62_left : Option (Grid 12) := box26365_11_gram62_leftRows.map Grid.ofRows
private theorem box26365_11_gram62_left_eq : splitChild? row26365Orientation.signs box26365_11_gram62_run0 0 0 2 4 (-115851546014421) false = box26365_11_gram62_left := by decide +kernel

private def box26365_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram62_run0 0 0 2 4 (-115851546014421) true).map Grid.toRows)
private def box26365_11_gram62_right : Option (Grid 12) := box26365_11_gram62_rightRows.map Grid.ofRows
private theorem box26365_11_gram62_right_eq : splitChild? row26365Orientation.signs box26365_11_gram62_run0 0 0 2 4 (-115851546014421) true = box26365_11_gram62_right := by decide +kernel

private def box26365_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram62_left.bind (run row26365Orientation.signs 6 0xa26191309072704232402140))).map Grid.toRows)
private def box26365_11_gram63_run0 : Option (Grid 12) := box26365_11_gram63_run0Rows.map Grid.ofRows
private theorem box26365_11_gram63_run0_eq : (box26365_11_gram62_left.bind (run row26365Orientation.signs 6 0xa26191309072704232402140)) = box26365_11_gram63_run0 := by decide +kernel

private theorem box26365_11_gram63_run : box26365_11_gram62_left.bind (run row26365Orientation.signs 6 0xa26191309072704232402140) = box26365_11_gram63_run0 :=
  box26365_11_gram63_run0_eq

private def box26365_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram63_run0 0 0 2 9 (-156829667379536) false).map Grid.toRows)
private def box26365_11_gram63_left : Option (Grid 12) := box26365_11_gram63_leftRows.map Grid.ofRows
private theorem box26365_11_gram63_left_eq : splitChild? row26365Orientation.signs box26365_11_gram63_run0 0 0 2 9 (-156829667379536) false = box26365_11_gram63_left := by decide +kernel

private def box26365_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram63_run0 0 0 2 9 (-156829667379536) true).map Grid.toRows)
private def box26365_11_gram63_right : Option (Grid 12) := box26365_11_gram63_rightRows.map Grid.ofRows
private theorem box26365_11_gram63_right_eq : splitChild? row26365Orientation.signs box26365_11_gram63_run0 0 0 2 9 (-156829667379536) true = box26365_11_gram63_right := by decide +kernel

private def box26365_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram63_left.bind (run row26365Orientation.signs 17 0xb287a165529365a1a16565a18761a186719461949140a2977692749290729642a821))).map Grid.toRows)
private def box26365_11_gram64_run0 : Option (Grid 12) := box26365_11_gram64_run0Rows.map Grid.ofRows
private theorem box26365_11_gram64_run0_eq : (box26365_11_gram63_left.bind (run row26365Orientation.signs 17 0xb287a165529365a1a16565a18761a186719461949140a2977692749290729642a821)) = box26365_11_gram64_run0 := by decide +kernel

private theorem box26365_11_gram64_run : box26365_11_gram63_left.bind (run row26365Orientation.signs 17 0xb287a165529365a1a16565a18761a186719461949140a2977692749290729642a821) = box26365_11_gram64_run0 :=
  box26365_11_gram64_run0_eq

private def box26365_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram64_run0 0 0 2 4 (-119873945032963) false).map Grid.toRows)
private def box26365_11_gram64_left : Option (Grid 12) := box26365_11_gram64_leftRows.map Grid.ofRows
private theorem box26365_11_gram64_left_eq : splitChild? row26365Orientation.signs box26365_11_gram64_run0 0 0 2 4 (-119873945032963) false = box26365_11_gram64_left := by decide +kernel

private def box26365_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram64_run0 0 0 2 4 (-119873945032963) true).map Grid.toRows)
private def box26365_11_gram64_right : Option (Grid 12) := box26365_11_gram64_rightRows.map Grid.ofRows
private theorem box26365_11_gram64_right_eq : splitChild? row26365Orientation.signs box26365_11_gram64_run0 0 0 2 4 (-119873945032963) true = box26365_11_gram64_right := by decide +kernel

private def box26365_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram64_left.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a5a165b53265a187615321b287b1a6a1866174529387b2764271428761a82153217140b28771946194529387b276927492964271427042532132402140))).map Grid.toRows)
private def box26365_11_gram65_run0 : Option (Grid 12) := box26365_11_gram65_run0Rows.map Grid.ofRows
private theorem box26365_11_gram65_run0_eq : (box26365_11_gram64_left.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a5a165b53265a187615321b287b1a6a1866174529387b2764271428761a82153217140b28771946194529387b276927492964271427042532132402140)) = box26365_11_gram65_run0 := by decide +kernel

private def box26365_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram65_run0.bind (run row26365Orientation.signs 2 0x82b7b281))).map Grid.toRows)
private def box26365_11_gram65_run32 : Option (Grid 12) := box26365_11_gram65_run32Rows.map Grid.ofRows
private theorem box26365_11_gram65_run32_eq : (box26365_11_gram65_run0.bind (run row26365Orientation.signs 2 0x82b7b281)) = box26365_11_gram65_run32 := by decide +kernel

private theorem box26365_11_gram65_run : box26365_11_gram64_left.bind (run row26365Orientation.signs 34 0x82b7b28182b7b1a5a165b53265a187615321b287b1a6a1866174529387b2764271428761a82153217140b28771946194529387b276927492964271427042532132402140) = box26365_11_gram65_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0x82b7b28182b7b1a5a165b53265a187615321b287b1a6a1866174529387b2764271428761a82153217140b28771946194529387b276927492964271427042532132402140 box26365_11_gram65_run0_eq (box26365_11_gram65_run32_eq)

def box26365_11_gram65 : Tree 12 := .close 34 0x82b7b28182b7b1a5a165b53265a187615321b287b1a6a1866174529387b2764271428761a82153217140b28771946194529387b276927492964271427042532132402140
private theorem box26365_11_gram65_checked : box26365_11_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram65_run (by decide +kernel)

private def box26365_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram64_right.bind (run row26365Orientation.signs 19 0xa1656174659365a15321216093406340714061406310a186619460949642904270426042a821))).map Grid.toRows)
private def box26365_11_gram66_run0 : Option (Grid 12) := box26365_11_gram66_run0Rows.map Grid.ofRows
private theorem box26365_11_gram66_run0_eq : (box26365_11_gram64_right.bind (run row26365Orientation.signs 19 0xa1656174659365a15321216093406340714061406310a186619460949642904270426042a821)) = box26365_11_gram66_run0 := by decide +kernel

private theorem box26365_11_gram66_run : box26365_11_gram64_right.bind (run row26365Orientation.signs 19 0xa1656174659365a15321216093406340714061406310a186619460949642904270426042a821) = box26365_11_gram66_run0 :=
  box26365_11_gram66_run0_eq

def box26365_11_gram66 : Tree 12 := .close 19 0xa1656174659365a15321216093406340714061406310a186619460949642904270426042a821
private theorem box26365_11_gram66_checked : box26365_11_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram66_run (by decide +kernel)

def box26365_11_gram64 : Tree 12 := .split 17 0xb287a165529365a1a16565a18761a186719461949140a2977692749290729642a821 2 4 (-119873945032963) box26365_11_gram65 box26365_11_gram66
private theorem box26365_11_gram64_checked : box26365_11_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram64_run box26365_11_gram64_left_eq box26365_11_gram64_right_eq box26365_11_gram65_checked box26365_11_gram66_checked

private def box26365_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram63_right.bind (run row26365Orientation.signs 19 0xa297a18661945293a953a742a951a821a32153219140a297a386a1865293639290729642a821))).map Grid.toRows)
private def box26365_11_gram67_run0 : Option (Grid 12) := box26365_11_gram67_run0Rows.map Grid.ofRows
private theorem box26365_11_gram67_run0_eq : (box26365_11_gram63_right.bind (run row26365Orientation.signs 19 0xa297a18661945293a953a742a951a821a32153219140a297a386a1865293639290729642a821)) = box26365_11_gram67_run0 := by decide +kernel

private theorem box26365_11_gram67_run : box26365_11_gram63_right.bind (run row26365Orientation.signs 19 0xa297a18661945293a953a742a951a821a32153219140a297a386a1865293639290729642a821) = box26365_11_gram67_run0 :=
  box26365_11_gram67_run0_eq

private def box26365_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram67_run0 0 0 2 4 (-119873945032963) false).map Grid.toRows)
private def box26365_11_gram67_left : Option (Grid 12) := box26365_11_gram67_leftRows.map Grid.ofRows
private theorem box26365_11_gram67_left_eq : splitChild? row26365Orientation.signs box26365_11_gram67_run0 0 0 2 4 (-119873945032963) false = box26365_11_gram67_left := by decide +kernel

private def box26365_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram67_run0 0 0 2 4 (-119873945032963) true).map Grid.toRows)
private def box26365_11_gram67_right : Option (Grid 12) := box26365_11_gram67_rightRows.map Grid.ofRows
private theorem box26365_11_gram67_right_eq : splitChild? row26365Orientation.signs box26365_11_gram67_run0 0 0 2 4 (-119873945032963) true = box26365_11_gram67_right := by decide +kernel

private def box26365_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram67_left.bind (run row26365Orientation.signs 21 0x91a691a5a1956194a962a951a251a297a18691a5a19561945293a962a7429642a951a251532132402140))).map Grid.toRows)
private def box26365_11_gram68_run0 : Option (Grid 12) := box26365_11_gram68_run0Rows.map Grid.ofRows
private theorem box26365_11_gram68_run0_eq : (box26365_11_gram67_left.bind (run row26365Orientation.signs 21 0x91a691a5a1956194a962a951a251a297a18691a5a19561945293a962a7429642a951a251532132402140)) = box26365_11_gram68_run0 := by decide +kernel

private theorem box26365_11_gram68_run : box26365_11_gram67_left.bind (run row26365Orientation.signs 21 0x91a691a5a1956194a962a951a251a297a18691a5a19561945293a962a7429642a951a251532132402140) = box26365_11_gram68_run0 :=
  box26365_11_gram68_run0_eq

def box26365_11_gram68 : Tree 12 := .close 21 0x91a691a5a1956194a962a951a251a297a18691a5a19561945293a962a7429642a951a251532132402140
private theorem box26365_11_gram68_checked : box26365_11_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram68_run (by decide +kernel)

private def box26365_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram67_right.bind (run row26365Orientation.signs 15 0xa165659365a153212160934063406140a186a165619460949642904265a1))).map Grid.toRows)
private def box26365_11_gram69_run0 : Option (Grid 12) := box26365_11_gram69_run0Rows.map Grid.ofRows
private theorem box26365_11_gram69_run0_eq : (box26365_11_gram67_right.bind (run row26365Orientation.signs 15 0xa165659365a153212160934063406140a186a165619460949642904265a1)) = box26365_11_gram69_run0 := by decide +kernel

private theorem box26365_11_gram69_run : box26365_11_gram67_right.bind (run row26365Orientation.signs 15 0xa165659365a153212160934063406140a186a165619460949642904265a1) = box26365_11_gram69_run0 :=
  box26365_11_gram69_run0_eq

def box26365_11_gram69 : Tree 12 := .close 15 0xa165659365a153212160934063406140a186a165619460949642904265a1
private theorem box26365_11_gram69_checked : box26365_11_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram69_run (by decide +kernel)

def box26365_11_gram67 : Tree 12 := .split 19 0xa297a18661945293a953a742a951a821a32153219140a297a386a1865293639290729642a821 2 4 (-119873945032963) box26365_11_gram68 box26365_11_gram69
private theorem box26365_11_gram67_checked : box26365_11_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram67_run box26365_11_gram67_left_eq box26365_11_gram67_right_eq box26365_11_gram68_checked box26365_11_gram69_checked

def box26365_11_gram63 : Tree 12 := .split 6 0xa26191309072704232402140 2 9 (-156829667379536) box26365_11_gram64 box26365_11_gram67
private theorem box26365_11_gram63_checked : box26365_11_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram63_run box26365_11_gram63_left_eq box26365_11_gram63_right_eq box26365_11_gram64_checked box26365_11_gram67_checked

private def box26365_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram62_right.bind (run row26365Orientation.signs 25 0xa162a152614252a1a261a2512140a186a1656194219465935293a821329021909340634091409130a2976394609496429042))).map Grid.toRows)
private def box26365_11_gram70_run0 : Option (Grid 12) := box26365_11_gram70_run0Rows.map Grid.ofRows
private theorem box26365_11_gram70_run0_eq : (box26365_11_gram62_right.bind (run row26365Orientation.signs 25 0xa162a152614252a1a261a2512140a186a1656194219465935293a821329021909340634091409130a2976394609496429042)) = box26365_11_gram70_run0 := by decide +kernel

private theorem box26365_11_gram70_run : box26365_11_gram62_right.bind (run row26365Orientation.signs 25 0xa162a152614252a1a261a2512140a186a1656194219465935293a821329021909340634091409130a2976394609496429042) = box26365_11_gram70_run0 :=
  box26365_11_gram70_run0_eq

def box26365_11_gram70 : Tree 12 := .close 25 0xa162a152614252a1a261a2512140a186a1656194219465935293a821329021909340634091409130a2976394609496429042
private theorem box26365_11_gram70_checked : box26365_11_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram70_run (by decide +kernel)

def box26365_11_gram62 : Tree 12 := .split 3 0x907270427492 2 4 (-115851546014421) box26365_11_gram63 box26365_11_gram70
private theorem box26365_11_gram62_checked : box26365_11_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram62_run box26365_11_gram62_left_eq box26365_11_gram62_right_eq box26365_11_gram63_checked box26365_11_gram70_checked

private def box26365_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram61_right.bind (run row26365Orientation.signs 12 0xa297a165a96265a1a261a186a821a2977492a9629642a261))).map Grid.toRows)
private def box26365_11_gram71_run0 : Option (Grid 12) := box26365_11_gram71_run0Rows.map Grid.ofRows
private theorem box26365_11_gram71_run0_eq : (box26365_11_gram61_right.bind (run row26365Orientation.signs 12 0xa297a165a96265a1a261a186a821a2977492a9629642a261)) = box26365_11_gram71_run0 := by decide +kernel

private theorem box26365_11_gram71_run : box26365_11_gram61_right.bind (run row26365Orientation.signs 12 0xa297a165a96265a1a261a186a821a2977492a9629642a261) = box26365_11_gram71_run0 :=
  box26365_11_gram71_run0_eq

private def box26365_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram71_run0 0 0 2 4 (-115851546014421) false).map Grid.toRows)
private def box26365_11_gram71_left : Option (Grid 12) := box26365_11_gram71_leftRows.map Grid.ofRows
private theorem box26365_11_gram71_left_eq : splitChild? row26365Orientation.signs box26365_11_gram71_run0 0 0 2 4 (-115851546014421) false = box26365_11_gram71_left := by decide +kernel

private def box26365_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram71_run0 0 0 2 4 (-115851546014421) true).map Grid.toRows)
private def box26365_11_gram71_right : Option (Grid 12) := box26365_11_gram71_rightRows.map Grid.ofRows
private theorem box26365_11_gram71_right_eq : splitChild? row26365Orientation.signs box26365_11_gram71_run0 0 0 2 4 (-115851546014421) true = box26365_11_gram71_right := by decide +kernel

private def box26365_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram71_left.bind (run row26365Orientation.signs 32 0xa251a8215293a9515321a297a165529365a1a951a186a165619465a1a82153219140a297a186a16561945293a95365a1a951a2519041a821a32153219140a297a386a186a165639498646593529363929072a9629642704284329132a82132402140))).map Grid.toRows)
private def box26365_11_gram72_run0 : Option (Grid 12) := box26365_11_gram72_run0Rows.map Grid.ofRows
private theorem box26365_11_gram72_run0_eq : (box26365_11_gram71_left.bind (run row26365Orientation.signs 32 0xa251a8215293a9515321a297a165529365a1a951a186a165619465a1a82153219140a297a186a16561945293a95365a1a951a2519041a821a32153219140a297a386a186a165639498646593529363929072a9629642704284329132a82132402140)) = box26365_11_gram72_run0 := by decide +kernel

private def box26365_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram72_run0.bind (run row26365Orientation.signs 17 0xa251a8215293a9515321a297a165529365a1a951a186a165619465a1a82153219140))).map Grid.toRows)
private def box26365_11_gram72_run32 : Option (Grid 12) := box26365_11_gram72_run32Rows.map Grid.ofRows
private theorem box26365_11_gram72_run32_eq : (box26365_11_gram72_run0.bind (run row26365Orientation.signs 17 0xa251a8215293a9515321a297a165529365a1a951a186a165619465a1a82153219140)) = box26365_11_gram72_run32 := by decide +kernel

private theorem box26365_11_gram72_run : box26365_11_gram71_left.bind (run row26365Orientation.signs 49 0xa251a8215293a9515321a297a165529365a1a951a186a165619465a1a82153219140a297a186a16561945293a95365a1a951a2519041a821a32153219140a297a386a186a165639498646593529363929072a9629642704284329132a82132402140) = box26365_11_gram72_run32 :=
  run_from_eq row26365Orientation.signs 32 17 0xa251a8215293a9515321a297a165529365a1a951a186a165619465a1a82153219140a297a186a16561945293a95365a1a951a2519041a821a32153219140a297a386a186a165639498646593529363929072a9629642704284329132a82132402140 box26365_11_gram72_run0_eq (box26365_11_gram72_run32_eq)

private def box26365_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram72_run32 0 0 2 9 (-145409345903498) false).map Grid.toRows)
private def box26365_11_gram72_left : Option (Grid 12) := box26365_11_gram72_leftRows.map Grid.ofRows
private theorem box26365_11_gram72_left_eq : splitChild? row26365Orientation.signs box26365_11_gram72_run32 0 0 2 9 (-145409345903498) false = box26365_11_gram72_left := by decide +kernel

private def box26365_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram72_run32 0 0 2 9 (-145409345903498) true).map Grid.toRows)
private def box26365_11_gram72_right : Option (Grid 12) := box26365_11_gram72_rightRows.map Grid.ofRows
private theorem box26365_11_gram72_right_eq : splitChild? row26365Orientation.signs box26365_11_gram72_run32 0 0 2 9 (-145409345903498) true = box26365_11_gram72_right := by decide +kernel

private def box26365_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram72_left.bind (run row26365Orientation.signs 18 0xa195a962a2519140a18661942194904191a5a962a2519140a297a1866194529390729642))).map Grid.toRows)
private def box26365_11_gram73_run0 : Option (Grid 12) := box26365_11_gram73_run0Rows.map Grid.ofRows
private theorem box26365_11_gram73_run0_eq : (box26365_11_gram72_left.bind (run row26365Orientation.signs 18 0xa195a962a2519140a18661942194904191a5a962a2519140a297a1866194529390729642)) = box26365_11_gram73_run0 := by decide +kernel

private theorem box26365_11_gram73_run : box26365_11_gram72_left.bind (run row26365Orientation.signs 18 0xa195a962a2519140a18661942194904191a5a962a2519140a297a1866194529390729642) = box26365_11_gram73_run0 :=
  box26365_11_gram73_run0_eq

def box26365_11_gram73 : Tree 12 := .close 18 0xa195a962a2519140a18661942194904191a5a962a2519140a297a1866194529390729642
private theorem box26365_11_gram73_checked : box26365_11_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram73_run (by decide +kernel)

private def box26365_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram72_right.bind (run row26365Orientation.signs 26 0x806484938043849260929042986193419041843181a691a5a1956194a962a2519140a297a18691a56194219452939072a9629642))).map Grid.toRows)
private def box26365_11_gram74_run0 : Option (Grid 12) := box26365_11_gram74_run0Rows.map Grid.ofRows
private theorem box26365_11_gram74_run0_eq : (box26365_11_gram72_right.bind (run row26365Orientation.signs 26 0x806484938043849260929042986193419041843181a691a5a1956194a962a2519140a297a18691a56194219452939072a9629642)) = box26365_11_gram74_run0 := by decide +kernel

private theorem box26365_11_gram74_run : box26365_11_gram72_right.bind (run row26365Orientation.signs 26 0x806484938043849260929042986193419041843181a691a5a1956194a962a2519140a297a18691a56194219452939072a9629642) = box26365_11_gram74_run0 :=
  box26365_11_gram74_run0_eq

def box26365_11_gram74 : Tree 12 := .close 26 0x806484938043849260929042986193419041843181a691a5a1956194a962a2519140a297a18691a56194219452939072a9629642
private theorem box26365_11_gram74_checked : box26365_11_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram74_run (by decide +kernel)

def box26365_11_gram72 : Tree 12 := .split 49 0xa251a8215293a9515321a297a165529365a1a951a186a165619465a1a82153219140a297a186a16561945293a95365a1a951a2519041a821a32153219140a297a386a186a165639498646593529363929072a9629642704284329132a82132402140 2 9 (-145409345903498) box26365_11_gram73 box26365_11_gram74
private theorem box26365_11_gram72_checked : box26365_11_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram72_run box26365_11_gram72_left_eq box26365_11_gram72_right_eq box26365_11_gram73_checked box26365_11_gram74_checked

private def box26365_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram71_right.bind (run row26365Orientation.signs 11 0x94209072704274207092704290419130749290727042))).map Grid.toRows)
private def box26365_11_gram75_run0 : Option (Grid 12) := box26365_11_gram75_run0Rows.map Grid.ofRows
private theorem box26365_11_gram75_run0_eq : (box26365_11_gram71_right.bind (run row26365Orientation.signs 11 0x94209072704274207092704290419130749290727042)) = box26365_11_gram75_run0 := by decide +kernel

private theorem box26365_11_gram75_run : box26365_11_gram71_right.bind (run row26365Orientation.signs 11 0x94209072704274207092704290419130749290727042) = box26365_11_gram75_run0 :=
  box26365_11_gram75_run0_eq

def box26365_11_gram75 : Tree 12 := .close 11 0x94209072704274207092704290419130749290727042
private theorem box26365_11_gram75_checked : box26365_11_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram75_run (by decide +kernel)

def box26365_11_gram71 : Tree 12 := .split 12 0xa297a165a96265a1a261a186a821a2977492a9629642a261 2 4 (-115851546014421) box26365_11_gram72 box26365_11_gram75
private theorem box26365_11_gram71_checked : box26365_11_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram71_run box26365_11_gram71_left_eq box26365_11_gram71_right_eq box26365_11_gram72_checked box26365_11_gram75_checked

def box26365_11_gram61 : Tree 12 := .split 0 0x0 2 9 (-151119506641517) box26365_11_gram62 box26365_11_gram71
private theorem box26365_11_gram61_checked : box26365_11_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram61_run box26365_11_gram61_left_eq box26365_11_gram61_right_eq box26365_11_gram62_checked box26365_11_gram71_checked

def box26365_11_gram51 : Tree 12 := .split 1 0xa297 2 4 (-123896344051505) box26365_11_gram52 box26365_11_gram61
theorem box26365_11_gram51_checked : box26365_11_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram51_run box26365_11_gram51_left_eq box26365_11_gram51_right_eq box26365_11_gram52_checked box26365_11_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
