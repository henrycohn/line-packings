module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds

/-! # Gram checks for row 11439 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram5_right.bind (run row11439Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11439_8_gram51_run0 : Option (Grid 12) := box11439_8_gram51_run0Rows.map Grid.ofRows
private theorem box11439_8_gram51_run0_eq : (box11439_8_gram5_right.bind (run row11439Orientation.signs 1 0x6052)) = box11439_8_gram51_run0 := by decide +kernel

private theorem box11439_8_gram51_run : box11439_8_gram5_right.bind (run row11439Orientation.signs 1 0x6052) = box11439_8_gram51_run0 :=
  box11439_8_gram51_run0_eq

private def box11439_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram51_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box11439_8_gram51_left : Option (Grid 12) := box11439_8_gram51_leftRows.map Grid.ofRows
private theorem box11439_8_gram51_left_eq : splitChild? row11439Orientation.signs box11439_8_gram51_run0 0 0 3 5 (-68451477373796) false = box11439_8_gram51_left := by decide +kernel

private def box11439_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram51_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box11439_8_gram51_right : Option (Grid 12) := box11439_8_gram51_rightRows.map Grid.ofRows
private theorem box11439_8_gram51_right_eq : splitChild? row11439Orientation.signs box11439_8_gram51_run0 0 0 3 5 (-68451477373796) true = box11439_8_gram51_right := by decide +kernel

private def box11439_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram51_left.bind (run row11439Orientation.signs 6 0x40534031431053a840538530))).map Grid.toRows)
private def box11439_8_gram52_run0 : Option (Grid 12) := box11439_8_gram52_run0Rows.map Grid.ofRows
private theorem box11439_8_gram52_run0_eq : (box11439_8_gram51_left.bind (run row11439Orientation.signs 6 0x40534031431053a840538530)) = box11439_8_gram52_run0 := by decide +kernel

private theorem box11439_8_gram52_run : box11439_8_gram51_left.bind (run row11439Orientation.signs 6 0x40534031431053a840538530) = box11439_8_gram52_run0 :=
  box11439_8_gram52_run0_eq

def box11439_8_gram52 : Tree 12 := .close 6 0x40534031431053a840538530
private theorem box11439_8_gram52_checked : box11439_8_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram52_run (by decide +kernel)

private theorem box11439_8_gram53_run : box11439_8_gram51_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram51_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram51_right

private def box11439_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram51_right 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box11439_8_gram53_left : Option (Grid 12) := box11439_8_gram53_leftRows.map Grid.ofRows
private theorem box11439_8_gram53_left_eq : splitChild? row11439Orientation.signs box11439_8_gram51_right 0 0 3 10 (-160892363325204) false = box11439_8_gram53_left := by decide +kernel

private def box11439_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram51_right 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box11439_8_gram53_right : Option (Grid 12) := box11439_8_gram53_rightRows.map Grid.ofRows
private theorem box11439_8_gram53_right_eq : splitChild? row11439Orientation.signs box11439_8_gram51_right 0 0 3 10 (-160892363325204) true = box11439_8_gram53_right := by decide +kernel

private def box11439_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram53_left.bind (run row11439Orientation.signs 4 0x8753708387a3a753))).map Grid.toRows)
private def box11439_8_gram54_run0 : Option (Grid 12) := box11439_8_gram54_run0Rows.map Grid.ofRows
private theorem box11439_8_gram54_run0_eq : (box11439_8_gram53_left.bind (run row11439Orientation.signs 4 0x8753708387a3a753)) = box11439_8_gram54_run0 := by decide +kernel

private theorem box11439_8_gram54_run : box11439_8_gram53_left.bind (run row11439Orientation.signs 4 0x8753708387a3a753) = box11439_8_gram54_run0 :=
  box11439_8_gram54_run0_eq

private def box11439_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram54_run0 0 0 0 5 (149101947555192) false).map Grid.toRows)
private def box11439_8_gram54_left : Option (Grid 12) := box11439_8_gram54_leftRows.map Grid.ofRows
private theorem box11439_8_gram54_left_eq : splitChild? row11439Orientation.signs box11439_8_gram54_run0 0 0 0 5 (149101947555192) false = box11439_8_gram54_left := by decide +kernel

private def box11439_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram54_run0 0 0 0 5 (149101947555192) true).map Grid.toRows)
private def box11439_8_gram54_right : Option (Grid 12) := box11439_8_gram54_rightRows.map Grid.ofRows
private theorem box11439_8_gram54_right_eq : splitChild? row11439Orientation.signs box11439_8_gram54_run0 0 0 0 5 (149101947555192) true = box11439_8_gram54_right := by decide +kernel

private theorem box11439_8_gram55_run : box11439_8_gram54_left.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram54_left :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram54_left

private def box11439_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram54_left 0 0 3 10 (-184002584813056) false).map Grid.toRows)
private def box11439_8_gram55_left : Option (Grid 12) := box11439_8_gram55_leftRows.map Grid.ofRows
private theorem box11439_8_gram55_left_eq : splitChild? row11439Orientation.signs box11439_8_gram54_left 0 0 3 10 (-184002584813056) false = box11439_8_gram55_left := by decide +kernel

private def box11439_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram54_left 0 0 3 10 (-184002584813056) true).map Grid.toRows)
private def box11439_8_gram55_right : Option (Grid 12) := box11439_8_gram55_rightRows.map Grid.ofRows
private theorem box11439_8_gram55_right_eq : splitChild? row11439Orientation.signs box11439_8_gram54_left 0 0 3 10 (-184002584813056) true = box11439_8_gram55_right := by decide +kernel

private def box11439_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram55_left.bind (run row11439Orientation.signs 9 0xa38585a3853053a885a353a885a787a3a753))).map Grid.toRows)
private def box11439_8_gram56_run0 : Option (Grid 12) := box11439_8_gram56_run0Rows.map Grid.ofRows
private theorem box11439_8_gram56_run0_eq : (box11439_8_gram55_left.bind (run row11439Orientation.signs 9 0xa38585a3853053a885a353a885a787a3a753)) = box11439_8_gram56_run0 := by decide +kernel

private theorem box11439_8_gram56_run : box11439_8_gram55_left.bind (run row11439Orientation.signs 9 0xa38585a3853053a885a353a885a787a3a753) = box11439_8_gram56_run0 :=
  box11439_8_gram56_run0_eq

def box11439_8_gram56 : Tree 12 := .close 9 0xa38585a3853053a885a353a885a787a3a753
private theorem box11439_8_gram56_checked : box11439_8_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram56_run (by decide +kernel)

private theorem box11439_8_gram57_run : box11439_8_gram55_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram55_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram55_right

private def box11439_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram55_right 0 0 3 5 (-46976766357063) false).map Grid.toRows)
private def box11439_8_gram57_left : Option (Grid 12) := box11439_8_gram57_leftRows.map Grid.ofRows
private theorem box11439_8_gram57_left_eq : splitChild? row11439Orientation.signs box11439_8_gram55_right 0 0 3 5 (-46976766357063) false = box11439_8_gram57_left := by decide +kernel

private def box11439_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram55_right 0 0 3 5 (-46976766357063) true).map Grid.toRows)
private def box11439_8_gram57_right : Option (Grid 12) := box11439_8_gram57_rightRows.map Grid.ofRows
private theorem box11439_8_gram57_right_eq : splitChild? row11439Orientation.signs box11439_8_gram55_right 0 0 3 5 (-46976766357063) true = box11439_8_gram57_right := by decide +kernel

private def box11439_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram57_left.bind (run row11439Orientation.signs 4 0x853053a885a38530))).map Grid.toRows)
private def box11439_8_gram58_run0 : Option (Grid 12) := box11439_8_gram58_run0Rows.map Grid.ofRows
private theorem box11439_8_gram58_run0_eq : (box11439_8_gram57_left.bind (run row11439Orientation.signs 4 0x853053a885a38530)) = box11439_8_gram58_run0 := by decide +kernel

private theorem box11439_8_gram58_run : box11439_8_gram57_left.bind (run row11439Orientation.signs 4 0x853053a885a38530) = box11439_8_gram58_run0 :=
  box11439_8_gram58_run0_eq

def box11439_8_gram58 : Tree 12 := .close 4 0x853053a885a38530
private theorem box11439_8_gram58_checked : box11439_8_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram58_run (by decide +kernel)

private def box11439_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram57_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_8_gram59_run0 : Option (Grid 12) := box11439_8_gram59_run0Rows.map Grid.ofRows
private theorem box11439_8_gram59_run0_eq : (box11439_8_gram57_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_8_gram59_run0 := by decide +kernel

private theorem box11439_8_gram59_run : box11439_8_gram57_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_8_gram59_run0 :=
  box11439_8_gram59_run0_eq

def box11439_8_gram59 : Tree 12 := .close 2 0xa076a753
private theorem box11439_8_gram59_checked : box11439_8_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram59_run (by decide +kernel)

def box11439_8_gram57 : Tree 12 := .split 0 0x0 3 5 (-46976766357063) box11439_8_gram58 box11439_8_gram59
private theorem box11439_8_gram57_checked : box11439_8_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram57_run box11439_8_gram57_left_eq box11439_8_gram57_right_eq box11439_8_gram58_checked box11439_8_gram59_checked

def box11439_8_gram55 : Tree 12 := .split 0 0x0 3 10 (-184002584813056) box11439_8_gram56 box11439_8_gram57
private theorem box11439_8_gram55_checked : box11439_8_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram55_run box11439_8_gram55_left_eq box11439_8_gram55_right_eq box11439_8_gram56_checked box11439_8_gram57_checked

private def box11439_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram54_right.bind (run row11439Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11439_8_gram60_run0 : Option (Grid 12) := box11439_8_gram60_run0Rows.map Grid.ofRows
private theorem box11439_8_gram60_run0_eq : (box11439_8_gram54_right.bind (run row11439Orientation.signs 1 0x7150)) = box11439_8_gram60_run0 := by decide +kernel

private theorem box11439_8_gram60_run : box11439_8_gram54_right.bind (run row11439Orientation.signs 1 0x7150) = box11439_8_gram60_run0 :=
  box11439_8_gram60_run0_eq

def box11439_8_gram60 : Tree 12 := .close 1 0x7150
private theorem box11439_8_gram60_checked : box11439_8_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram60_run (by decide +kernel)

def box11439_8_gram54 : Tree 12 := .split 4 0x8753708387a3a753 0 5 (149101947555192) box11439_8_gram55 box11439_8_gram60
private theorem box11439_8_gram54_checked : box11439_8_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram54_run box11439_8_gram54_left_eq box11439_8_gram54_right_eq box11439_8_gram55_checked box11439_8_gram60_checked

private theorem box11439_8_gram61_run : box11439_8_gram53_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram53_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram53_right

private def box11439_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram53_right 0 0 0 5 (158842596021880) false).map Grid.toRows)
private def box11439_8_gram61_left : Option (Grid 12) := box11439_8_gram61_leftRows.map Grid.ofRows
private theorem box11439_8_gram61_left_eq : splitChild? row11439Orientation.signs box11439_8_gram53_right 0 0 0 5 (158842596021880) false = box11439_8_gram61_left := by decide +kernel

private def box11439_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram53_right 0 0 0 5 (158842596021880) true).map Grid.toRows)
private def box11439_8_gram61_right : Option (Grid 12) := box11439_8_gram61_rightRows.map Grid.ofRows
private theorem box11439_8_gram61_right_eq : splitChild? row11439Orientation.signs box11439_8_gram53_right 0 0 0 5 (158842596021880) true = box11439_8_gram61_right := by decide +kernel

private theorem box11439_8_gram62_run : box11439_8_gram61_left.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram61_left :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram61_left

private def box11439_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram61_left 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box11439_8_gram62_left : Option (Grid 12) := box11439_8_gram62_leftRows.map Grid.ofRows
private theorem box11439_8_gram62_left_eq : splitChild? row11439Orientation.signs box11439_8_gram61_left 0 0 3 5 (-45341255885944) false = box11439_8_gram62_left := by decide +kernel

private def box11439_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram61_left 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box11439_8_gram62_right : Option (Grid 12) := box11439_8_gram62_rightRows.map Grid.ofRows
private theorem box11439_8_gram62_right_eq : splitChild? row11439Orientation.signs box11439_8_gram61_left 0 0 3 5 (-45341255885944) true = box11439_8_gram62_right := by decide +kernel

private def box11439_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram62_left.bind (run row11439Orientation.signs 32 0xa04340a1a043a052a253a24342503240431040a182314250324082302130a05240a1425032404310a243a043a05240a1a2414250324021304310a05240a1a241425032402130a183a043a052a2414031817032402130425032404310a183807340313270817042504310708387534031431085a34253a0537053405340314350))).map Grid.toRows)
private def box11439_8_gram63_run0 : Option (Grid 12) := box11439_8_gram63_run0Rows.map Grid.ofRows
private theorem box11439_8_gram63_run0_eq : (box11439_8_gram62_left.bind (run row11439Orientation.signs 32 0xa04340a1a043a052a253a24342503240431040a182314250324082302130a05240a1425032404310a243a043a05240a1a2414250324021304310a05240a1a241425032402130a183a043a052a2414031817032402130425032404310a183807340313270817042504310708387534031431085a34253a0537053405340314350)) = box11439_8_gram63_run0 := by decide +kernel

private def box11439_8_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram63_run0.bind (run row11439Orientation.signs 32 0xa04340a1a043a052a253a24342503240431040a182314250324082302130a05240a1425032404310a243a043a05240a1a2414250324021304310a05240a1a241))).map Grid.toRows)
private def box11439_8_gram63_run32 : Option (Grid 12) := box11439_8_gram63_run32Rows.map Grid.ofRows
private theorem box11439_8_gram63_run32_eq : (box11439_8_gram63_run0.bind (run row11439Orientation.signs 32 0xa04340a1a043a052a253a24342503240431040a182314250324082302130a05240a1425032404310a243a043a05240a1a2414250324021304310a05240a1a241)) = box11439_8_gram63_run32 := by decide +kernel

private theorem box11439_8_gram63_run : box11439_8_gram62_left.bind (run row11439Orientation.signs 64 0xa04340a1a043a052a253a24342503240431040a182314250324082302130a05240a1425032404310a243a043a05240a1a2414250324021304310a05240a1a241425032402130a183a043a052a2414031817032402130425032404310a183807340313270817042504310708387534031431085a34253a0537053405340314350) = box11439_8_gram63_run32 :=
  run_from_eq row11439Orientation.signs 32 32 0xa04340a1a043a052a253a24342503240431040a182314250324082302130a05240a1425032404310a243a043a05240a1a2414250324021304310a05240a1a241425032402130a183a043a052a2414031817032402130425032404310a183807340313270817042504310708387534031431085a34253a0537053405340314350 box11439_8_gram63_run0_eq (box11439_8_gram63_run32_eq)

private def box11439_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram63_run32 0 0 3 10 (-137782141837352) false).map Grid.toRows)
private def box11439_8_gram63_left : Option (Grid 12) := box11439_8_gram63_leftRows.map Grid.ofRows
private theorem box11439_8_gram63_left_eq : splitChild? row11439Orientation.signs box11439_8_gram63_run32 0 0 3 10 (-137782141837352) false = box11439_8_gram63_left := by decide +kernel

private def box11439_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram63_run32 0 0 3 10 (-137782141837352) true).map Grid.toRows)
private def box11439_8_gram63_right : Option (Grid 12) := box11439_8_gram63_rightRows.map Grid.ofRows
private theorem box11439_8_gram63_right_eq : splitChild? row11439Orientation.signs box11439_8_gram63_run32 0 0 3 10 (-137782141837352) true = box11439_8_gram63_right := by decide +kernel

private def box11439_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram63_left.bind (run row11439Orientation.signs 13 0xa085a0835083a0528052852082a58053825085305083805385a3))).map Grid.toRows)
private def box11439_8_gram64_run0 : Option (Grid 12) := box11439_8_gram64_run0Rows.map Grid.ofRows
private theorem box11439_8_gram64_run0_eq : (box11439_8_gram63_left.bind (run row11439Orientation.signs 13 0xa085a0835083a0528052852082a58053825085305083805385a3)) = box11439_8_gram64_run0 := by decide +kernel

private theorem box11439_8_gram64_run : box11439_8_gram63_left.bind (run row11439Orientation.signs 13 0xa085a0835083a0528052852082a58053825085305083805385a3) = box11439_8_gram64_run0 :=
  box11439_8_gram64_run0_eq

def box11439_8_gram64 : Tree 12 := .close 13 0xa085a0835083a0528052852082a58053825085305083805385a3
private theorem box11439_8_gram64_checked : box11439_8_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram64_run (by decide +kernel)

private def box11439_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram63_right.bind (run row11439Orientation.signs 3 0x403143a04310))).map Grid.toRows)
private def box11439_8_gram65_run0 : Option (Grid 12) := box11439_8_gram65_run0Rows.map Grid.ofRows
private theorem box11439_8_gram65_run0_eq : (box11439_8_gram63_right.bind (run row11439Orientation.signs 3 0x403143a04310)) = box11439_8_gram65_run0 := by decide +kernel

private theorem box11439_8_gram65_run : box11439_8_gram63_right.bind (run row11439Orientation.signs 3 0x403143a04310) = box11439_8_gram65_run0 :=
  box11439_8_gram65_run0_eq

def box11439_8_gram65 : Tree 12 := .close 3 0x403143a04310
private theorem box11439_8_gram65_checked : box11439_8_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram65_run (by decide +kernel)

def box11439_8_gram63 : Tree 12 := .split 64 0xa04340a1a043a052a253a24342503240431040a182314250324082302130a05240a1425032404310a243a043a05240a1a2414250324021304310a05240a1a241425032402130a183a043a052a2414031817032402130425032404310a183807340313270817042504310708387534031431085a34253a0537053405340314350 3 10 (-137782141837352) box11439_8_gram64 box11439_8_gram65
private theorem box11439_8_gram63_checked : box11439_8_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram62_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram63_run box11439_8_gram63_left_eq box11439_8_gram63_right_eq box11439_8_gram64_checked box11439_8_gram65_checked

private def box11439_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram62_right.bind (run row11439Orientation.signs 7 0x82303270a27676a5a75387537053))).map Grid.toRows)
private def box11439_8_gram66_run0 : Option (Grid 12) := box11439_8_gram66_run0Rows.map Grid.ofRows
private theorem box11439_8_gram66_run0_eq : (box11439_8_gram62_right.bind (run row11439Orientation.signs 7 0x82303270a27676a5a75387537053)) = box11439_8_gram66_run0 := by decide +kernel

private theorem box11439_8_gram66_run : box11439_8_gram62_right.bind (run row11439Orientation.signs 7 0x82303270a27676a5a75387537053) = box11439_8_gram66_run0 :=
  box11439_8_gram66_run0_eq

private def box11439_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram66_run0 0 0 3 10 (-137782141837352) false).map Grid.toRows)
private def box11439_8_gram66_left : Option (Grid 12) := box11439_8_gram66_leftRows.map Grid.ofRows
private theorem box11439_8_gram66_left_eq : splitChild? row11439Orientation.signs box11439_8_gram66_run0 0 0 3 10 (-137782141837352) false = box11439_8_gram66_left := by decide +kernel

private def box11439_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram66_run0 0 0 3 10 (-137782141837352) true).map Grid.toRows)
private def box11439_8_gram66_right : Option (Grid 12) := box11439_8_gram66_rightRows.map Grid.ofRows
private theorem box11439_8_gram66_right_eq : splitChild? row11439Orientation.signs box11439_8_gram66_run0 0 0 3 10 (-137782141837352) true = box11439_8_gram66_right := by decide +kernel

private def box11439_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram66_left.bind (run row11439Orientation.signs 32 0xa083a0628052605265a060a882a6a083865350828052605263a165a061a06170652063a860a882a686726072a05276a1825061a7a276a1837183a083a073617276a1823182308130213061203210217561a3a18351837083807360728170217082a587a385a3a753))).map Grid.toRows)
private def box11439_8_gram67_run0 : Option (Grid 12) := box11439_8_gram67_run0Rows.map Grid.ofRows
private theorem box11439_8_gram67_run0_eq : (box11439_8_gram66_left.bind (run row11439Orientation.signs 32 0xa083a0628052605265a060a882a6a083865350828052605263a165a061a06170652063a860a882a686726072a05276a1825061a7a276a1837183a083a073617276a1823182308130213061203210217561a3a18351837083807360728170217082a587a385a3a753)) = box11439_8_gram67_run0 := by decide +kernel

private def box11439_8_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram67_run0.bind (run row11439Orientation.signs 20 0xa083a0628052605265a060a882a6a083865350828052605263a165a061a06170652063a860a882a6))).map Grid.toRows)
private def box11439_8_gram67_run32 : Option (Grid 12) := box11439_8_gram67_run32Rows.map Grid.ofRows
private theorem box11439_8_gram67_run32_eq : (box11439_8_gram67_run0.bind (run row11439Orientation.signs 20 0xa083a0628052605265a060a882a6a083865350828052605263a165a061a06170652063a860a882a6)) = box11439_8_gram67_run32 := by decide +kernel

private theorem box11439_8_gram67_run : box11439_8_gram66_left.bind (run row11439Orientation.signs 52 0xa083a0628052605265a060a882a6a083865350828052605263a165a061a06170652063a860a882a686726072a05276a1825061a7a276a1837183a083a073617276a1823182308130213061203210217561a3a18351837083807360728170217082a587a385a3a753) = box11439_8_gram67_run32 :=
  run_from_eq row11439Orientation.signs 32 20 0xa083a0628052605265a060a882a6a083865350828052605263a165a061a06170652063a860a882a686726072a05276a1825061a7a276a1837183a083a073617276a1823182308130213061203210217561a3a18351837083807360728170217082a587a385a3a753 box11439_8_gram67_run0_eq (box11439_8_gram67_run32_eq)

def box11439_8_gram67 : Tree 12 := .close 52 0xa083a0628052605265a060a882a6a083865350828052605263a165a061a06170652063a860a882a686726072a05276a1825061a7a276a1837183a083a073617276a1823182308130213061203210217561a3a18351837083807360728170217082a587a385a3a753
private theorem box11439_8_gram67_checked : box11439_8_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram67_run (by decide +kernel)

private def box11439_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram66_right.bind (run row11439Orientation.signs 18 0xa0414021213032102175a1835183a07342538172a05282318170213082a532a587a385a3))).map Grid.toRows)
private def box11439_8_gram68_run0 : Option (Grid 12) := box11439_8_gram68_run0Rows.map Grid.ofRows
private theorem box11439_8_gram68_run0_eq : (box11439_8_gram66_right.bind (run row11439Orientation.signs 18 0xa0414021213032102175a1835183a07342538172a05282318170213082a532a587a385a3)) = box11439_8_gram68_run0 := by decide +kernel

private theorem box11439_8_gram68_run : box11439_8_gram66_right.bind (run row11439Orientation.signs 18 0xa0414021213032102175a1835183a07342538172a05282318170213082a532a587a385a3) = box11439_8_gram68_run0 :=
  box11439_8_gram68_run0_eq

def box11439_8_gram68 : Tree 12 := .close 18 0xa0414021213032102175a1835183a07342538172a05282318170213082a532a587a385a3
private theorem box11439_8_gram68_checked : box11439_8_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram68_run (by decide +kernel)

def box11439_8_gram66 : Tree 12 := .split 7 0x82303270a27676a5a75387537053 3 10 (-137782141837352) box11439_8_gram67 box11439_8_gram68
private theorem box11439_8_gram66_checked : box11439_8_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram62_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram66_run box11439_8_gram66_left_eq box11439_8_gram66_right_eq box11439_8_gram67_checked box11439_8_gram68_checked

def box11439_8_gram62 : Tree 12 := .split 0 0x0 3 5 (-45341255885944) box11439_8_gram63 box11439_8_gram66
private theorem box11439_8_gram62_checked : box11439_8_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram61_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram62_run box11439_8_gram62_left_eq box11439_8_gram62_right_eq box11439_8_gram63_checked box11439_8_gram66_checked

private def box11439_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram61_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_8_gram69_run0 : Option (Grid 12) := box11439_8_gram69_run0Rows.map Grid.ofRows
private theorem box11439_8_gram69_run0_eq : (box11439_8_gram61_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_8_gram69_run0 := by decide +kernel

private theorem box11439_8_gram69_run : box11439_8_gram61_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_8_gram69_run0 :=
  box11439_8_gram69_run0_eq

def box11439_8_gram69 : Tree 12 := .close 2 0x53a88530
private theorem box11439_8_gram69_checked : box11439_8_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram69_run (by decide +kernel)

def box11439_8_gram61 : Tree 12 := .split 0 0x0 0 5 (158842596021880) box11439_8_gram62 box11439_8_gram69
private theorem box11439_8_gram61_checked : box11439_8_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram61_run box11439_8_gram61_left_eq box11439_8_gram61_right_eq box11439_8_gram62_checked box11439_8_gram69_checked

def box11439_8_gram53 : Tree 12 := .split 0 0x0 3 10 (-160892363325204) box11439_8_gram54 box11439_8_gram61
private theorem box11439_8_gram53_checked : box11439_8_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram53_run box11439_8_gram53_left_eq box11439_8_gram53_right_eq box11439_8_gram54_checked box11439_8_gram61_checked

def box11439_8_gram51 : Tree 12 := .split 1 0x6052 3 5 (-68451477373796) box11439_8_gram52 box11439_8_gram53
theorem box11439_8_gram51_checked : box11439_8_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram51_run box11439_8_gram51_left_eq box11439_8_gram51_right_eq box11439_8_gram52_checked box11439_8_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
