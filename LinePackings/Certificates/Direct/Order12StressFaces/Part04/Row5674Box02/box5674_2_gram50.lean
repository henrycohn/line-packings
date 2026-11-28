module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.Bounds

/-! # Gram checks for row 5674 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram0_right.bind (run row5674Orientation.signs 8 0x603232103261723021303210326121303210326121303210))).map Grid.toRows)
private def box5674_2_gram50_run0 : Option (Grid 12) := box5674_2_gram50_run0Rows.map Grid.ofRows
private theorem box5674_2_gram50_run0_eq : (box5674_2_gram0_right.bind (run row5674Orientation.signs 8 0x603232103261723021303210326121303210326121303210)) = box5674_2_gram50_run0 := by decide +kernel

private def box5674_2_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram50_run0.bind (run row5674Orientation.signs 4 0x6032321032617230))).map Grid.toRows)
private def box5674_2_gram50_run8 : Option (Grid 12) := box5674_2_gram50_run8Rows.map Grid.ofRows
private theorem box5674_2_gram50_run8_eq : (box5674_2_gram50_run0.bind (run row5674Orientation.signs 4 0x6032321032617230)) = box5674_2_gram50_run8 := by decide +kernel

private theorem box5674_2_gram50_run : box5674_2_gram0_right.bind (run row5674Orientation.signs 12 0x603232103261723021303210326121303210326121303210) = box5674_2_gram50_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x603232103261723021303210326121303210326121303210 box5674_2_gram50_run0_eq (box5674_2_gram50_run8_eq)

private def box5674_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram50_run8 0 0 1 9 (104912655279292) false).map Grid.toRows)
private def box5674_2_gram50_left : Option (Grid 12) := box5674_2_gram50_leftRows.map Grid.ofRows
private theorem box5674_2_gram50_left_eq : splitChild? row5674Orientation.signs box5674_2_gram50_run8 0 0 1 9 (104912655279292) false = box5674_2_gram50_left := by decide +kernel

private def box5674_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram50_run8 0 0 1 9 (104912655279292) true).map Grid.toRows)
private def box5674_2_gram50_right : Option (Grid 12) := box5674_2_gram50_rightRows.map Grid.ofRows
private theorem box5674_2_gram50_right_eq : splitChild? row5674Orientation.signs box5674_2_gram50_run8 0 0 1 9 (104912655279292) true = box5674_2_gram50_right := by decide +kernel

private theorem box5674_2_gram51_run : box5674_2_gram50_left.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram50_left :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram50_left

private def box5674_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram50_left 0 0 3 9 (-130351717463337) false).map Grid.toRows)
private def box5674_2_gram51_left : Option (Grid 12) := box5674_2_gram51_leftRows.map Grid.ofRows
private theorem box5674_2_gram51_left_eq : splitChild? row5674Orientation.signs box5674_2_gram50_left 0 0 3 9 (-130351717463337) false = box5674_2_gram51_left := by decide +kernel

private def box5674_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram50_left 0 0 3 9 (-130351717463337) true).map Grid.toRows)
private def box5674_2_gram51_right : Option (Grid 12) := box5674_2_gram51_rightRows.map Grid.ofRows
private theorem box5674_2_gram51_right_eq : splitChild? row5674Orientation.signs box5674_2_gram50_left 0 0 3 9 (-130351717463337) true = box5674_2_gram51_right := by decide +kernel

private def box5674_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram51_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_2_gram52_run0 : Option (Grid 12) := box5674_2_gram52_run0Rows.map Grid.ofRows
private theorem box5674_2_gram52_run0_eq : (box5674_2_gram51_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_2_gram52_run0 := by decide +kernel

private theorem box5674_2_gram52_run : box5674_2_gram51_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_2_gram52_run0 :=
  box5674_2_gram52_run0_eq

private def box5674_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram52_run0 0 0 7 9 (-63039195157743) false).map Grid.toRows)
private def box5674_2_gram52_left : Option (Grid 12) := box5674_2_gram52_leftRows.map Grid.ofRows
private theorem box5674_2_gram52_left_eq : splitChild? row5674Orientation.signs box5674_2_gram52_run0 0 0 7 9 (-63039195157743) false = box5674_2_gram52_left := by decide +kernel

private def box5674_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram52_run0 0 0 7 9 (-63039195157743) true).map Grid.toRows)
private def box5674_2_gram52_right : Option (Grid 12) := box5674_2_gram52_rightRows.map Grid.ofRows
private theorem box5674_2_gram52_right_eq : splitChild? row5674Orientation.signs box5674_2_gram52_run0 0 0 7 9 (-63039195157743) true = box5674_2_gram52_right := by decide +kernel

private theorem box5674_2_gram53_run : box5674_2_gram52_left.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram52_left :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram52_left

private def box5674_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram52_left 0 0 1 9 (60333092601589) false).map Grid.toRows)
private def box5674_2_gram53_left : Option (Grid 12) := box5674_2_gram53_leftRows.map Grid.ofRows
private theorem box5674_2_gram53_left_eq : splitChild? row5674Orientation.signs box5674_2_gram52_left 0 0 1 9 (60333092601589) false = box5674_2_gram53_left := by decide +kernel

private def box5674_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram52_left 0 0 1 9 (60333092601589) true).map Grid.toRows)
private def box5674_2_gram53_right : Option (Grid 12) := box5674_2_gram53_rightRows.map Grid.ofRows
private theorem box5674_2_gram53_right_eq : splitChild? row5674Orientation.signs box5674_2_gram52_left 0 0 1 9 (60333092601589) true = box5674_2_gram53_right := by decide +kernel

private def box5674_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram53_left.bind (run row5674Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5674_2_gram54_run0 : Option (Grid 12) := box5674_2_gram54_run0Rows.map Grid.ofRows
private theorem box5674_2_gram54_run0_eq : (box5674_2_gram53_left.bind (run row5674Orientation.signs 1 0x9261)) = box5674_2_gram54_run0 := by decide +kernel

private theorem box5674_2_gram54_run : box5674_2_gram53_left.bind (run row5674Orientation.signs 1 0x9261) = box5674_2_gram54_run0 :=
  box5674_2_gram54_run0_eq

private def box5674_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram54_run0 0 0 3 9 (-167623954161325) false).map Grid.toRows)
private def box5674_2_gram54_left : Option (Grid 12) := box5674_2_gram54_leftRows.map Grid.ofRows
private theorem box5674_2_gram54_left_eq : splitChild? row5674Orientation.signs box5674_2_gram54_run0 0 0 3 9 (-167623954161325) false = box5674_2_gram54_left := by decide +kernel

private def box5674_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram54_run0 0 0 3 9 (-167623954161325) true).map Grid.toRows)
private def box5674_2_gram54_right : Option (Grid 12) := box5674_2_gram54_rightRows.map Grid.ofRows
private theorem box5674_2_gram54_right_eq : splitChild? row5674Orientation.signs box5674_2_gram54_run0 0 0 3 9 (-167623954161325) true = box5674_2_gram54_right := by decide +kernel

private def box5674_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram54_left.bind (run row5674Orientation.signs 8 0x9076a173a697a3977196769390739063))).map Grid.toRows)
private def box5674_2_gram55_run0 : Option (Grid 12) := box5674_2_gram55_run0Rows.map Grid.ofRows
private theorem box5674_2_gram55_run0_eq : (box5674_2_gram54_left.bind (run row5674Orientation.signs 8 0x9076a173a697a3977196769390739063)) = box5674_2_gram55_run0 := by decide +kernel

private theorem box5674_2_gram55_run : box5674_2_gram54_left.bind (run row5674Orientation.signs 8 0x9076a173a697a3977196769390739063) = box5674_2_gram55_run0 :=
  box5674_2_gram55_run0_eq

private def box5674_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram55_run0 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5674_2_gram55_left : Option (Grid 12) := box5674_2_gram55_leftRows.map Grid.ofRows
private theorem box5674_2_gram55_left_eq : splitChild? row5674Orientation.signs box5674_2_gram55_run0 0 0 1 9 (38043311262737) false = box5674_2_gram55_left := by decide +kernel

private def box5674_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram55_run0 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5674_2_gram55_right : Option (Grid 12) := box5674_2_gram55_rightRows.map Grid.ofRows
private theorem box5674_2_gram55_right_eq : splitChild? row5674Orientation.signs box5674_2_gram55_run0 0 0 1 9 (38043311262737) true = box5674_2_gram55_right := by decide +kernel

private def box5674_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram55_left.bind (run row5674Orientation.signs 8 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190))).map Grid.toRows)
private def box5674_2_gram56_run0 : Option (Grid 12) := box5674_2_gram56_run0Rows.map Grid.ofRows
private theorem box5674_2_gram56_run0_eq : (box5674_2_gram55_left.bind (run row5674Orientation.signs 8 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190)) = box5674_2_gram56_run0 := by decide +kernel

private def box5674_2_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram56_run0.bind (run row5674Orientation.signs 8 0x907595a290a250a2a092a052a2919261759021905097a1769076))).map Grid.toRows)
private def box5674_2_gram56_run8 : Option (Grid 12) := box5674_2_gram56_run8Rows.map Grid.ofRows
private theorem box5674_2_gram56_run8_eq : (box5674_2_gram56_run0.bind (run row5674Orientation.signs 8 0x907595a290a250a2a092a052a2919261759021905097a1769076)) = box5674_2_gram56_run8 := by decide +kernel

private def box5674_2_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram56_run8.bind (run row5674Orientation.signs 5 0x907595a290a250a2a092))).map Grid.toRows)
private def box5674_2_gram56_run16 : Option (Grid 12) := box5674_2_gram56_run16Rows.map Grid.ofRows
private theorem box5674_2_gram56_run16_eq : (box5674_2_gram56_run8.bind (run row5674Orientation.signs 5 0x907595a290a250a2a092)) = box5674_2_gram56_run16 := by decide +kernel

private theorem box5674_2_gram56_run : box5674_2_gram55_left.bind (run row5674Orientation.signs 21 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190) = box5674_2_gram56_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190 box5674_2_gram56_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x907595a290a250a2a092a052a2919261759021905097a1769076 box5674_2_gram56_run8_eq (box5674_2_gram56_run16_eq))

def box5674_2_gram56 : Tree 12 := .close 21 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190
private theorem box5674_2_gram56_checked : box5674_2_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram55_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram56_run (by decide +kernel)

private def box5674_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram55_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_2_gram57_run0 : Option (Grid 12) := box5674_2_gram57_run0Rows.map Grid.ofRows
private theorem box5674_2_gram57_run0_eq : (box5674_2_gram55_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_2_gram57_run0 := by decide +kernel

private theorem box5674_2_gram57_run : box5674_2_gram55_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_2_gram57_run0 :=
  box5674_2_gram57_run0_eq

def box5674_2_gram57 : Tree 12 := .close 1 0x9031
private theorem box5674_2_gram57_checked : box5674_2_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram57_run (by decide +kernel)

def box5674_2_gram55 : Tree 12 := .split 8 0x9076a173a697a3977196769390739063 1 9 (38043311262737) box5674_2_gram56 box5674_2_gram57
private theorem box5674_2_gram55_checked : box5674_2_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram55_run box5674_2_gram55_left_eq box5674_2_gram55_right_eq box5674_2_gram56_checked box5674_2_gram57_checked

private def box5674_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram54_right.bind (run row5674Orientation.signs 7 0xa176a173a697a397719676939063))).map Grid.toRows)
private def box5674_2_gram58_run0 : Option (Grid 12) := box5674_2_gram58_run0Rows.map Grid.ofRows
private theorem box5674_2_gram58_run0_eq : (box5674_2_gram54_right.bind (run row5674Orientation.signs 7 0xa176a173a697a397719676939063)) = box5674_2_gram58_run0 := by decide +kernel

private theorem box5674_2_gram58_run : box5674_2_gram54_right.bind (run row5674Orientation.signs 7 0xa176a173a697a397719676939063) = box5674_2_gram58_run0 :=
  box5674_2_gram58_run0_eq

private def box5674_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram58_run0 0 0 7 9 (-86682027774671) false).map Grid.toRows)
private def box5674_2_gram58_left : Option (Grid 12) := box5674_2_gram58_leftRows.map Grid.ofRows
private theorem box5674_2_gram58_left_eq : splitChild? row5674Orientation.signs box5674_2_gram58_run0 0 0 7 9 (-86682027774671) false = box5674_2_gram58_left := by decide +kernel

private def box5674_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram58_run0 0 0 7 9 (-86682027774671) true).map Grid.toRows)
private def box5674_2_gram58_right : Option (Grid 12) := box5674_2_gram58_rightRows.map Grid.ofRows
private theorem box5674_2_gram58_right_eq : splitChild? row5674Orientation.signs box5674_2_gram58_run0 0 0 7 9 (-86682027774671) true = box5674_2_gram58_right := by decide +kernel

private def box5674_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram58_left.bind (run row5674Orientation.signs 6 0xa29595a2a291a173a063a397))).map Grid.toRows)
private def box5674_2_gram59_run0 : Option (Grid 12) := box5674_2_gram59_run0Rows.map Grid.ofRows
private theorem box5674_2_gram59_run0_eq : (box5674_2_gram58_left.bind (run row5674Orientation.signs 6 0xa29595a2a291a173a063a397)) = box5674_2_gram59_run0 := by decide +kernel

private theorem box5674_2_gram59_run : box5674_2_gram58_left.bind (run row5674Orientation.signs 6 0xa29595a2a291a173a063a397) = box5674_2_gram59_run0 :=
  box5674_2_gram59_run0_eq

private def box5674_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram59_run0 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5674_2_gram59_left : Option (Grid 12) := box5674_2_gram59_leftRows.map Grid.ofRows
private theorem box5674_2_gram59_left_eq : splitChild? row5674Orientation.signs box5674_2_gram59_run0 0 0 1 9 (38043311262737) false = box5674_2_gram59_left := by decide +kernel

private def box5674_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram59_run0 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5674_2_gram59_right : Option (Grid 12) := box5674_2_gram59_rightRows.map Grid.ofRows
private theorem box5674_2_gram59_right_eq : splitChild? row5674Orientation.signs box5674_2_gram59_run0 0 0 1 9 (38043311262737) true = box5674_2_gram59_right := by decide +kernel

private def box5674_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram59_left.bind (run row5674Orientation.signs 8 0x97529521759072902190512072a95097a29595a250a2a092a29192612190))).map Grid.toRows)
private def box5674_2_gram60_run0 : Option (Grid 12) := box5674_2_gram60_run0Rows.map Grid.ofRows
private theorem box5674_2_gram60_run0_eq : (box5674_2_gram59_left.bind (run row5674Orientation.signs 8 0x97529521759072902190512072a95097a29595a250a2a092a29192612190)) = box5674_2_gram60_run0 := by decide +kernel

private def box5674_2_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram60_run0.bind (run row5674Orientation.signs 7 0x97529521759072902190512072a9))).map Grid.toRows)
private def box5674_2_gram60_run8 : Option (Grid 12) := box5674_2_gram60_run8Rows.map Grid.ofRows
private theorem box5674_2_gram60_run8_eq : (box5674_2_gram60_run0.bind (run row5674Orientation.signs 7 0x97529521759072902190512072a9)) = box5674_2_gram60_run8 := by decide +kernel

private theorem box5674_2_gram60_run : box5674_2_gram59_left.bind (run row5674Orientation.signs 15 0x97529521759072902190512072a95097a29595a250a2a092a29192612190) = box5674_2_gram60_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x97529521759072902190512072a95097a29595a250a2a092a29192612190 box5674_2_gram60_run0_eq (box5674_2_gram60_run8_eq)

def box5674_2_gram60 : Tree 12 := .close 15 0x97529521759072902190512072a95097a29595a250a2a092a29192612190
private theorem box5674_2_gram60_checked : box5674_2_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram59_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram60_run (by decide +kernel)

private def box5674_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram59_right.bind (run row5674Orientation.signs 8 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210a297329772a5a29595a2759072902190a29595a250626032a291926132612190))).map Grid.toRows)
private def box5674_2_gram61_run0 : Option (Grid 12) := box5674_2_gram61_run0Rows.map Grid.ofRows
private theorem box5674_2_gram61_run0_eq : (box5674_2_gram59_right.bind (run row5674Orientation.signs 8 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210a297329772a5a29595a2759072902190a29595a250626032a291926132612190)) = box5674_2_gram61_run0 := by decide +kernel

private def box5674_2_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram61_run0.bind (run row5674Orientation.signs 8 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210a297329772a5a29595a2759072902190))).map Grid.toRows)
private def box5674_2_gram61_run8 : Option (Grid 12) := box5674_2_gram61_run8Rows.map Grid.ofRows
private theorem box5674_2_gram61_run8_eq : (box5674_2_gram61_run0.bind (run row5674Orientation.signs 8 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210a297329772a5a29595a2759072902190)) = box5674_2_gram61_run8 := by decide +kernel

private def box5674_2_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram61_run8.bind (run row5674Orientation.signs 8 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210))).map Grid.toRows)
private def box5674_2_gram61_run16 : Option (Grid 12) := box5674_2_gram61_run16Rows.map Grid.ofRows
private theorem box5674_2_gram61_run16_eq : (box5674_2_gram61_run8.bind (run row5674Orientation.signs 8 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210)) = box5674_2_gram61_run16 := by decide +kernel

private def box5674_2_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram61_run16.bind (run row5674Orientation.signs 8 0x72a5a291926175907290213032103297a19772a5a29595a2))).map Grid.toRows)
private def box5674_2_gram61_run24 : Option (Grid 12) := box5674_2_gram61_run24Rows.map Grid.ofRows
private theorem box5674_2_gram61_run24_eq : (box5674_2_gram61_run16.bind (run row5674Orientation.signs 8 0x72a5a291926175907290213032103297a19772a5a29595a2)) = box5674_2_gram61_run24 := by decide +kernel

private def box5674_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram61_run24.bind (run row5674Orientation.signs 4 0x72a5a29192617590))).map Grid.toRows)
private def box5674_2_gram61_run32 : Option (Grid 12) := box5674_2_gram61_run32Rows.map Grid.ofRows
private theorem box5674_2_gram61_run32_eq : (box5674_2_gram61_run24.bind (run row5674Orientation.signs 4 0x72a5a29192617590)) = box5674_2_gram61_run32 := by decide +kernel

private theorem box5674_2_gram61_run : box5674_2_gram59_right.bind (run row5674Orientation.signs 36 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210a297329772a5a29595a2759072902190a29595a250626032a291926132612190) = box5674_2_gram61_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210a297329772a5a29595a2759072902190a29595a250626032a291926132612190 box5674_2_gram61_run0_eq (run_from_eq row5674Orientation.signs 8 20 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210a297329772a5a29595a2759072902190 box5674_2_gram61_run8_eq (run_from_eq row5674Orientation.signs 8 12 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210 box5674_2_gram61_run16_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5a291926175907290213032103297a19772a5a29595a2 box5674_2_gram61_run24_eq (box5674_2_gram61_run32_eq))))

def box5674_2_gram61 : Tree 12 := .close 36 0x72a5a291926175907290213032103297a19772a5a29595a271929072506260329261759021303210a297329772a5a29595a2759072902190a29595a250626032a291926132612190
private theorem box5674_2_gram61_checked : box5674_2_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram61_run (by decide +kernel)

def box5674_2_gram59 : Tree 12 := .split 6 0xa29595a2a291a173a063a397 1 9 (38043311262737) box5674_2_gram60 box5674_2_gram61
private theorem box5674_2_gram59_checked : box5674_2_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram58_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram59_run box5674_2_gram59_left_eq box5674_2_gram59_right_eq box5674_2_gram60_checked box5674_2_gram61_checked

private def box5674_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram58_right.bind (run row5674Orientation.signs 8 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290))).map Grid.toRows)
private def box5674_2_gram62_run0 : Option (Grid 12) := box5674_2_gram62_run0Rows.map Grid.ofRows
private theorem box5674_2_gram62_run0_eq : (box5674_2_gram58_right.bind (run row5674Orientation.signs 8 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290)) = box5674_2_gram62_run0 := by decide +kernel

private def box5674_2_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram62_run0.bind (run row5674Orientation.signs 8 0x72a57590729095a2a29192612190a295a17395a2))).map Grid.toRows)
private def box5674_2_gram62_run8 : Option (Grid 12) := box5674_2_gram62_run8Rows.map Grid.ofRows
private theorem box5674_2_gram62_run8_eq : (box5674_2_gram62_run0.bind (run row5674Orientation.signs 8 0x72a57590729095a2a29192612190a295a17395a2)) = box5674_2_gram62_run8 := by decide +kernel

private def box5674_2_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram62_run8.bind (run row5674Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5674_2_gram62_run16 : Option (Grid 12) := box5674_2_gram62_run16Rows.map Grid.ofRows
private theorem box5674_2_gram62_run16_eq : (box5674_2_gram62_run8.bind (run row5674Orientation.signs 2 0x72a57590)) = box5674_2_gram62_run16 := by decide +kernel

private theorem box5674_2_gram62_run : box5674_2_gram58_right.bind (run row5674Orientation.signs 18 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290) = box5674_2_gram62_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290 box5674_2_gram62_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x72a57590729095a2a29192612190a295a17395a2 box5674_2_gram62_run8_eq (box5674_2_gram62_run16_eq))

def box5674_2_gram62 : Tree 12 := .close 18 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290
private theorem box5674_2_gram62_checked : box5674_2_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram62_run (by decide +kernel)

def box5674_2_gram58 : Tree 12 := .split 7 0xa176a173a697a397719676939063 7 9 (-86682027774671) box5674_2_gram59 box5674_2_gram62
private theorem box5674_2_gram58_checked : box5674_2_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram54_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram58_run box5674_2_gram58_left_eq box5674_2_gram58_right_eq box5674_2_gram59_checked box5674_2_gram62_checked

def box5674_2_gram54 : Tree 12 := .split 1 0x9261 3 9 (-167623954161325) box5674_2_gram55 box5674_2_gram58
private theorem box5674_2_gram54_checked : box5674_2_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram53_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram54_run box5674_2_gram54_left_eq box5674_2_gram54_right_eq box5674_2_gram55_checked box5674_2_gram58_checked

private theorem box5674_2_gram63_run : box5674_2_gram53_right.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram53_right :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram53_right

private def box5674_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram53_right 0 0 3 9 (-159323973393902) false).map Grid.toRows)
private def box5674_2_gram63_left : Option (Grid 12) := box5674_2_gram63_leftRows.map Grid.ofRows
private theorem box5674_2_gram63_left_eq : splitChild? row5674Orientation.signs box5674_2_gram53_right 0 0 3 9 (-159323973393902) false = box5674_2_gram63_left := by decide +kernel

private def box5674_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram53_right 0 0 3 9 (-159323973393902) true).map Grid.toRows)
private def box5674_2_gram63_right : Option (Grid 12) := box5674_2_gram63_rightRows.map Grid.ofRows
private theorem box5674_2_gram63_right_eq : splitChild? row5674Orientation.signs box5674_2_gram53_right 0 0 3 9 (-159323973393902) true = box5674_2_gram63_right := by decide +kernel

private def box5674_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram63_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_2_gram64_run0 : Option (Grid 12) := box5674_2_gram64_run0Rows.map Grid.ofRows
private theorem box5674_2_gram64_run0_eq : (box5674_2_gram63_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_2_gram64_run0 := by decide +kernel

private theorem box5674_2_gram64_run : box5674_2_gram63_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_2_gram64_run0 :=
  box5674_2_gram64_run0_eq

def box5674_2_gram64 : Tree 12 := .close 1 0x9031
private theorem box5674_2_gram64_checked : box5674_2_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram64_run (by decide +kernel)

private def box5674_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram63_right.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932b263b396b932b263b39642907163b932439140917693b29391739063))).map Grid.toRows)
private def box5674_2_gram65_run0 : Option (Grid 12) := box5674_2_gram65_run0Rows.map Grid.ofRows
private theorem box5674_2_gram65_run0_eq : (box5674_2_gram63_right.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932b263b396b932b263b39642907163b932439140917693b29391739063)) = box5674_2_gram65_run0 := by decide +kernel

private def box5674_2_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram65_run0.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932b263b396b932b263b3964290))).map Grid.toRows)
private def box5674_2_gram65_run8 : Option (Grid 12) := box5674_2_gram65_run8Rows.map Grid.ofRows
private theorem box5674_2_gram65_run8_eq : (box5674_2_gram65_run0.bind (run row5674Orientation.signs 8 0xb073b263b796b396b932b263b396b932b263b3964290)) = box5674_2_gram65_run8 := by decide +kernel

private def box5674_2_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram65_run8.bind (run row5674Orientation.signs 3 0xb073b263b796))).map Grid.toRows)
private def box5674_2_gram65_run16 : Option (Grid 12) := box5674_2_gram65_run16Rows.map Grid.ofRows
private theorem box5674_2_gram65_run16_eq : (box5674_2_gram65_run8.bind (run row5674Orientation.signs 3 0xb073b263b796)) = box5674_2_gram65_run16 := by decide +kernel

private theorem box5674_2_gram65_run : box5674_2_gram63_right.bind (run row5674Orientation.signs 19 0xb073b263b796b396b932b263b396b932b263b39642907163b932439140917693b29391739063) = box5674_2_gram65_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xb073b263b796b396b932b263b396b932b263b39642907163b932439140917693b29391739063 box5674_2_gram65_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xb073b263b796b396b932b263b396b932b263b3964290 box5674_2_gram65_run8_eq (box5674_2_gram65_run16_eq))

private def box5674_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram65_run16 0 0 7 9 (-86682027774671) false).map Grid.toRows)
private def box5674_2_gram65_left : Option (Grid 12) := box5674_2_gram65_leftRows.map Grid.ofRows
private theorem box5674_2_gram65_left_eq : splitChild? row5674Orientation.signs box5674_2_gram65_run16 0 0 7 9 (-86682027774671) false = box5674_2_gram65_left := by decide +kernel

private def box5674_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram65_run16 0 0 7 9 (-86682027774671) true).map Grid.toRows)
private def box5674_2_gram65_right : Option (Grid 12) := box5674_2_gram65_rightRows.map Grid.ofRows
private theorem box5674_2_gram65_right_eq : splitChild? row5674Orientation.signs box5674_2_gram65_run16 0 0 7 9 (-86682027774671) true = box5674_2_gram65_right := by decide +kernel

private def box5674_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram65_left.bind (run row5674Orientation.signs 8 0xb430a097b0737163a0634391a697a397b79676939173b062))).map Grid.toRows)
private def box5674_2_gram66_run0 : Option (Grid 12) := box5674_2_gram66_run0Rows.map Grid.ofRows
private theorem box5674_2_gram66_run0_eq : (box5674_2_gram65_left.bind (run row5674Orientation.signs 8 0xb430a097b0737163a0634391a697a397b79676939173b062)) = box5674_2_gram66_run0 := by decide +kernel

private def box5674_2_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram66_run0.bind (run row5674Orientation.signs 4 0xb430a097b0737163))).map Grid.toRows)
private def box5674_2_gram66_run8 : Option (Grid 12) := box5674_2_gram66_run8Rows.map Grid.ofRows
private theorem box5674_2_gram66_run8_eq : (box5674_2_gram66_run0.bind (run row5674Orientation.signs 4 0xb430a097b0737163)) = box5674_2_gram66_run8 := by decide +kernel

private theorem box5674_2_gram66_run : box5674_2_gram65_left.bind (run row5674Orientation.signs 12 0xb430a097b0737163a0634391a697a397b79676939173b062) = box5674_2_gram66_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xb430a097b0737163a0634391a697a397b79676939173b062 box5674_2_gram66_run0_eq (box5674_2_gram66_run8_eq)

private def box5674_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram66_run8 0 0 1 9 (75084583168689) false).map Grid.toRows)
private def box5674_2_gram66_left : Option (Grid 12) := box5674_2_gram66_leftRows.map Grid.ofRows
private theorem box5674_2_gram66_left_eq : splitChild? row5674Orientation.signs box5674_2_gram66_run8 0 0 1 9 (75084583168689) false = box5674_2_gram66_left := by decide +kernel

private def box5674_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram66_run8 0 0 1 9 (75084583168689) true).map Grid.toRows)
private def box5674_2_gram66_right : Option (Grid 12) := box5674_2_gram66_rightRows.map Grid.ofRows
private theorem box5674_2_gram66_right_eq : splitChild? row5674Orientation.signs box5674_2_gram66_run8 0 0 1 9 (75084583168689) true = box5674_2_gram66_right := by decide +kernel

private def box5674_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram66_left.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174b162b062b932b432b29174b8b18481747490b43074b8b4324391429140919031))).map Grid.toRows)
private def box5674_2_gram67_run0 : Option (Grid 12) := box5674_2_gram67_run0Rows.map Grid.ofRows
private theorem box5674_2_gram67_run0_eq : (box5674_2_gram66_left.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174b162b062b932b432b29174b8b18481747490b43074b8b4324391429140919031)) = box5674_2_gram67_run0 := by decide +kernel

private def box5674_2_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram67_run0.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174b162b062b932b432b29174b8b1848174))).map Grid.toRows)
private def box5674_2_gram67_run8 : Option (Grid 12) := box5674_2_gram67_run8Rows.map Grid.ofRows
private theorem box5674_2_gram67_run8_eq : (box5674_2_gram67_run0.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174b162b062b932b432b29174b8b1848174)) = box5674_2_gram67_run8 := by decide +kernel

private def box5674_2_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram67_run8.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174))).map Grid.toRows)
private def box5674_2_gram67_run16 : Option (Grid 12) := box5674_2_gram67_run16Rows.map Grid.ofRows
private theorem box5674_2_gram67_run16_eq : (box5674_2_gram67_run8.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174)) = box5674_2_gram67_run16 := by decide +kernel

private def box5674_2_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram67_run16.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932))).map Grid.toRows)
private def box5674_2_gram67_run24 : Option (Grid 12) := box5674_2_gram67_run24Rows.map Grid.ofRows
private theorem box5674_2_gram67_run24_eq : (box5674_2_gram67_run16.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932)) = box5674_2_gram67_run24 := by decide +kernel

private def box5674_2_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram67_run24.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210))).map Grid.toRows)
private def box5674_2_gram67_run32 : Option (Grid 12) := box5674_2_gram67_run32Rows.map Grid.ofRows
private theorem box5674_2_gram67_run32_eq : (box5674_2_gram67_run24.bind (run row5674Orientation.signs 8 0x42b343b24291b2613261b430213043104210)) = box5674_2_gram67_run32 := by decide +kernel

private def box5674_2_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram67_run32.bind (run row5674Orientation.signs 1 0x42b3))).map Grid.toRows)
private def box5674_2_gram67_run40 : Option (Grid 12) := box5674_2_gram67_run40Rows.map Grid.ofRows
private theorem box5674_2_gram67_run40_eq : (box5674_2_gram67_run32.bind (run row5674Orientation.signs 1 0x42b3)) = box5674_2_gram67_run40 := by decide +kernel

private theorem box5674_2_gram67_run : box5674_2_gram66_left.bind (run row5674Orientation.signs 41 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174b162b062b932b432b29174b8b18481747490b43074b8b4324391429140919031) = box5674_2_gram67_run40 :=
  run_from_eq row5674Orientation.signs 8 33 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174b162b062b932b432b29174b8b18481747490b43074b8b4324391429140919031 box5674_2_gram67_run0_eq (run_from_eq row5674Orientation.signs 8 25 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174b162b062b932b432b29174b8b1848174 box5674_2_gram67_run8_eq (run_from_eq row5674Orientation.signs 8 17 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174 box5674_2_gram67_run16_eq (run_from_eq row5674Orientation.signs 8 9 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932 box5674_2_gram67_run24_eq (run_from_eq row5674Orientation.signs 8 1 0x42b343b24291b2613261b430213043104210 box5674_2_gram67_run32_eq (box5674_2_gram67_run40_eq)))))

def box5674_2_gram67 : Tree 12 := .close 41 0x42b343b24291b2613261b430213043104210321021b6b396b184817440b3b062b932b291b031b43074b8b796b396b1848174b162b062b932b432b29174b8b18481747490b43074b8b4324391429140919031
private theorem box5674_2_gram67_checked : box5674_2_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram66_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram67_run (by decide +kernel)

private def box5674_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram66_right.bind (run row5674Orientation.signs 8 0x209442b340b3b243b062b430b0a642b36093b243b4324391429140919031))).map Grid.toRows)
private def box5674_2_gram68_run0 : Option (Grid 12) := box5674_2_gram68_run0Rows.map Grid.ofRows
private theorem box5674_2_gram68_run0_eq : (box5674_2_gram66_right.bind (run row5674Orientation.signs 8 0x209442b340b3b243b062b430b0a642b36093b243b4324391429140919031)) = box5674_2_gram68_run0 := by decide +kernel

private def box5674_2_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram68_run0.bind (run row5674Orientation.signs 7 0x209442b340b3b243b062b430b0a6))).map Grid.toRows)
private def box5674_2_gram68_run8 : Option (Grid 12) := box5674_2_gram68_run8Rows.map Grid.ofRows
private theorem box5674_2_gram68_run8_eq : (box5674_2_gram68_run0.bind (run row5674Orientation.signs 7 0x209442b340b3b243b062b430b0a6)) = box5674_2_gram68_run8 := by decide +kernel

private theorem box5674_2_gram68_run : box5674_2_gram66_right.bind (run row5674Orientation.signs 15 0x209442b340b3b243b062b430b0a642b36093b243b4324391429140919031) = box5674_2_gram68_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x209442b340b3b243b062b430b0a642b36093b243b4324391429140919031 box5674_2_gram68_run0_eq (box5674_2_gram68_run8_eq)

def box5674_2_gram68 : Tree 12 := .close 15 0x209442b340b3b243b062b430b0a642b36093b243b4324391429140919031
private theorem box5674_2_gram68_checked : box5674_2_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram66_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram68_run (by decide +kernel)

def box5674_2_gram66 : Tree 12 := .split 12 0xb430a097b0737163a0634391a697a397b79676939173b062 1 9 (75084583168689) box5674_2_gram67 box5674_2_gram68
private theorem box5674_2_gram66_checked : box5674_2_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram66_run box5674_2_gram66_left_eq box5674_2_gram66_right_eq box5674_2_gram67_checked box5674_2_gram68_checked

private def box5674_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram65_right.bind (run row5674Orientation.signs 8 0x70967094907474b8b487b7847490b43074b8b07343914091b4306097b796769391739073b062))).map Grid.toRows)
private def box5674_2_gram69_run0 : Option (Grid 12) := box5674_2_gram69_run0Rows.map Grid.ofRows
private theorem box5674_2_gram69_run0_eq : (box5674_2_gram65_right.bind (run row5674Orientation.signs 8 0x70967094907474b8b487b7847490b43074b8b07343914091b4306097b796769391739073b062)) = box5674_2_gram69_run0 := by decide +kernel

private def box5674_2_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram69_run0.bind (run row5674Orientation.signs 8 0x70967094907474b8b487b7847490b43074b8b0734391))).map Grid.toRows)
private def box5674_2_gram69_run8 : Option (Grid 12) := box5674_2_gram69_run8Rows.map Grid.ofRows
private theorem box5674_2_gram69_run8_eq : (box5674_2_gram69_run0.bind (run row5674Orientation.signs 8 0x70967094907474b8b487b7847490b43074b8b0734391)) = box5674_2_gram69_run8 := by decide +kernel

private def box5674_2_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram69_run8.bind (run row5674Orientation.signs 3 0x709670949074))).map Grid.toRows)
private def box5674_2_gram69_run16 : Option (Grid 12) := box5674_2_gram69_run16Rows.map Grid.ofRows
private theorem box5674_2_gram69_run16_eq : (box5674_2_gram69_run8.bind (run row5674Orientation.signs 3 0x709670949074)) = box5674_2_gram69_run16 := by decide +kernel

private theorem box5674_2_gram69_run : box5674_2_gram65_right.bind (run row5674Orientation.signs 19 0x70967094907474b8b487b7847490b43074b8b07343914091b4306097b796769391739073b062) = box5674_2_gram69_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x70967094907474b8b487b7847490b43074b8b07343914091b4306097b796769391739073b062 box5674_2_gram69_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x70967094907474b8b487b7847490b43074b8b0734391 box5674_2_gram69_run8_eq (box5674_2_gram69_run16_eq))

def box5674_2_gram69 : Tree 12 := .close 19 0x70967094907474b8b487b7847490b43074b8b07343914091b4306097b796769391739073b062
private theorem box5674_2_gram69_checked : box5674_2_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram69_run (by decide +kernel)

def box5674_2_gram65 : Tree 12 := .split 19 0xb073b263b796b396b932b263b396b932b263b39642907163b932439140917693b29391739063 7 9 (-86682027774671) box5674_2_gram66 box5674_2_gram69
private theorem box5674_2_gram65_checked : box5674_2_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram65_run box5674_2_gram65_left_eq box5674_2_gram65_right_eq box5674_2_gram66_checked box5674_2_gram69_checked

def box5674_2_gram63 : Tree 12 := .split 0 0x0 3 9 (-159323973393902) box5674_2_gram64 box5674_2_gram65
private theorem box5674_2_gram63_checked : box5674_2_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram53_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram63_run box5674_2_gram63_left_eq box5674_2_gram63_right_eq box5674_2_gram64_checked box5674_2_gram65_checked

def box5674_2_gram53 : Tree 12 := .split 0 0x0 1 9 (60333092601589) box5674_2_gram54 box5674_2_gram63
private theorem box5674_2_gram53_checked : box5674_2_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram52_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram53_run box5674_2_gram53_left_eq box5674_2_gram53_right_eq box5674_2_gram54_checked box5674_2_gram63_checked

private def box5674_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram52_right.bind (run row5674Orientation.signs 8 0x7693a397937676939376769390639073))).map Grid.toRows)
private def box5674_2_gram70_run0 : Option (Grid 12) := box5674_2_gram70_run0Rows.map Grid.ofRows
private theorem box5674_2_gram70_run0_eq : (box5674_2_gram52_right.bind (run row5674Orientation.signs 8 0x7693a397937676939376769390639073)) = box5674_2_gram70_run0 := by decide +kernel

private theorem box5674_2_gram70_run : box5674_2_gram52_right.bind (run row5674Orientation.signs 8 0x7693a397937676939376769390639073) = box5674_2_gram70_run0 :=
  box5674_2_gram70_run0_eq

private def box5674_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram70_run0 0 0 1 9 (62591844572375) false).map Grid.toRows)
private def box5674_2_gram70_left : Option (Grid 12) := box5674_2_gram70_leftRows.map Grid.ofRows
private theorem box5674_2_gram70_left_eq : splitChild? row5674Orientation.signs box5674_2_gram70_run0 0 0 1 9 (62591844572375) false = box5674_2_gram70_left := by decide +kernel

private def box5674_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram70_run0 0 0 1 9 (62591844572375) true).map Grid.toRows)
private def box5674_2_gram70_right : Option (Grid 12) := box5674_2_gram70_rightRows.map Grid.ofRows
private theorem box5674_2_gram70_right_eq : splitChild? row5674Orientation.signs box5674_2_gram70_run0 0 0 1 9 (62591844572375) true = box5674_2_gram70_right := by decide +kernel

private def box5674_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram70_left.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190))).map Grid.toRows)
private def box5674_2_gram71_run0 : Option (Grid 12) := box5674_2_gram71_run0Rows.map Grid.ofRows
private theorem box5674_2_gram71_run0_eq : (box5674_2_gram70_left.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190)) = box5674_2_gram71_run0 := by decide +kernel

private def box5674_2_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram71_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190a176907695a25062a691))).map Grid.toRows)
private def box5674_2_gram71_run8 : Option (Grid 12) := box5674_2_gram71_run8Rows.map Grid.ofRows
private theorem box5674_2_gram71_run8_eq : (box5674_2_gram71_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190a176907695a25062a691)) = box5674_2_gram71_run8 := by decide +kernel

private def box5674_2_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram71_run8.bind (run row5674Orientation.signs 4 0x72a5a295a2919261))).map Grid.toRows)
private def box5674_2_gram71_run16 : Option (Grid 12) := box5674_2_gram71_run16Rows.map Grid.ofRows
private theorem box5674_2_gram71_run16_eq : (box5674_2_gram71_run8.bind (run row5674Orientation.signs 4 0x72a5a295a2919261)) = box5674_2_gram71_run16 := by decide +kernel

private theorem box5674_2_gram71_run : box5674_2_gram70_left.bind (run row5674Orientation.signs 20 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190) = box5674_2_gram71_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190 box5674_2_gram71_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5a295a2919261759072902190a176907695a25062a691 box5674_2_gram71_run8_eq (box5674_2_gram71_run16_eq))

def box5674_2_gram71 : Tree 12 := .close 20 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190
private theorem box5674_2_gram71_checked : box5674_2_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram70_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram71_run (by decide +kernel)

private def box5674_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram70_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_2_gram72_run0 : Option (Grid 12) := box5674_2_gram72_run0Rows.map Grid.ofRows
private theorem box5674_2_gram72_run0_eq : (box5674_2_gram70_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_2_gram72_run0 := by decide +kernel

private theorem box5674_2_gram72_run : box5674_2_gram70_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_2_gram72_run0 :=
  box5674_2_gram72_run0_eq

private def box5674_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram72_run0 0 0 3 9 (-158316975384374) false).map Grid.toRows)
private def box5674_2_gram72_left : Option (Grid 12) := box5674_2_gram72_leftRows.map Grid.ofRows
private theorem box5674_2_gram72_left_eq : splitChild? row5674Orientation.signs box5674_2_gram72_run0 0 0 3 9 (-158316975384374) false = box5674_2_gram72_left := by decide +kernel

private def box5674_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram72_run0 0 0 3 9 (-158316975384374) true).map Grid.toRows)
private def box5674_2_gram72_right : Option (Grid 12) := box5674_2_gram72_rightRows.map Grid.ofRows
private theorem box5674_2_gram72_right_eq : splitChild? row5674Orientation.signs box5674_2_gram72_run0 0 0 3 9 (-158316975384374) true = box5674_2_gram72_right := by decide +kernel

private def box5674_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram72_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_2_gram73_run0 : Option (Grid 12) := box5674_2_gram73_run0Rows.map Grid.ofRows
private theorem box5674_2_gram73_run0_eq : (box5674_2_gram72_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_2_gram73_run0 := by decide +kernel

private theorem box5674_2_gram73_run : box5674_2_gram72_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_2_gram73_run0 :=
  box5674_2_gram73_run0_eq

def box5674_2_gram73 : Tree 12 := .close 1 0x9031
private theorem box5674_2_gram73_checked : box5674_2_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram72_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram73_run (by decide +kernel)

private def box5674_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram72_right.bind (run row5674Orientation.signs 8 0x74b87490b430b063b06240916097b796b39690767693b293b932))).map Grid.toRows)
private def box5674_2_gram74_run0 : Option (Grid 12) := box5674_2_gram74_run0Rows.map Grid.ofRows
private theorem box5674_2_gram74_run0_eq : (box5674_2_gram72_right.bind (run row5674Orientation.signs 8 0x74b87490b430b063b06240916097b796b39690767693b293b932)) = box5674_2_gram74_run0 := by decide +kernel

private def box5674_2_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram74_run0.bind (run row5674Orientation.signs 5 0x74b87490b430b063b062))).map Grid.toRows)
private def box5674_2_gram74_run8 : Option (Grid 12) := box5674_2_gram74_run8Rows.map Grid.ofRows
private theorem box5674_2_gram74_run8_eq : (box5674_2_gram74_run0.bind (run row5674Orientation.signs 5 0x74b87490b430b063b062)) = box5674_2_gram74_run8 := by decide +kernel

private theorem box5674_2_gram74_run : box5674_2_gram72_right.bind (run row5674Orientation.signs 13 0x74b87490b430b063b06240916097b796b39690767693b293b932) = box5674_2_gram74_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x74b87490b430b063b06240916097b796b39690767693b293b932 box5674_2_gram74_run0_eq (box5674_2_gram74_run8_eq)

def box5674_2_gram74 : Tree 12 := .close 13 0x74b87490b430b063b06240916097b796b39690767693b293b932
private theorem box5674_2_gram74_checked : box5674_2_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram74_run (by decide +kernel)

def box5674_2_gram72 : Tree 12 := .split 1 0x4391 3 9 (-158316975384374) box5674_2_gram73 box5674_2_gram74
private theorem box5674_2_gram72_checked : box5674_2_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram70_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram72_run box5674_2_gram72_left_eq box5674_2_gram72_right_eq box5674_2_gram73_checked box5674_2_gram74_checked

def box5674_2_gram70 : Tree 12 := .split 8 0x7693a397937676939376769390639073 1 9 (62591844572375) box5674_2_gram71 box5674_2_gram72
private theorem box5674_2_gram70_checked : box5674_2_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram52_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram70_run box5674_2_gram70_left_eq box5674_2_gram70_right_eq box5674_2_gram71_checked box5674_2_gram72_checked

def box5674_2_gram52 : Tree 12 := .split 1 0x9073 7 9 (-63039195157743) box5674_2_gram53 box5674_2_gram70
private theorem box5674_2_gram52_checked : box5674_2_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram52_run box5674_2_gram52_left_eq box5674_2_gram52_right_eq box5674_2_gram53_checked box5674_2_gram70_checked

private def box5674_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram51_right.bind (run row5674Orientation.signs 8 0x5320321072a5b293506260322130321021303296))).map Grid.toRows)
private def box5674_2_gram75_run0 : Option (Grid 12) := box5674_2_gram75_run0Rows.map Grid.ofRows
private theorem box5674_2_gram75_run0_eq : (box5674_2_gram51_right.bind (run row5674Orientation.signs 8 0x5320321072a5b293506260322130321021303296)) = box5674_2_gram75_run0 := by decide +kernel

private def box5674_2_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram75_run0.bind (run row5674Orientation.signs 2 0x53203210))).map Grid.toRows)
private def box5674_2_gram75_run8 : Option (Grid 12) := box5674_2_gram75_run8Rows.map Grid.ofRows
private theorem box5674_2_gram75_run8_eq : (box5674_2_gram75_run0.bind (run row5674Orientation.signs 2 0x53203210)) = box5674_2_gram75_run8 := by decide +kernel

private theorem box5674_2_gram75_run : box5674_2_gram51_right.bind (run row5674Orientation.signs 10 0x5320321072a5b293506260322130321021303296) = box5674_2_gram75_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x5320321072a5b293506260322130321021303296 box5674_2_gram75_run0_eq (box5674_2_gram75_run8_eq)

private def box5674_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram75_run8 0 0 7 9 (-63039195157743) false).map Grid.toRows)
private def box5674_2_gram75_left : Option (Grid 12) := box5674_2_gram75_leftRows.map Grid.ofRows
private theorem box5674_2_gram75_left_eq : splitChild? row5674Orientation.signs box5674_2_gram75_run8 0 0 7 9 (-63039195157743) false = box5674_2_gram75_left := by decide +kernel

private def box5674_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram75_run8 0 0 7 9 (-63039195157743) true).map Grid.toRows)
private def box5674_2_gram75_right : Option (Grid 12) := box5674_2_gram75_rightRows.map Grid.ofRows
private theorem box5674_2_gram75_right_eq : splitChild? row5674Orientation.signs box5674_2_gram75_run8 0 0 7 9 (-63039195157743) true = box5674_2_gram75_right := by decide +kernel

private theorem box5674_2_gram76_run : box5674_2_gram75_left.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram75_left :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram75_left

private def box5674_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram75_left 0 0 1 9 (70390025248118) false).map Grid.toRows)
private def box5674_2_gram76_left : Option (Grid 12) := box5674_2_gram76_leftRows.map Grid.ofRows
private theorem box5674_2_gram76_left_eq : splitChild? row5674Orientation.signs box5674_2_gram75_left 0 0 1 9 (70390025248118) false = box5674_2_gram76_left := by decide +kernel

private def box5674_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram75_left 0 0 1 9 (70390025248118) true).map Grid.toRows)
private def box5674_2_gram76_right : Option (Grid 12) := box5674_2_gram76_rightRows.map Grid.ofRows
private theorem box5674_2_gram76_right_eq : splitChild? row5674Orientation.signs box5674_2_gram75_left 0 0 1 9 (70390025248118) true = box5674_2_gram76_right := by decide +kernel

private def box5674_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram76_left.bind (run row5674Orientation.signs 8 0x71322130329772a5a29571929572759072a5a295a2937293329190317590a39795b6917390637192b93260329321))).map Grid.toRows)
private def box5674_2_gram77_run0 : Option (Grid 12) := box5674_2_gram77_run0Rows.map Grid.ofRows
private theorem box5674_2_gram77_run0_eq : (box5674_2_gram76_left.bind (run row5674Orientation.signs 8 0x71322130329772a5a29571929572759072a5a295a2937293329190317590a39795b6917390637192b93260329321)) = box5674_2_gram77_run0 := by decide +kernel

private def box5674_2_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram77_run0.bind (run row5674Orientation.signs 8 0x71322130329772a5a29571929572759072a5a295a2937293329190317590))).map Grid.toRows)
private def box5674_2_gram77_run8 : Option (Grid 12) := box5674_2_gram77_run8Rows.map Grid.ofRows
private theorem box5674_2_gram77_run8_eq : (box5674_2_gram77_run0.bind (run row5674Orientation.signs 8 0x71322130329772a5a29571929572759072a5a295a2937293329190317590)) = box5674_2_gram77_run8 := by decide +kernel

private def box5674_2_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram77_run8.bind (run row5674Orientation.signs 7 0x71322130329772a5a29571929572))).map Grid.toRows)
private def box5674_2_gram77_run16 : Option (Grid 12) := box5674_2_gram77_run16Rows.map Grid.ofRows
private theorem box5674_2_gram77_run16_eq : (box5674_2_gram77_run8.bind (run row5674Orientation.signs 7 0x71322130329772a5a29571929572)) = box5674_2_gram77_run16 := by decide +kernel

private theorem box5674_2_gram77_run : box5674_2_gram76_left.bind (run row5674Orientation.signs 23 0x71322130329772a5a29571929572759072a5a295a2937293329190317590a39795b6917390637192b93260329321) = box5674_2_gram77_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x71322130329772a5a29571929572759072a5a295a2937293329190317590a39795b6917390637192b93260329321 box5674_2_gram77_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x71322130329772a5a29571929572759072a5a295a2937293329190317590 box5674_2_gram77_run8_eq (box5674_2_gram77_run16_eq))

def box5674_2_gram77 : Tree 12 := .close 23 0x71322130329772a5a29571929572759072a5a295a2937293329190317590a39795b6917390637192b93260329321
private theorem box5674_2_gram77_checked : box5674_2_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram76_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram77_run (by decide +kernel)

private def box5674_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram76_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_2_gram78_run0 : Option (Grid 12) := box5674_2_gram78_run0Rows.map Grid.ofRows
private theorem box5674_2_gram78_run0_eq : (box5674_2_gram76_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_2_gram78_run0 := by decide +kernel

private theorem box5674_2_gram78_run : box5674_2_gram76_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_2_gram78_run0 :=
  box5674_2_gram78_run0_eq

private def box5674_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram78_run0 0 0 3 9 (-100285089016884) false).map Grid.toRows)
private def box5674_2_gram78_left : Option (Grid 12) := box5674_2_gram78_leftRows.map Grid.ofRows
private theorem box5674_2_gram78_left_eq : splitChild? row5674Orientation.signs box5674_2_gram78_run0 0 0 3 9 (-100285089016884) false = box5674_2_gram78_left := by decide +kernel

private def box5674_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram78_run0 0 0 3 9 (-100285089016884) true).map Grid.toRows)
private def box5674_2_gram78_right : Option (Grid 12) := box5674_2_gram78_rightRows.map Grid.ofRows
private theorem box5674_2_gram78_right_eq : splitChild? row5674Orientation.signs box5674_2_gram78_run0 0 0 3 9 (-100285089016884) true = box5674_2_gram78_right := by decide +kernel

private def box5674_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram78_left.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b430b396b162b062b9324091b29390634391))).map Grid.toRows)
private def box5674_2_gram79_run0 : Option (Grid 12) := box5674_2_gram79_run0Rows.map Grid.ofRows
private theorem box5674_2_gram79_run0_eq : (box5674_2_gram78_left.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b430b396b162b062b9324091b29390634391)) = box5674_2_gram79_run0 := by decide +kernel

private def box5674_2_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram79_run0.bind (run row5674Orientation.signs 7 0x62b1b2612130321021b6b194b430))).map Grid.toRows)
private def box5674_2_gram79_run8 : Option (Grid 12) := box5674_2_gram79_run8Rows.map Grid.ofRows
private theorem box5674_2_gram79_run8_eq : (box5674_2_gram79_run0.bind (run row5674Orientation.signs 7 0x62b1b2612130321021b6b194b430)) = box5674_2_gram79_run8 := by decide +kernel

private theorem box5674_2_gram79_run : box5674_2_gram78_left.bind (run row5674Orientation.signs 15 0x62b1b2612130321021b6b194b430b396b162b062b9324091b29390634391) = box5674_2_gram79_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x62b1b2612130321021b6b194b430b396b162b062b9324091b29390634391 box5674_2_gram79_run0_eq (box5674_2_gram79_run8_eq)

def box5674_2_gram79 : Tree 12 := .close 15 0x62b1b2612130321021b6b194b430b396b162b062b9324091b29390634391
private theorem box5674_2_gram79_checked : box5674_2_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram78_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram79_run (by decide +kernel)

private def box5674_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram78_right.bind (run row5674Orientation.signs 8 0x72a57593a293729353b2759053a7a39795b63296b29392639063b932))).map Grid.toRows)
private def box5674_2_gram80_run0 : Option (Grid 12) := box5674_2_gram80_run0Rows.map Grid.ofRows
private theorem box5674_2_gram80_run0_eq : (box5674_2_gram78_right.bind (run row5674Orientation.signs 8 0x72a57593a293729353b2759053a7a39795b63296b29392639063b932)) = box5674_2_gram80_run0 := by decide +kernel

private def box5674_2_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram80_run0.bind (run row5674Orientation.signs 6 0x72a57593a293729353b27590))).map Grid.toRows)
private def box5674_2_gram80_run8 : Option (Grid 12) := box5674_2_gram80_run8Rows.map Grid.ofRows
private theorem box5674_2_gram80_run8_eq : (box5674_2_gram80_run0.bind (run row5674Orientation.signs 6 0x72a57593a293729353b27590)) = box5674_2_gram80_run8 := by decide +kernel

private theorem box5674_2_gram80_run : box5674_2_gram78_right.bind (run row5674Orientation.signs 14 0x72a57593a293729353b2759053a7a39795b63296b29392639063b932) = box5674_2_gram80_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x72a57593a293729353b2759053a7a39795b63296b29392639063b932 box5674_2_gram80_run0_eq (box5674_2_gram80_run8_eq)

def box5674_2_gram80 : Tree 12 := .close 14 0x72a57593a293729353b2759053a7a39795b63296b29392639063b932
private theorem box5674_2_gram80_checked : box5674_2_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram78_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram80_run (by decide +kernel)

def box5674_2_gram78 : Tree 12 := .split 1 0x9321 3 9 (-100285089016884) box5674_2_gram79 box5674_2_gram80
private theorem box5674_2_gram78_checked : box5674_2_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram76_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram78_run box5674_2_gram78_left_eq box5674_2_gram78_right_eq box5674_2_gram79_checked box5674_2_gram80_checked

def box5674_2_gram76 : Tree 12 := .split 0 0x0 1 9 (70390025248118) box5674_2_gram77 box5674_2_gram78
private theorem box5674_2_gram76_checked : box5674_2_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram75_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram76_run box5674_2_gram76_left_eq box5674_2_gram76_right_eq box5674_2_gram77_checked box5674_2_gram78_checked

private theorem box5674_2_gram81_run : box5674_2_gram75_right.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram75_right :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram75_right

private def box5674_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram75_right 0 0 1 9 (70390025248118) false).map Grid.toRows)
private def box5674_2_gram81_left : Option (Grid 12) := box5674_2_gram81_leftRows.map Grid.ofRows
private theorem box5674_2_gram81_left_eq : splitChild? row5674Orientation.signs box5674_2_gram75_right 0 0 1 9 (70390025248118) false = box5674_2_gram81_left := by decide +kernel

private def box5674_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram75_right 0 0 1 9 (70390025248118) true).map Grid.toRows)
private def box5674_2_gram81_right : Option (Grid 12) := box5674_2_gram81_rightRows.map Grid.ofRows
private theorem box5674_2_gram81_right_eq : splitChild? row5674Orientation.signs box5674_2_gram75_right 0 0 1 9 (70390025248118) true = box5674_2_gram81_right := by decide +kernel

private def box5674_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram81_left.bind (run row5674Orientation.signs 8 0x74b8b796b4966492b93242917490429021309173769132914091976190317196769391739073906371929321))).map Grid.toRows)
private def box5674_2_gram82_run0 : Option (Grid 12) := box5674_2_gram82_run0Rows.map Grid.ofRows
private theorem box5674_2_gram82_run0_eq : (box5674_2_gram81_left.bind (run row5674Orientation.signs 8 0x74b8b796b4966492b93242917490429021309173769132914091976190317196769391739073906371929321)) = box5674_2_gram82_run0 := by decide +kernel

private def box5674_2_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram82_run0.bind (run row5674Orientation.signs 8 0x74b8b796b4966492b932429174904290213091737691329140919761))).map Grid.toRows)
private def box5674_2_gram82_run8 : Option (Grid 12) := box5674_2_gram82_run8Rows.map Grid.ofRows
private theorem box5674_2_gram82_run8_eq : (box5674_2_gram82_run0.bind (run row5674Orientation.signs 8 0x74b8b796b4966492b932429174904290213091737691329140919761)) = box5674_2_gram82_run8 := by decide +kernel

private def box5674_2_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram82_run8.bind (run row5674Orientation.signs 6 0x74b8b796b4966492b9324291))).map Grid.toRows)
private def box5674_2_gram82_run16 : Option (Grid 12) := box5674_2_gram82_run16Rows.map Grid.ofRows
private theorem box5674_2_gram82_run16_eq : (box5674_2_gram82_run8.bind (run row5674Orientation.signs 6 0x74b8b796b4966492b9324291)) = box5674_2_gram82_run16 := by decide +kernel

private theorem box5674_2_gram82_run : box5674_2_gram81_left.bind (run row5674Orientation.signs 22 0x74b8b796b4966492b93242917490429021309173769132914091976190317196769391739073906371929321) = box5674_2_gram82_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x74b8b796b4966492b93242917490429021309173769132914091976190317196769391739073906371929321 box5674_2_gram82_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x74b8b796b4966492b932429174904290213091737691329140919761 box5674_2_gram82_run8_eq (box5674_2_gram82_run16_eq))

def box5674_2_gram82 : Tree 12 := .close 22 0x74b8b796b4966492b93242917490429021309173769132914091976190317196769391739073906371929321
private theorem box5674_2_gram82_checked : box5674_2_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram82_run (by decide +kernel)

private def box5674_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram81_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_2_gram83_run0 : Option (Grid 12) := box5674_2_gram83_run0Rows.map Grid.ofRows
private theorem box5674_2_gram83_run0_eq : (box5674_2_gram81_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_2_gram83_run0 := by decide +kernel

private theorem box5674_2_gram83_run : box5674_2_gram81_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_2_gram83_run0 :=
  box5674_2_gram83_run0_eq

private def box5674_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram83_run0 0 0 3 9 (-100285089016884) false).map Grid.toRows)
private def box5674_2_gram83_left : Option (Grid 12) := box5674_2_gram83_leftRows.map Grid.ofRows
private theorem box5674_2_gram83_left_eq : splitChild? row5674Orientation.signs box5674_2_gram83_run0 0 0 3 9 (-100285089016884) false = box5674_2_gram83_left := by decide +kernel

private def box5674_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram83_run0 0 0 3 9 (-100285089016884) true).map Grid.toRows)
private def box5674_2_gram83_right : Option (Grid 12) := box5674_2_gram83_rightRows.map Grid.ofRows
private theorem box5674_2_gram83_right_eq : splitChild? row5674Orientation.signs box5674_2_gram83_run0 0 0 3 9 (-100285089016884) true = box5674_2_gram83_right := by decide +kernel

private def box5674_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram83_left.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b430b162b062b9324091b396b2939063b9324391))).map Grid.toRows)
private def box5674_2_gram84_run0 : Option (Grid 12) := box5674_2_gram84_run0Rows.map Grid.ofRows
private theorem box5674_2_gram84_run0_eq : (box5674_2_gram83_left.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b430b162b062b9324091b396b2939063b9324391)) = box5674_2_gram84_run0 := by decide +kernel

private def box5674_2_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram84_run0.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b430b162))).map Grid.toRows)
private def box5674_2_gram84_run8 : Option (Grid 12) := box5674_2_gram84_run8Rows.map Grid.ofRows
private theorem box5674_2_gram84_run8_eq : (box5674_2_gram84_run0.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b430b162)) = box5674_2_gram84_run8 := by decide +kernel

private theorem box5674_2_gram84_run : box5674_2_gram83_left.bind (run row5674Orientation.signs 16 0x62b1b2612130321021b6b194b430b162b062b9324091b396b2939063b9324391) = box5674_2_gram84_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x62b1b2612130321021b6b194b430b162b062b9324091b396b2939063b9324391 box5674_2_gram84_run0_eq (box5674_2_gram84_run8_eq)

def box5674_2_gram84 : Tree 12 := .close 16 0x62b1b2612130321021b6b194b430b162b062b9324091b396b2939063b9324391
private theorem box5674_2_gram84_checked : box5674_2_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram83_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram84_run (by decide +kernel)

private def box5674_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram83_right.bind (run row5674Orientation.signs 8 0xb194b1629132b4302130b396b062b93260324391409193213296b29392639063))).map Grid.toRows)
private def box5674_2_gram85_run0 : Option (Grid 12) := box5674_2_gram85_run0Rows.map Grid.ofRows
private theorem box5674_2_gram85_run0_eq : (box5674_2_gram83_right.bind (run row5674Orientation.signs 8 0xb194b1629132b4302130b396b062b93260324391409193213296b29392639063)) = box5674_2_gram85_run0 := by decide +kernel

private def box5674_2_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram85_run0.bind (run row5674Orientation.signs 8 0xb194b1629132b4302130b396b062b932))).map Grid.toRows)
private def box5674_2_gram85_run8 : Option (Grid 12) := box5674_2_gram85_run8Rows.map Grid.ofRows
private theorem box5674_2_gram85_run8_eq : (box5674_2_gram85_run0.bind (run row5674Orientation.signs 8 0xb194b1629132b4302130b396b062b932)) = box5674_2_gram85_run8 := by decide +kernel

private theorem box5674_2_gram85_run : box5674_2_gram83_right.bind (run row5674Orientation.signs 16 0xb194b1629132b4302130b396b062b93260324391409193213296b29392639063) = box5674_2_gram85_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0xb194b1629132b4302130b396b062b93260324391409193213296b29392639063 box5674_2_gram85_run0_eq (box5674_2_gram85_run8_eq)

def box5674_2_gram85 : Tree 12 := .close 16 0xb194b1629132b4302130b396b062b93260324391409193213296b29392639063
private theorem box5674_2_gram85_checked : box5674_2_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram83_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram85_run (by decide +kernel)

def box5674_2_gram83 : Tree 12 := .split 1 0x9321 3 9 (-100285089016884) box5674_2_gram84 box5674_2_gram85
private theorem box5674_2_gram83_checked : box5674_2_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram81_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram83_run box5674_2_gram83_left_eq box5674_2_gram83_right_eq box5674_2_gram84_checked box5674_2_gram85_checked

def box5674_2_gram81 : Tree 12 := .split 0 0x0 1 9 (70390025248118) box5674_2_gram82 box5674_2_gram83
private theorem box5674_2_gram81_checked : box5674_2_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram75_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram81_run box5674_2_gram81_left_eq box5674_2_gram81_right_eq box5674_2_gram82_checked box5674_2_gram83_checked

def box5674_2_gram75 : Tree 12 := .split 10 0x5320321072a5b293506260322130321021303296 7 9 (-63039195157743) box5674_2_gram76 box5674_2_gram81
private theorem box5674_2_gram75_checked : box5674_2_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram51_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram75_run box5674_2_gram75_left_eq box5674_2_gram75_right_eq box5674_2_gram76_checked box5674_2_gram81_checked

def box5674_2_gram51 : Tree 12 := .split 0 0x0 3 9 (-130351717463337) box5674_2_gram52 box5674_2_gram75
private theorem box5674_2_gram51_checked : box5674_2_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram51_run box5674_2_gram51_left_eq box5674_2_gram51_right_eq box5674_2_gram52_checked box5674_2_gram75_checked

private theorem box5674_2_gram86_run : box5674_2_gram50_right.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram50_right :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram50_right

private def box5674_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram50_right 0 0 3 9 (-100889467144074) false).map Grid.toRows)
private def box5674_2_gram86_left : Option (Grid 12) := box5674_2_gram86_leftRows.map Grid.ofRows
private theorem box5674_2_gram86_left_eq : splitChild? row5674Orientation.signs box5674_2_gram50_right 0 0 3 9 (-100889467144074) false = box5674_2_gram86_left := by decide +kernel

private def box5674_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram50_right 0 0 3 9 (-100889467144074) true).map Grid.toRows)
private def box5674_2_gram86_right : Option (Grid 12) := box5674_2_gram86_rightRows.map Grid.ofRows
private theorem box5674_2_gram86_right_eq : splitChild? row5674Orientation.signs box5674_2_gram50_right 0 0 3 9 (-100889467144074) true = box5674_2_gram86_right := by decide +kernel

private def box5674_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram86_left.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b293932121303210329642919321213032103296932142902130321032964091903193212130321032969173906393212130321032969321213042103296917393219132))).map Grid.toRows)
private def box5674_2_gram87_run0 : Option (Grid 12) := box5674_2_gram87_run0Rows.map Grid.ofRows
private theorem box5674_2_gram87_run0_eq : (box5674_2_gram86_left.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b293932121303210329642919321213032103296932142902130321032964091903193212130321032969173906393212130321032969321213042103296917393219132)) = box5674_2_gram87_run0 := by decide +kernel

private def box5674_2_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_run0.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b2939321213032103296429193212130321032969321429021303210329640919031932121303210329691739063932121303210))).map Grid.toRows)
private def box5674_2_gram87_run8 : Option (Grid 12) := box5674_2_gram87_run8Rows.map Grid.ofRows
private theorem box5674_2_gram87_run8_eq : (box5674_2_gram87_run0.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b2939321213032103296429193212130321032969321429021303210329640919031932121303210329691739063932121303210)) = box5674_2_gram87_run8 := by decide +kernel

private def box5674_2_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_run8.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b29393212130321032964291932121303210329693214290213032103296409190319321))).map Grid.toRows)
private def box5674_2_gram87_run16 : Option (Grid 12) := box5674_2_gram87_run16Rows.map Grid.ofRows
private theorem box5674_2_gram87_run16_eq : (box5674_2_gram87_run8.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b29393212130321032964291932121303210329693214290213032103296409190319321)) = box5674_2_gram87_run16 := by decide +kernel

private def box5674_2_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_run16.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b293932121303210329642919321213032103296))).map Grid.toRows)
private def box5674_2_gram87_run24 : Option (Grid 12) := box5674_2_gram87_run24Rows.map Grid.ofRows
private theorem box5674_2_gram87_run24_eq : (box5674_2_gram87_run16.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b293932121303210329642919321213032103296)) = box5674_2_gram87_run24 := by decide +kernel

private def box5674_2_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_run24.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b2939321))).map Grid.toRows)
private def box5674_2_gram87_run32 : Option (Grid 12) := box5674_2_gram87_run32Rows.map Grid.ofRows
private theorem box5674_2_gram87_run32_eq : (box5674_2_gram87_run24.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b2939321)) = box5674_2_gram87_run32 := by decide +kernel

private def box5674_2_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_run32.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492))).map Grid.toRows)
private def box5674_2_gram87_run40 : Option (Grid 12) := box5674_2_gram87_run40Rows.map Grid.ofRows
private theorem box5674_2_gram87_run40_eq : (box5674_2_gram87_run32.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492)) = box5674_2_gram87_run40 := by decide +kernel

private def box5674_2_gram87_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_run40.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296))).map Grid.toRows)
private def box5674_2_gram87_run48 : Option (Grid 12) := box5674_2_gram87_run48Rows.map Grid.ofRows
private theorem box5674_2_gram87_run48_eq : (box5674_2_gram87_run40.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296)) = box5674_2_gram87_run48 := by decide +kernel

private def box5674_2_gram87_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_run48.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b2914291932121303210))).map Grid.toRows)
private def box5674_2_gram87_run56 : Option (Grid 12) := box5674_2_gram87_run56Rows.map Grid.ofRows
private theorem box5674_2_gram87_run56_eq : (box5674_2_gram87_run48.bind (run row5674Orientation.signs 8 0xb4963296b19491736492b162b932b2914291932121303210)) = box5674_2_gram87_run56 := by decide +kernel

private def box5674_2_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_run56.bind (run row5674Orientation.signs 4 0xb4963296b1949173))).map Grid.toRows)
private def box5674_2_gram87_run64 : Option (Grid 12) := box5674_2_gram87_run64Rows.map Grid.ofRows
private theorem box5674_2_gram87_run64_eq : (box5674_2_gram87_run56.bind (run row5674Orientation.signs 4 0xb4963296b1949173)) = box5674_2_gram87_run64 := by decide +kernel

private theorem box5674_2_gram87_run : box5674_2_gram86_left.bind (run row5674Orientation.signs 68 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b293932121303210329642919321213032103296932142902130321032964091903193212130321032969173906393212130321032969321213042103296917393219132) = box5674_2_gram87_run64 :=
  run_from_eq row5674Orientation.signs 8 60 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b293932121303210329642919321213032103296932142902130321032964091903193212130321032969173906393212130321032969321213042103296917393219132 box5674_2_gram87_run0_eq (run_from_eq row5674Orientation.signs 8 52 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b2939321213032103296429193212130321032969321429021303210329640919031932121303210329691739063932121303210 box5674_2_gram87_run8_eq (run_from_eq row5674Orientation.signs 8 44 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b29393212130321032964291932121303210329693214290213032103296409190319321 box5674_2_gram87_run16_eq (run_from_eq row5674Orientation.signs 8 36 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b293932121303210329642919321213032103296 box5674_2_gram87_run24_eq (run_from_eq row5674Orientation.signs 8 28 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b2939321 box5674_2_gram87_run32_eq (run_from_eq row5674Orientation.signs 8 20 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492 box5674_2_gram87_run40_eq (run_from_eq row5674Orientation.signs 8 12 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296 box5674_2_gram87_run48_eq (run_from_eq row5674Orientation.signs 8 4 0xb4963296b19491736492b162b932b2914291932121303210 box5674_2_gram87_run56_eq (box5674_2_gram87_run64_eq))))))))

private def box5674_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram87_run64 0 0 7 9 (-63039195157743) false).map Grid.toRows)
private def box5674_2_gram87_left : Option (Grid 12) := box5674_2_gram87_leftRows.map Grid.ofRows
private theorem box5674_2_gram87_left_eq : splitChild? row5674Orientation.signs box5674_2_gram87_run64 0 0 7 9 (-63039195157743) false = box5674_2_gram87_left := by decide +kernel

private def box5674_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram87_run64 0 0 7 9 (-63039195157743) true).map Grid.toRows)
private def box5674_2_gram87_right : Option (Grid 12) := box5674_2_gram87_rightRows.map Grid.ofRows
private theorem box5674_2_gram87_right_eq : splitChild? row5674Orientation.signs box5674_2_gram87_run64 0 0 7 9 (-63039195157743) true = box5674_2_gram87_right := by decide +kernel

private def box5674_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_left.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210))).map Grid.toRows)
private def box5674_2_gram88_run0 : Option (Grid 12) := box5674_2_gram88_run0Rows.map Grid.ofRows
private theorem box5674_2_gram88_run0_eq : (box5674_2_gram87_left.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210)) = box5674_2_gram88_run0 := by decide +kernel

private theorem box5674_2_gram88_run : box5674_2_gram87_left.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210) = box5674_2_gram88_run0 :=
  box5674_2_gram88_run0_eq

def box5674_2_gram88 : Tree 12 := .close 6 0x21b6b194b941b92121303210
private theorem box5674_2_gram88_checked : box5674_2_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram87_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram88_run (by decide +kernel)

private def box5674_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram87_right.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210))).map Grid.toRows)
private def box5674_2_gram89_run0 : Option (Grid 12) := box5674_2_gram89_run0Rows.map Grid.ofRows
private theorem box5674_2_gram89_run0_eq : (box5674_2_gram87_right.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210)) = box5674_2_gram89_run0 := by decide +kernel

private theorem box5674_2_gram89_run : box5674_2_gram87_right.bind (run row5674Orientation.signs 6 0x21b6b194b941b92121303210) = box5674_2_gram89_run0 :=
  box5674_2_gram89_run0_eq

def box5674_2_gram89 : Tree 12 := .close 6 0x21b6b194b941b92121303210
private theorem box5674_2_gram89_checked : box5674_2_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram87_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram89_run (by decide +kernel)

def box5674_2_gram87 : Tree 12 := .split 68 0xb4963296b19491736492b162b932b29142919321213032103296b194b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296b293932121303210329642919321213032103296932142902130321032964091903193212130321032969173906393212130321032969321213042103296917393219132 7 9 (-63039195157743) box5674_2_gram88 box5674_2_gram89
private theorem box5674_2_gram87_checked : box5674_2_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram86_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram87_run box5674_2_gram87_left_eq box5674_2_gram87_right_eq box5674_2_gram88_checked box5674_2_gram89_checked

private def box5674_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram86_right.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b29392639063936291626132903260324091926121303210916290629032902121303296))).map Grid.toRows)
private def box5674_2_gram90_run0 : Option (Grid 12) := box5674_2_gram90_run0Rows.map Grid.ofRows
private theorem box5674_2_gram90_run0_eq : (box5674_2_gram86_right.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b29392639063936291626132903260324091926121303210916290629032902121303296)) = box5674_2_gram90_run0 := by decide +kernel

private def box5674_2_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram90_run0.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b293926390639362916261329032603240919261))).map Grid.toRows)
private def box5674_2_gram90_run8 : Option (Grid 12) := box5674_2_gram90_run8Rows.map Grid.ofRows
private theorem box5674_2_gram90_run8_eq : (box5674_2_gram90_run0.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b293926390639362916261329032603240919261)) = box5674_2_gram90_run8 := by decide +kernel

private def box5674_2_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram90_run8.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b2939263))).map Grid.toRows)
private def box5674_2_gram90_run16 : Option (Grid 12) := box5674_2_gram90_run16Rows.map Grid.ofRows
private theorem box5674_2_gram90_run16_eq : (box5674_2_gram90_run8.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b2939263)) = box5674_2_gram90_run16 := by decide +kernel

private def box5674_2_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram90_run16.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b932))).map Grid.toRows)
private def box5674_2_gram90_run24 : Option (Grid 12) := box5674_2_gram90_run24Rows.map Grid.ofRows
private theorem box5674_2_gram90_run24_eq : (box5674_2_gram90_run16.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b932)) = box5674_2_gram90_run24 := by decide +kernel

private def box5674_2_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram90_run24.bind (run row5674Orientation.signs 4 0x94b0b940b4304310))).map Grid.toRows)
private def box5674_2_gram90_run32 : Option (Grid 12) := box5674_2_gram90_run32Rows.map Grid.ofRows
private theorem box5674_2_gram90_run32_eq : (box5674_2_gram90_run24.bind (run row5674Orientation.signs 4 0x94b0b940b4304310)) = box5674_2_gram90_run32 := by decide +kernel

private theorem box5674_2_gram90_run : box5674_2_gram86_right.bind (run row5674Orientation.signs 36 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b29392639063936291626132903260324091926121303210916290629032902121303296) = box5674_2_gram90_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b29392639063936291626132903260324091926121303210916290629032902121303296 box5674_2_gram90_run0_eq (run_from_eq row5674Orientation.signs 8 20 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b293926390639362916261329032603240919261 box5674_2_gram90_run8_eq (run_from_eq row5674Orientation.signs 8 12 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b2939263 box5674_2_gram90_run16_eq (run_from_eq row5674Orientation.signs 8 4 0x94b0b940b430431040b9b496b396906364929362b062b932 box5674_2_gram90_run24_eq (box5674_2_gram90_run32_eq))))

def box5674_2_gram90 : Tree 12 := .close 36 0x94b0b940b430431040b9b496b396906364929362b062b932903260324291409142103210b29392639063936291626132903260324091926121303210916290629032902121303296
private theorem box5674_2_gram90_checked : box5674_2_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram86_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram90_run (by decide +kernel)

def box5674_2_gram86 : Tree 12 := .split 0 0x0 3 9 (-100889467144074) box5674_2_gram87 box5674_2_gram90
private theorem box5674_2_gram86_checked : box5674_2_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram86_run box5674_2_gram86_left_eq box5674_2_gram86_right_eq box5674_2_gram87_checked box5674_2_gram90_checked

def box5674_2_gram50 : Tree 12 := .split 12 0x603232103261723021303210326121303210326121303210 1 9 (104912655279292) box5674_2_gram51 box5674_2_gram86
theorem box5674_2_gram50_checked : box5674_2_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram50_run box5674_2_gram50_left_eq box5674_2_gram50_right_eq box5674_2_gram51_checked box5674_2_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
