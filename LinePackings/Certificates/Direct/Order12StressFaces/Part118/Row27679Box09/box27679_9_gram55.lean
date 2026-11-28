module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram54_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
private def box27679_9_gram55_run0 : Option (Grid 12) := box27679_9_gram55_run0Rows.map Grid.ofRows
private theorem box27679_9_gram55_run0_eq : (box27679_9_gram54_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_9_gram55_run0 := by decide +kernel

private theorem box27679_9_gram55_run : box27679_9_gram54_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_9_gram55_run0 :=
  box27679_9_gram55_run0_eq

private def box27679_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram55_run0 0 0 1 7 (-118052029485206) false).map Grid.toRows)
private def box27679_9_gram55_left : Option (Grid 12) := box27679_9_gram55_leftRows.map Grid.ofRows
private theorem box27679_9_gram55_left_eq : splitChild? row27679Orientation.signs box27679_9_gram55_run0 0 0 1 7 (-118052029485206) false = box27679_9_gram55_left := by decide +kernel

private def box27679_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram55_run0 0 0 1 7 (-118052029485206) true).map Grid.toRows)
private def box27679_9_gram55_right : Option (Grid 12) := box27679_9_gram55_rightRows.map Grid.ofRows
private theorem box27679_9_gram55_right_eq : splitChild? row27679Orientation.signs box27679_9_gram55_run0 0 0 1 7 (-118052029485206) true = box27679_9_gram55_right := by decide +kernel

private def box27679_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram55_left.bind (run row27679Orientation.signs 8 0xa1725471321021738271974175417341))).map Grid.toRows)
private def box27679_9_gram56_run0 : Option (Grid 12) := box27679_9_gram56_run0Rows.map Grid.ofRows
private theorem box27679_9_gram56_run0_eq : (box27679_9_gram55_left.bind (run row27679Orientation.signs 8 0xa1725471321021738271974175417341)) = box27679_9_gram56_run0 := by decide +kernel

private theorem box27679_9_gram56_run : box27679_9_gram55_left.bind (run row27679Orientation.signs 8 0xa1725471321021738271974175417341) = box27679_9_gram56_run0 :=
  box27679_9_gram56_run0_eq

private def box27679_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram56_run0 0 0 3 4 (136913151867086) false).map Grid.toRows)
private def box27679_9_gram56_left : Option (Grid 12) := box27679_9_gram56_leftRows.map Grid.ofRows
private theorem box27679_9_gram56_left_eq : splitChild? row27679Orientation.signs box27679_9_gram56_run0 0 0 3 4 (136913151867086) false = box27679_9_gram56_left := by decide +kernel

private def box27679_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram56_run0 0 0 3 4 (136913151867086) true).map Grid.toRows)
private def box27679_9_gram56_right : Option (Grid 12) := box27679_9_gram56_rightRows.map Grid.ofRows
private theorem box27679_9_gram56_right_eq : splitChild? row27679Orientation.signs box27679_9_gram56_run0 0 0 3 4 (136913151867086) true = box27679_9_gram56_right := by decide +kernel

private def box27679_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram56_left.bind (run row27679Orientation.signs 22 0xa38773a5a37575a3a8212130321053a7a387a354a4715471a8212130a397a175756332717541734153415431))).map Grid.toRows)
private def box27679_9_gram57_run0 : Option (Grid 12) := box27679_9_gram57_run0Rows.map Grid.ofRows
private theorem box27679_9_gram57_run0_eq : (box27679_9_gram56_left.bind (run row27679Orientation.signs 22 0xa38773a5a37575a3a8212130321053a7a387a354a4715471a8212130a397a175756332717541734153415431)) = box27679_9_gram57_run0 := by decide +kernel

private theorem box27679_9_gram57_run : box27679_9_gram56_left.bind (run row27679Orientation.signs 22 0xa38773a5a37575a3a8212130321053a7a387a354a4715471a8212130a397a175756332717541734153415431) = box27679_9_gram57_run0 :=
  box27679_9_gram57_run0_eq

def box27679_9_gram57 : Tree 12 := .close 22 0xa38773a5a37575a3a8212130321053a7a387a354a4715471a8212130a397a175756332717541734153415431
private theorem box27679_9_gram57_checked : box27679_9_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram57_run (by decide +kernel)

private def box27679_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram56_right.bind (run row27679Orientation.signs 32 0x85a7a387a37575a354715341a821a387a375a17575a3a354a47154715341a82121303210a17575a3a387a354a471547153415041a82121303210a17575bab543a172547153412130321075baa397b793b193b543547197402130b3847563914390433271734170414031))).map Grid.toRows)
private def box27679_9_gram58_run0 : Option (Grid 12) := box27679_9_gram58_run0Rows.map Grid.ofRows
private theorem box27679_9_gram58_run0_eq : (box27679_9_gram56_right.bind (run row27679Orientation.signs 32 0x85a7a387a37575a354715341a821a387a375a17575a3a354a47154715341a82121303210a17575a3a387a354a471547153415041a82121303210a17575bab543a172547153412130321075baa397b793b193b543547197402130b3847563914390433271734170414031)) = box27679_9_gram58_run0 := by decide +kernel

private def box27679_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram58_run0.bind (run row27679Orientation.signs 21 0x85a7a387a37575a354715341a821a387a375a17575a3a354a47154715341a82121303210a17575a3a387))).map Grid.toRows)
private def box27679_9_gram58_run32 : Option (Grid 12) := box27679_9_gram58_run32Rows.map Grid.ofRows
private theorem box27679_9_gram58_run32_eq : (box27679_9_gram58_run0.bind (run row27679Orientation.signs 21 0x85a7a387a37575a354715341a821a387a375a17575a3a354a47154715341a82121303210a17575a3a387)) = box27679_9_gram58_run32 := by decide +kernel

private theorem box27679_9_gram58_run : box27679_9_gram56_right.bind (run row27679Orientation.signs 53 0x85a7a387a37575a354715341a821a387a375a17575a3a354a47154715341a82121303210a17575a3a387a354a471547153415041a82121303210a17575bab543a172547153412130321075baa397b793b193b543547197402130b3847563914390433271734170414031) = box27679_9_gram58_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x85a7a387a37575a354715341a821a387a375a17575a3a354a47154715341a82121303210a17575a3a387a354a471547153415041a82121303210a17575bab543a172547153412130321075baa397b793b193b543547197402130b3847563914390433271734170414031 box27679_9_gram58_run0_eq (box27679_9_gram58_run32_eq)

private def box27679_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram58_run32 0 0 1 7 (-127525491747535) false).map Grid.toRows)
private def box27679_9_gram58_left : Option (Grid 12) := box27679_9_gram58_leftRows.map Grid.ofRows
private theorem box27679_9_gram58_left_eq : splitChild? row27679Orientation.signs box27679_9_gram58_run32 0 0 1 7 (-127525491747535) false = box27679_9_gram58_left := by decide +kernel

private def box27679_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram58_run32 0 0 1 7 (-127525491747535) true).map Grid.toRows)
private def box27679_9_gram58_right : Option (Grid 12) := box27679_9_gram58_rightRows.map Grid.ofRows
private theorem box27679_9_gram58_right_eq : splitChild? row27679Orientation.signs box27679_9_gram58_run32 0 0 1 7 (-127525491747535) true = box27679_9_gram58_right := by decide +kernel

private def box27679_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram58_left.bind (run row27679Orientation.signs 27 0xa9b292b1b2a1b291b281a9719271974021303210b1a7b287b7a5a17575a3b793a9732173b543a1725471327170517541734153417041))).map Grid.toRows)
private def box27679_9_gram59_run0 : Option (Grid 12) := box27679_9_gram59_run0Rows.map Grid.ofRows
private theorem box27679_9_gram59_run0_eq : (box27679_9_gram58_left.bind (run row27679Orientation.signs 27 0xa9b292b1b2a1b291b281a9719271974021303210b1a7b287b7a5a17575a3b793a9732173b543a1725471327170517541734153417041)) = box27679_9_gram59_run0 := by decide +kernel

private theorem box27679_9_gram59_run : box27679_9_gram58_left.bind (run row27679Orientation.signs 27 0xa9b292b1b2a1b291b281a9719271974021303210b1a7b287b7a5a17575a3b793a9732173b543a1725471327170517541734153417041) = box27679_9_gram59_run0 :=
  box27679_9_gram59_run0_eq

def box27679_9_gram59 : Tree 12 := .close 27 0xa9b292b1b2a1b291b281a9719271974021303210b1a7b287b7a5a17575a3b793a9732173b543a1725471327170517541734153417041
private theorem box27679_9_gram59_checked : box27679_9_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram59_run (by decide +kernel)

private def box27679_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram58_right.bind (run row27679Orientation.signs 9 0x73a553a7a387a375a85475a3a47154717341))).map Grid.toRows)
private def box27679_9_gram60_run0 : Option (Grid 12) := box27679_9_gram60_run0Rows.map Grid.ofRows
private theorem box27679_9_gram60_run0_eq : (box27679_9_gram58_right.bind (run row27679Orientation.signs 9 0x73a553a7a387a375a85475a3a47154717341)) = box27679_9_gram60_run0 := by decide +kernel

private theorem box27679_9_gram60_run : box27679_9_gram58_right.bind (run row27679Orientation.signs 9 0x73a553a7a387a375a85475a3a47154717341) = box27679_9_gram60_run0 :=
  box27679_9_gram60_run0_eq

def box27679_9_gram60 : Tree 12 := .close 9 0x73a553a7a387a375a85475a3a47154717341
private theorem box27679_9_gram60_checked : box27679_9_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram60_run (by decide +kernel)

def box27679_9_gram58 : Tree 12 := .split 53 0x85a7a387a37575a354715341a821a387a375a17575a3a354a47154715341a82121303210a17575a3a387a354a471547153415041a82121303210a17575bab543a172547153412130321075baa397b793b193b543547197402130b3847563914390433271734170414031 1 7 (-127525491747535) box27679_9_gram59 box27679_9_gram60
private theorem box27679_9_gram58_checked : box27679_9_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram58_run box27679_9_gram58_left_eq box27679_9_gram58_right_eq box27679_9_gram59_checked box27679_9_gram60_checked

def box27679_9_gram56 : Tree 12 := .split 8 0xa1725471321021738271974175417341 3 4 (136913151867086) box27679_9_gram57 box27679_9_gram58
private theorem box27679_9_gram56_checked : box27679_9_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram56_run box27679_9_gram56_left_eq box27679_9_gram56_right_eq box27679_9_gram57_checked box27679_9_gram58_checked

private theorem box27679_9_gram61_run : box27679_9_gram55_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram55_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram55_right

private def box27679_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram55_right 0 0 3 4 (136913151867086) false).map Grid.toRows)
private def box27679_9_gram61_left : Option (Grid 12) := box27679_9_gram61_leftRows.map Grid.ofRows
private theorem box27679_9_gram61_left_eq : splitChild? row27679Orientation.signs box27679_9_gram55_right 0 0 3 4 (136913151867086) false = box27679_9_gram61_left := by decide +kernel

private def box27679_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram55_right 0 0 3 4 (136913151867086) true).map Grid.toRows)
private def box27679_9_gram61_right : Option (Grid 12) := box27679_9_gram61_rightRows.map Grid.ofRows
private theorem box27679_9_gram61_right_eq : splitChild? row27679Orientation.signs box27679_9_gram55_right 0 0 3 4 (136913151867086) true = box27679_9_gram61_right := by decide +kernel

private def box27679_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram61_left.bind (run row27679Orientation.signs 22 0xa38753413210a897a39754719741984021303210217380737563914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_9_gram62_run0 : Option (Grid 12) := box27679_9_gram62_run0Rows.map Grid.ofRows
private theorem box27679_9_gram62_run0_eq : (box27679_9_gram61_left.bind (run row27679Orientation.signs 22 0xa38753413210a897a39754719741984021303210217380737563914390438043327175417341704154314031)) = box27679_9_gram62_run0 := by decide +kernel

private theorem box27679_9_gram62_run : box27679_9_gram61_left.bind (run row27679Orientation.signs 22 0xa38753413210a897a39754719741984021303210217380737563914390438043327175417341704154314031) = box27679_9_gram62_run0 :=
  box27679_9_gram62_run0_eq

private def box27679_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram62_run0 0 0 1 7 (-108578567222877) false).map Grid.toRows)
private def box27679_9_gram62_left : Option (Grid 12) := box27679_9_gram62_leftRows.map Grid.ofRows
private theorem box27679_9_gram62_left_eq : splitChild? row27679Orientation.signs box27679_9_gram62_run0 0 0 1 7 (-108578567222877) false = box27679_9_gram62_left := by decide +kernel

private def box27679_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram62_run0 0 0 1 7 (-108578567222877) true).map Grid.toRows)
private def box27679_9_gram62_right : Option (Grid 12) := box27679_9_gram62_rightRows.map Grid.ofRows
private theorem box27679_9_gram62_right_eq : splitChild? row27679Orientation.signs box27679_9_gram62_run0 0 0 1 7 (-108578567222877) true = box27679_9_gram62_right := by decide +kernel

private def box27679_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram62_left.bind (run row27679Orientation.signs 30 0x75a3a351a32153a7a387a175a174a35475a3a453a47154715341a82121303210a397a387a175a473827321737563a132547182713271974175417341))).map Grid.toRows)
private def box27679_9_gram63_run0 : Option (Grid 12) := box27679_9_gram63_run0Rows.map Grid.ofRows
private theorem box27679_9_gram63_run0_eq : (box27679_9_gram62_left.bind (run row27679Orientation.signs 30 0x75a3a351a32153a7a387a175a174a35475a3a453a47154715341a82121303210a397a387a175a473827321737563a132547182713271974175417341)) = box27679_9_gram63_run0 := by decide +kernel

private theorem box27679_9_gram63_run : box27679_9_gram62_left.bind (run row27679Orientation.signs 30 0x75a3a351a32153a7a387a175a174a35475a3a453a47154715341a82121303210a397a387a175a473827321737563a132547182713271974175417341) = box27679_9_gram63_run0 :=
  box27679_9_gram63_run0_eq

def box27679_9_gram63 : Tree 12 := .close 30 0x75a3a351a32153a7a387a175a174a35475a3a453a47154715341a82121303210a397a387a175a473827321737563a132547182713271974175417341
private theorem box27679_9_gram63_checked : box27679_9_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram62_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram63_run (by decide +kernel)

private def box27679_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram62_right.bind (run row27679Orientation.signs 32 0x75a3a35153a7a387a187a375a175a174a854a35475a38173a4538571a47184715471a321a17575a381939840213085a7a897a397a387807375633271974173417041))).map Grid.toRows)
private def box27679_9_gram64_run0 : Option (Grid 12) := box27679_9_gram64_run0Rows.map Grid.ofRows
private theorem box27679_9_gram64_run0_eq : (box27679_9_gram62_right.bind (run row27679Orientation.signs 32 0x75a3a35153a7a387a187a375a175a174a854a35475a38173a4538571a47184715471a321a17575a381939840213085a7a897a397a387807375633271974173417041)) = box27679_9_gram64_run0 := by decide +kernel

private def box27679_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram64_run0.bind (run row27679Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27679_9_gram64_run32 : Option (Grid 12) := box27679_9_gram64_run32Rows.map Grid.ofRows
private theorem box27679_9_gram64_run32_eq : (box27679_9_gram64_run0.bind (run row27679Orientation.signs 1 0x75a3)) = box27679_9_gram64_run32 := by decide +kernel

private theorem box27679_9_gram64_run : box27679_9_gram62_right.bind (run row27679Orientation.signs 33 0x75a3a35153a7a387a187a375a175a174a854a35475a38173a4538571a47184715471a321a17575a381939840213085a7a897a397a387807375633271974173417041) = box27679_9_gram64_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x75a3a35153a7a387a187a375a175a174a854a35475a38173a4538571a47184715471a321a17575a381939840213085a7a897a397a387807375633271974173417041 box27679_9_gram64_run0_eq (box27679_9_gram64_run32_eq)

def box27679_9_gram64 : Tree 12 := .close 33 0x75a3a35153a7a387a187a375a175a174a854a35475a38173a4538571a47184715471a321a17575a381939840213085a7a897a397a387807375633271974173417041
private theorem box27679_9_gram64_checked : box27679_9_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram64_run (by decide +kernel)

def box27679_9_gram62 : Tree 12 := .split 22 0xa38753413210a897a39754719741984021303210217380737563914390438043327175417341704154314031 1 7 (-108578567222877) box27679_9_gram63 box27679_9_gram64
private theorem box27679_9_gram62_checked : box27679_9_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram62_run box27679_9_gram62_left_eq box27679_9_gram62_right_eq box27679_9_gram63_checked box27679_9_gram64_checked

private def box27679_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram61_right.bind (run row27679Orientation.signs 7 0x7091974091439043804370414031))).map Grid.toRows)
private def box27679_9_gram65_run0 : Option (Grid 12) := box27679_9_gram65_run0Rows.map Grid.ofRows
private theorem box27679_9_gram65_run0_eq : (box27679_9_gram61_right.bind (run row27679Orientation.signs 7 0x7091974091439043804370414031)) = box27679_9_gram65_run0 := by decide +kernel

private theorem box27679_9_gram65_run : box27679_9_gram61_right.bind (run row27679Orientation.signs 7 0x7091974091439043804370414031) = box27679_9_gram65_run0 :=
  box27679_9_gram65_run0_eq

private def box27679_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram65_run0 0 0 1 7 (-108578567222877) false).map Grid.toRows)
private def box27679_9_gram65_left : Option (Grid 12) := box27679_9_gram65_leftRows.map Grid.ofRows
private theorem box27679_9_gram65_left_eq : splitChild? row27679Orientation.signs box27679_9_gram65_run0 0 0 1 7 (-108578567222877) false = box27679_9_gram65_left := by decide +kernel

private def box27679_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram65_run0 0 0 1 7 (-108578567222877) true).map Grid.toRows)
private def box27679_9_gram65_right : Option (Grid 12) := box27679_9_gram65_rightRows.map Grid.ofRows
private theorem box27679_9_gram65_right_eq : splitChild? row27679Orientation.signs box27679_9_gram65_run0 0 0 1 7 (-108578567222877) true = box27679_9_gram65_right := by decide +kernel

private def box27679_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram65_left.bind (run row27679Orientation.signs 32 0x53a7a38773a5a375a85475a385a753a7a387a375a854a35475a3a453a4715471a321854085a7a17575a3a1325341504121303210a38721303210a897a3975471984097402130807375633271754173417041))).map Grid.toRows)
private def box27679_9_gram66_run0 : Option (Grid 12) := box27679_9_gram66_run0Rows.map Grid.ofRows
private theorem box27679_9_gram66_run0_eq : (box27679_9_gram65_left.bind (run row27679Orientation.signs 32 0x53a7a38773a5a375a85475a385a753a7a387a375a854a35475a3a453a4715471a321854085a7a17575a3a1325341504121303210a38721303210a897a3975471984097402130807375633271754173417041)) = box27679_9_gram66_run0 := by decide +kernel

private def box27679_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram66_run0.bind (run row27679Orientation.signs 9 0x53a7a38773a5a375a85475a385a753a7a387))).map Grid.toRows)
private def box27679_9_gram66_run32 : Option (Grid 12) := box27679_9_gram66_run32Rows.map Grid.ofRows
private theorem box27679_9_gram66_run32_eq : (box27679_9_gram66_run0.bind (run row27679Orientation.signs 9 0x53a7a38773a5a375a85475a385a753a7a387)) = box27679_9_gram66_run32 := by decide +kernel

private theorem box27679_9_gram66_run : box27679_9_gram65_left.bind (run row27679Orientation.signs 41 0x53a7a38773a5a375a85475a385a753a7a387a375a854a35475a3a453a4715471a321854085a7a17575a3a1325341504121303210a38721303210a897a3975471984097402130807375633271754173417041) = box27679_9_gram66_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x53a7a38773a5a375a85475a385a753a7a387a375a854a35475a3a453a4715471a321854085a7a17575a3a1325341504121303210a38721303210a897a3975471984097402130807375633271754173417041 box27679_9_gram66_run0_eq (box27679_9_gram66_run32_eq)

def box27679_9_gram66 : Tree 12 := .close 41 0x53a7a38773a5a375a85475a385a753a7a387a375a854a35475a3a453a4715471a321854085a7a17575a3a1325341504121303210a38721303210a897a3975471984097402130807375633271754173417041
private theorem box27679_9_gram66_checked : box27679_9_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram66_run (by decide +kernel)

private def box27679_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram65_right.bind (run row27679Orientation.signs 18 0x5341547175a35341547175a35041a387a897a39754719840974080737563974173417041))).map Grid.toRows)
private def box27679_9_gram67_run0 : Option (Grid 12) := box27679_9_gram67_run0Rows.map Grid.ofRows
private theorem box27679_9_gram67_run0_eq : (box27679_9_gram65_right.bind (run row27679Orientation.signs 18 0x5341547175a35341547175a35041a387a897a39754719840974080737563974173417041)) = box27679_9_gram67_run0 := by decide +kernel

private theorem box27679_9_gram67_run : box27679_9_gram65_right.bind (run row27679Orientation.signs 18 0x5341547175a35341547175a35041a387a897a39754719840974080737563974173417041) = box27679_9_gram67_run0 :=
  box27679_9_gram67_run0_eq

private def box27679_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram67_run0 0 0 3 4 (141878448725293) false).map Grid.toRows)
private def box27679_9_gram67_left : Option (Grid 12) := box27679_9_gram67_leftRows.map Grid.ofRows
private theorem box27679_9_gram67_left_eq : splitChild? row27679Orientation.signs box27679_9_gram67_run0 0 0 3 4 (141878448725293) false = box27679_9_gram67_left := by decide +kernel

private def box27679_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram67_run0 0 0 3 4 (141878448725293) true).map Grid.toRows)
private def box27679_9_gram67_right : Option (Grid 12) := box27679_9_gram67_rightRows.map Grid.ofRows
private theorem box27679_9_gram67_right_eq : splitChild? row27679Orientation.signs box27679_9_gram67_run0 0 0 3 4 (141878448725293) true = box27679_9_gram67_right := by decide +kernel

private def box27679_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram67_left.bind (run row27679Orientation.signs 20 0x73a553a7a387a854a35475a38571a47184715471a387a175a8b4a17475a38173a453754173415431))).map Grid.toRows)
private def box27679_9_gram68_run0 : Option (Grid 12) := box27679_9_gram68_run0Rows.map Grid.ofRows
private theorem box27679_9_gram68_run0_eq : (box27679_9_gram67_left.bind (run row27679Orientation.signs 20 0x73a553a7a387a854a35475a38571a47184715471a387a175a8b4a17475a38173a453754173415431)) = box27679_9_gram68_run0 := by decide +kernel

private theorem box27679_9_gram68_run : box27679_9_gram67_left.bind (run row27679Orientation.signs 20 0x73a553a7a387a854a35475a38571a47184715471a387a175a8b4a17475a38173a453754173415431) = box27679_9_gram68_run0 :=
  box27679_9_gram68_run0_eq

def box27679_9_gram68 : Tree 12 := .close 20 0x73a553a7a387a854a35475a38571a47184715471a387a175a8b4a17475a38173a453754173415431
private theorem box27679_9_gram68_checked : box27679_9_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram68_run (by decide +kernel)

private def box27679_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram67_right.bind (run row27679Orientation.signs 32 0xa8b9a975a87575a38573a8719571a3715341a9b085a7a387a187a087a895a095a175b08475a395718571847154715341a9b0b490a397a387a087a895a095b08475a38193a9739873987195718571847154719741b49085a7a897a397a097a387b08475a3b083817380739843914390438043734170415031403198408430))).map Grid.toRows)
private def box27679_9_gram69_run0 : Option (Grid 12) := box27679_9_gram69_run0Rows.map Grid.ofRows
private theorem box27679_9_gram69_run0_eq : (box27679_9_gram67_right.bind (run row27679Orientation.signs 32 0xa8b9a975a87575a38573a8719571a3715341a9b085a7a387a187a087a895a095a175b08475a395718571847154715341a9b0b490a397a387a087a895a095b08475a38193a9739873987195718571847154719741b49085a7a897a397a097a387b08475a3b083817380739843914390438043734170415031403198408430)) = box27679_9_gram69_run0 := by decide +kernel

private def box27679_9_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram69_run0.bind (run row27679Orientation.signs 31 0xa8b9a975a87575a38573a8719571a3715341a9b085a7a387a187a087a895a095a175b08475a395718571847154715341a9b0b490a397a387a087a895a095))).map Grid.toRows)
private def box27679_9_gram69_run32 : Option (Grid 12) := box27679_9_gram69_run32Rows.map Grid.ofRows
private theorem box27679_9_gram69_run32_eq : (box27679_9_gram69_run0.bind (run row27679Orientation.signs 31 0xa8b9a975a87575a38573a8719571a3715341a9b085a7a387a187a087a895a095a175b08475a395718571847154715341a9b0b490a397a387a087a895a095)) = box27679_9_gram69_run32 := by decide +kernel

private theorem box27679_9_gram69_run : box27679_9_gram67_right.bind (run row27679Orientation.signs 63 0xa8b9a975a87575a38573a8719571a3715341a9b085a7a387a187a087a895a095a175b08475a395718571847154715341a9b0b490a397a387a087a895a095b08475a38193a9739873987195718571847154719741b49085a7a897a397a097a387b08475a3b083817380739843914390438043734170415031403198408430) = box27679_9_gram69_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0xa8b9a975a87575a38573a8719571a3715341a9b085a7a387a187a087a895a095a175b08475a395718571847154715341a9b0b490a397a387a087a895a095b08475a38193a9739873987195718571847154719741b49085a7a897a397a097a387b08475a3b083817380739843914390438043734170415031403198408430 box27679_9_gram69_run0_eq (box27679_9_gram69_run32_eq)

def box27679_9_gram69 : Tree 12 := .close 63 0xa8b9a975a87575a38573a8719571a3715341a9b085a7a387a187a087a895a095a175b08475a395718571847154715341a9b0b490a397a387a087a895a095b08475a38193a9739873987195718571847154719741b49085a7a897a397a097a387b08475a3b083817380739843914390438043734170415031403198408430
private theorem box27679_9_gram69_checked : box27679_9_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram69_run (by decide +kernel)

def box27679_9_gram67 : Tree 12 := .split 18 0x5341547175a35341547175a35041a387a897a39754719840974080737563974173417041 3 4 (141878448725293) box27679_9_gram68 box27679_9_gram69
private theorem box27679_9_gram67_checked : box27679_9_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram67_run box27679_9_gram67_left_eq box27679_9_gram67_right_eq box27679_9_gram68_checked box27679_9_gram69_checked

def box27679_9_gram65 : Tree 12 := .split 7 0x7091974091439043804370414031 1 7 (-108578567222877) box27679_9_gram66 box27679_9_gram67
private theorem box27679_9_gram65_checked : box27679_9_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram61_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram65_run box27679_9_gram65_left_eq box27679_9_gram65_right_eq box27679_9_gram66_checked box27679_9_gram67_checked

def box27679_9_gram61 : Tree 12 := .split 0 0x0 3 4 (136913151867086) box27679_9_gram62 box27679_9_gram65
private theorem box27679_9_gram61_checked : box27679_9_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram61_run box27679_9_gram61_left_eq box27679_9_gram61_right_eq box27679_9_gram62_checked box27679_9_gram65_checked

def box27679_9_gram55 : Tree 12 := .split 2 0x75415431 1 7 (-118052029485206) box27679_9_gram56 box27679_9_gram61
theorem box27679_9_gram55_checked : box27679_9_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram55_run box27679_9_gram55_left_eq box27679_9_gram55_right_eq box27679_9_gram56_checked box27679_9_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
