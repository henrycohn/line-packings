module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

/-! # Gram checks for row 26365 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram1_right.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_7_gram51_run0 : Option (Grid 12) := box26365_7_gram51_run0Rows.map Grid.ofRows
private theorem box26365_7_gram51_run0_eq : (box26365_7_gram1_right.bind (run row26365Orientation.signs 1 0x8462)) = box26365_7_gram51_run0 := by decide +kernel

private theorem box26365_7_gram51_run : box26365_7_gram1_right.bind (run row26365Orientation.signs 1 0x8462) = box26365_7_gram51_run0 :=
  box26365_7_gram51_run0_eq

private def box26365_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram51_run0 0 0 2 9 (-160344178163677) false).map Grid.toRows)
private def box26365_7_gram51_left : Option (Grid 12) := box26365_7_gram51_leftRows.map Grid.ofRows
private theorem box26365_7_gram51_left_eq : splitChild? row26365Orientation.signs box26365_7_gram51_run0 0 0 2 9 (-160344178163677) false = box26365_7_gram51_left := by decide +kernel

private def box26365_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram51_run0 0 0 2 9 (-160344178163677) true).map Grid.toRows)
private def box26365_7_gram51_right : Option (Grid 12) := box26365_7_gram51_rightRows.map Grid.ofRows
private theorem box26365_7_gram51_right_eq : splitChild? row26365Orientation.signs box26365_7_gram51_run0 0 0 2 9 (-160344178163677) true = box26365_7_gram51_right := by decide +kernel

private theorem box26365_7_gram52_run : box26365_7_gram51_left.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram51_left :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram51_left

private def box26365_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram51_left 0 0 2 4 (-67397020735380) false).map Grid.toRows)
private def box26365_7_gram52_left : Option (Grid 12) := box26365_7_gram52_leftRows.map Grid.ofRows
private theorem box26365_7_gram52_left_eq : splitChild? row26365Orientation.signs box26365_7_gram51_left 0 0 2 4 (-67397020735380) false = box26365_7_gram52_left := by decide +kernel

private def box26365_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram51_left 0 0 2 4 (-67397020735380) true).map Grid.toRows)
private def box26365_7_gram52_right : Option (Grid 12) := box26365_7_gram52_rightRows.map Grid.ofRows
private theorem box26365_7_gram52_right_eq : splitChild? row26365Orientation.signs box26365_7_gram51_left 0 0 2 4 (-67397020735380) true = box26365_7_gram52_right := by decide +kernel

private theorem box26365_7_gram53_run : box26365_7_gram52_left.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram52_left :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram52_left

private def box26365_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram52_left 0 0 2 9 (-183543774278827) false).map Grid.toRows)
private def box26365_7_gram53_left : Option (Grid 12) := box26365_7_gram53_leftRows.map Grid.ofRows
private theorem box26365_7_gram53_left_eq : splitChild? row26365Orientation.signs box26365_7_gram52_left 0 0 2 9 (-183543774278827) false = box26365_7_gram53_left := by decide +kernel

private def box26365_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram52_left 0 0 2 9 (-183543774278827) true).map Grid.toRows)
private def box26365_7_gram53_right : Option (Grid 12) := box26365_7_gram53_rightRows.map Grid.ofRows
private theorem box26365_7_gram53_right_eq : splitChild? row26365Orientation.signs box26365_7_gram52_left 0 0 2 9 (-183543774278827) true = box26365_7_gram53_right := by decide +kernel

private def box26365_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram53_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_7_gram54_run0 : Option (Grid 12) := box26365_7_gram54_run0Rows.map Grid.ofRows
private theorem box26365_7_gram54_run0_eq : (box26365_7_gram53_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_7_gram54_run0 := by decide +kernel

private theorem box26365_7_gram54_run : box26365_7_gram53_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_7_gram54_run0 :=
  box26365_7_gram54_run0_eq

private def box26365_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram54_run0 0 0 2 4 (-88327423421064) false).map Grid.toRows)
private def box26365_7_gram54_left : Option (Grid 12) := box26365_7_gram54_leftRows.map Grid.ofRows
private theorem box26365_7_gram54_left_eq : splitChild? row26365Orientation.signs box26365_7_gram54_run0 0 0 2 4 (-88327423421064) false = box26365_7_gram54_left := by decide +kernel

private def box26365_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram54_run0 0 0 2 4 (-88327423421064) true).map Grid.toRows)
private def box26365_7_gram54_right : Option (Grid 12) := box26365_7_gram54_rightRows.map Grid.ofRows
private theorem box26365_7_gram54_right_eq : splitChild? row26365Orientation.signs box26365_7_gram54_run0 0 0 2 4 (-88327423421064) true = box26365_7_gram54_right := by decide +kernel

private def box26365_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram54_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b542b980b4808420b120b287a1865293b4838143b082324154213280984087408240214087208420b287219480425491806184608740914091309042604290726072a84276427042529380437492))).map Grid.toRows)
private def box26365_7_gram55_run0 : Option (Grid 12) := box26365_7_gram55_run0Rows.map Grid.ofRows
private theorem box26365_7_gram55_run0_eq : (box26365_7_gram54_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b542b980b4808420b120b287a1865293b4838143b082324154213280984087408240214087208420b287219480425491806184608740914091309042604290726072a84276427042529380437492)) = box26365_7_gram55_run0 := by decide +kernel

private def box26365_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram55_run0.bind (run row26365Orientation.signs 12 0x21b8b297b1a5a165b972b542b980b4808420b120b287a186))).map Grid.toRows)
private def box26365_7_gram55_run32 : Option (Grid 12) := box26365_7_gram55_run32Rows.map Grid.ofRows
private theorem box26365_7_gram55_run32_eq : (box26365_7_gram55_run0.bind (run row26365Orientation.signs 12 0x21b8b297b1a5a165b972b542b980b4808420b120b287a186)) = box26365_7_gram55_run32 := by decide +kernel

private theorem box26365_7_gram55_run : box26365_7_gram54_left.bind (run row26365Orientation.signs 44 0x21b8b297b1a5a165b972b542b980b4808420b120b287a1865293b4838143b082324154213280984087408240214087208420b287219480425491806184608740914091309042604290726072a84276427042529380437492) = box26365_7_gram55_run32 :=
  run_from_eq row26365Orientation.signs 32 12 0x21b8b297b1a5a165b972b542b980b4808420b120b287a1865293b4838143b082324154213280984087408240214087208420b287219480425491806184608740914091309042604290726072a84276427042529380437492 box26365_7_gram55_run0_eq (box26365_7_gram55_run32_eq)

def box26365_7_gram55 : Tree 12 := .close 44 0x21b8b297b1a5a165b972b542b980b4808420b120b287a1865293b4838143b082324154213280984087408240214087208420b287219480425491806184608740914091309042604290726072a84276427042529380437492
private theorem box26365_7_gram55_checked : box26365_7_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram55_run (by decide +kernel)

private def box26365_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram54_right.bind (run row26365Orientation.signs 13 0x8042847082708740843087208043749270828462874280427042))).map Grid.toRows)
private def box26365_7_gram56_run0 : Option (Grid 12) := box26365_7_gram56_run0Rows.map Grid.ofRows
private theorem box26365_7_gram56_run0_eq : (box26365_7_gram54_right.bind (run row26365Orientation.signs 13 0x8042847082708740843087208043749270828462874280427042)) = box26365_7_gram56_run0 := by decide +kernel

private theorem box26365_7_gram56_run : box26365_7_gram54_right.bind (run row26365Orientation.signs 13 0x8042847082708740843087208043749270828462874280427042) = box26365_7_gram56_run0 :=
  box26365_7_gram56_run0_eq

def box26365_7_gram56 : Tree 12 := .close 13 0x8042847082708740843087208043749270828462874280427042
private theorem box26365_7_gram56_checked : box26365_7_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram56_run (by decide +kernel)

def box26365_7_gram54 : Tree 12 := .split 1 0x7492 2 4 (-88327423421064) box26365_7_gram55 box26365_7_gram56
private theorem box26365_7_gram54_checked : box26365_7_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram53_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram54_run box26365_7_gram54_left_eq box26365_7_gram54_right_eq box26365_7_gram55_checked box26365_7_gram56_checked

private def box26365_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram53_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_7_gram57_run0 : Option (Grid 12) := box26365_7_gram57_run0Rows.map Grid.ofRows
private theorem box26365_7_gram57_run0_eq : (box26365_7_gram53_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_7_gram57_run0 := by decide +kernel

private theorem box26365_7_gram57_run : box26365_7_gram53_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_7_gram57_run0 :=
  box26365_7_gram57_run0_eq

private def box26365_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram57_run0 0 0 2 4 (-88327423421064) false).map Grid.toRows)
private def box26365_7_gram57_left : Option (Grid 12) := box26365_7_gram57_leftRows.map Grid.ofRows
private theorem box26365_7_gram57_left_eq : splitChild? row26365Orientation.signs box26365_7_gram57_run0 0 0 2 4 (-88327423421064) false = box26365_7_gram57_left := by decide +kernel

private def box26365_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram57_run0 0 0 2 4 (-88327423421064) true).map Grid.toRows)
private def box26365_7_gram57_right : Option (Grid 12) := box26365_7_gram57_rightRows.map Grid.ofRows
private theorem box26365_7_gram57_right_eq : splitChild? row26365Orientation.signs box26365_7_gram57_run0 0 0 2 4 (-88327423421064) true = box26365_7_gram57_right := by decide +kernel

private def box26365_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram57_left.bind (run row26365Orientation.signs 32 0x918585b2b582b53252a1a26185213210b297a186a165529381433241a821b98032809840824021408420804265a180618460216093409140a186a165b0a46194a064b483a842904260429041846091409130a29760749072a74276427042a264659374929642))).map Grid.toRows)
private def box26365_7_gram58_run0 : Option (Grid 12) := box26365_7_gram58_run0Rows.map Grid.ofRows
private theorem box26365_7_gram58_run0_eq : (box26365_7_gram57_left.bind (run row26365Orientation.signs 32 0x918585b2b582b53252a1a26185213210b297a186a165529381433241a821b98032809840824021408420804265a180618460216093409140a186a165b0a46194a064b483a842904260429041846091409130a29760749072a74276427042a264659374929642)) = box26365_7_gram58_run0 := by decide +kernel

private def box26365_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram58_run0.bind (run row26365Orientation.signs 19 0x918585b2b582b53252a1a26185213210b297a186a165529381433241a821b980328098408240))).map Grid.toRows)
private def box26365_7_gram58_run32 : Option (Grid 12) := box26365_7_gram58_run32Rows.map Grid.ofRows
private theorem box26365_7_gram58_run32_eq : (box26365_7_gram58_run0.bind (run row26365Orientation.signs 19 0x918585b2b582b53252a1a26185213210b297a186a165529381433241a821b980328098408240)) = box26365_7_gram58_run32 := by decide +kernel

private theorem box26365_7_gram58_run : box26365_7_gram57_left.bind (run row26365Orientation.signs 51 0x918585b2b582b53252a1a26185213210b297a186a165529381433241a821b98032809840824021408420804265a180618460216093409140a186a165b0a46194a064b483a842904260429041846091409130a29760749072a74276427042a264659374929642) = box26365_7_gram58_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0x918585b2b582b53252a1a26185213210b297a186a165529381433241a821b98032809840824021408420804265a180618460216093409140a186a165b0a46194a064b483a842904260429041846091409130a29760749072a74276427042a264659374929642 box26365_7_gram58_run0_eq (box26365_7_gram58_run32_eq)

def box26365_7_gram58 : Tree 12 := .close 51 0x918585b2b582b53252a1a26185213210b297a186a165529381433241a821b98032809840824021408420804265a180618460216093409140a186a165b0a46194a064b483a842904260429041846091409130a29760749072a74276427042a264659374929642
private theorem box26365_7_gram58_checked : box26365_7_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram58_run (by decide +kernel)

private def box26365_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram57_right.bind (run row26365Orientation.signs 11 0x80428470827087408430872080437492846280427042))).map Grid.toRows)
private def box26365_7_gram59_run0 : Option (Grid 12) := box26365_7_gram59_run0Rows.map Grid.ofRows
private theorem box26365_7_gram59_run0_eq : (box26365_7_gram57_right.bind (run row26365Orientation.signs 11 0x80428470827087408430872080437492846280427042)) = box26365_7_gram59_run0 := by decide +kernel

private theorem box26365_7_gram59_run : box26365_7_gram57_right.bind (run row26365Orientation.signs 11 0x80428470827087408430872080437492846280427042) = box26365_7_gram59_run0 :=
  box26365_7_gram59_run0_eq

def box26365_7_gram59 : Tree 12 := .close 11 0x80428470827087408430872080437492846280427042
private theorem box26365_7_gram59_checked : box26365_7_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram59_run (by decide +kernel)

def box26365_7_gram57 : Tree 12 := .split 1 0x7492 2 4 (-88327423421064) box26365_7_gram58 box26365_7_gram59
private theorem box26365_7_gram57_checked : box26365_7_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram57_run box26365_7_gram57_left_eq box26365_7_gram57_right_eq box26365_7_gram58_checked box26365_7_gram59_checked

def box26365_7_gram53 : Tree 12 := .split 0 0x0 2 9 (-183543774278827) box26365_7_gram54 box26365_7_gram57
private theorem box26365_7_gram53_checked : box26365_7_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram53_run box26365_7_gram53_left_eq box26365_7_gram53_right_eq box26365_7_gram54_checked box26365_7_gram57_checked

private def box26365_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram52_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_7_gram60_run0 : Option (Grid 12) := box26365_7_gram60_run0Rows.map Grid.ofRows
private theorem box26365_7_gram60_run0_eq : (box26365_7_gram52_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_7_gram60_run0 := by decide +kernel

private theorem box26365_7_gram60_run : box26365_7_gram52_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_7_gram60_run0 :=
  box26365_7_gram60_run0_eq

def box26365_7_gram60 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_7_gram60_checked : box26365_7_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram60_run (by decide +kernel)

def box26365_7_gram52 : Tree 12 := .split 0 0x0 2 4 (-67397020735380) box26365_7_gram53 box26365_7_gram60
private theorem box26365_7_gram52_checked : box26365_7_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram52_run box26365_7_gram52_left_eq box26365_7_gram52_right_eq box26365_7_gram53_checked box26365_7_gram60_checked

private theorem box26365_7_gram61_run : box26365_7_gram51_right.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram51_right :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram51_right

private def box26365_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram51_right 0 0 2 4 (-67397020735380) false).map Grid.toRows)
private def box26365_7_gram61_left : Option (Grid 12) := box26365_7_gram61_leftRows.map Grid.ofRows
private theorem box26365_7_gram61_left_eq : splitChild? row26365Orientation.signs box26365_7_gram51_right 0 0 2 4 (-67397020735380) false = box26365_7_gram61_left := by decide +kernel

private def box26365_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram51_right 0 0 2 4 (-67397020735380) true).map Grid.toRows)
private def box26365_7_gram61_right : Option (Grid 12) := box26365_7_gram61_rightRows.map Grid.ofRows
private theorem box26365_7_gram61_right_eq : splitChild? row26365Orientation.signs box26365_7_gram51_right 0 0 2 4 (-67397020735380) true = box26365_7_gram61_right := by decide +kernel

private theorem box26365_7_gram62_run : box26365_7_gram61_left.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram61_left :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram61_left

private def box26365_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram61_left 0 0 2 9 (-137144582048528) false).map Grid.toRows)
private def box26365_7_gram62_left : Option (Grid 12) := box26365_7_gram62_leftRows.map Grid.ofRows
private theorem box26365_7_gram62_left_eq : splitChild? row26365Orientation.signs box26365_7_gram61_left 0 0 2 9 (-137144582048528) false = box26365_7_gram62_left := by decide +kernel

private def box26365_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram61_left 0 0 2 9 (-137144582048528) true).map Grid.toRows)
private def box26365_7_gram62_right : Option (Grid 12) := box26365_7_gram62_rightRows.map Grid.ofRows
private theorem box26365_7_gram62_right_eq : splitChild? row26365Orientation.signs box26365_7_gram61_left 0 0 2 9 (-137144582048528) true = box26365_7_gram62_right := by decide +kernel

private def box26365_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram62_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_7_gram63_run0 : Option (Grid 12) := box26365_7_gram63_run0Rows.map Grid.ofRows
private theorem box26365_7_gram63_run0_eq : (box26365_7_gram62_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_7_gram63_run0 := by decide +kernel

private theorem box26365_7_gram63_run : box26365_7_gram62_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_7_gram63_run0 :=
  box26365_7_gram63_run0_eq

private def box26365_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram63_run0 0 0 2 4 (-88327423421064) false).map Grid.toRows)
private def box26365_7_gram63_left : Option (Grid 12) := box26365_7_gram63_leftRows.map Grid.ofRows
private theorem box26365_7_gram63_left_eq : splitChild? row26365Orientation.signs box26365_7_gram63_run0 0 0 2 4 (-88327423421064) false = box26365_7_gram63_left := by decide +kernel

private def box26365_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram63_run0 0 0 2 4 (-88327423421064) true).map Grid.toRows)
private def box26365_7_gram63_right : Option (Grid 12) := box26365_7_gram63_rightRows.map Grid.ofRows
private theorem box26365_7_gram63_right_eq : splitChild? row26365Orientation.signs box26365_7_gram63_run0 0 0 2 4 (-88327423421064) true = box26365_7_gram63_right := by decide +kernel

private theorem box26365_7_gram64_run : box26365_7_gram63_left.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram63_left :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram63_left

private def box26365_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram63_left 0 0 2 9 (-148744380106103) false).map Grid.toRows)
private def box26365_7_gram64_left : Option (Grid 12) := box26365_7_gram64_leftRows.map Grid.ofRows
private theorem box26365_7_gram64_left_eq : splitChild? row26365Orientation.signs box26365_7_gram63_left 0 0 2 9 (-148744380106103) false = box26365_7_gram64_left := by decide +kernel

private def box26365_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram63_left 0 0 2 9 (-148744380106103) true).map Grid.toRows)
private def box26365_7_gram64_right : Option (Grid 12) := box26365_7_gram64_rightRows.map Grid.ofRows
private theorem box26365_7_gram64_right_eq : splitChild? row26365Orientation.signs box26365_7_gram63_left 0 0 2 9 (-148744380106103) true = box26365_7_gram64_right := by decide +kernel

private def box26365_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram64_left.bind (run row26365Orientation.signs 5 0x94209042907270427492))).map Grid.toRows)
private def box26365_7_gram65_run0 : Option (Grid 12) := box26365_7_gram65_run0Rows.map Grid.ofRows
private theorem box26365_7_gram65_run0_eq : (box26365_7_gram64_left.bind (run row26365Orientation.signs 5 0x94209042907270427492)) = box26365_7_gram65_run0 := by decide +kernel

private theorem box26365_7_gram65_run : box26365_7_gram64_left.bind (run row26365Orientation.signs 5 0x94209042907270427492) = box26365_7_gram65_run0 :=
  box26365_7_gram65_run0_eq

def box26365_7_gram65 : Tree 12 := .close 5 0x94209042907270427492
private theorem box26365_7_gram65_checked : box26365_7_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram65_run (by decide +kernel)

private def box26365_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram64_right.bind (run row26365Orientation.signs 8 0x70929072704270647692749260929642))).map Grid.toRows)
private def box26365_7_gram66_run0 : Option (Grid 12) := box26365_7_gram66_run0Rows.map Grid.ofRows
private theorem box26365_7_gram66_run0_eq : (box26365_7_gram64_right.bind (run row26365Orientation.signs 8 0x70929072704270647692749260929642)) = box26365_7_gram66_run0 := by decide +kernel

private theorem box26365_7_gram66_run : box26365_7_gram64_right.bind (run row26365Orientation.signs 8 0x70929072704270647692749260929642) = box26365_7_gram66_run0 :=
  box26365_7_gram66_run0_eq

def box26365_7_gram66 : Tree 12 := .close 8 0x70929072704270647692749260929642
private theorem box26365_7_gram66_checked : box26365_7_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram66_run (by decide +kernel)

def box26365_7_gram64 : Tree 12 := .split 0 0x0 2 9 (-148744380106103) box26365_7_gram65 box26365_7_gram66
private theorem box26365_7_gram64_checked : box26365_7_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram64_run box26365_7_gram64_left_eq box26365_7_gram64_right_eq box26365_7_gram65_checked box26365_7_gram66_checked

private def box26365_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram63_right.bind (run row26365Orientation.signs 12 0x804284708270874084308720804374927082846280427042))).map Grid.toRows)
private def box26365_7_gram67_run0 : Option (Grid 12) := box26365_7_gram67_run0Rows.map Grid.ofRows
private theorem box26365_7_gram67_run0_eq : (box26365_7_gram63_right.bind (run row26365Orientation.signs 12 0x804284708270874084308720804374927082846280427042)) = box26365_7_gram67_run0 := by decide +kernel

private theorem box26365_7_gram67_run : box26365_7_gram63_right.bind (run row26365Orientation.signs 12 0x804284708270874084308720804374927082846280427042) = box26365_7_gram67_run0 :=
  box26365_7_gram67_run0_eq

def box26365_7_gram67 : Tree 12 := .close 12 0x804284708270874084308720804374927082846280427042
private theorem box26365_7_gram67_checked : box26365_7_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram67_run (by decide +kernel)

def box26365_7_gram63 : Tree 12 := .split 1 0x7492 2 4 (-88327423421064) box26365_7_gram64 box26365_7_gram67
private theorem box26365_7_gram63_checked : box26365_7_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram63_run box26365_7_gram63_left_eq box26365_7_gram63_right_eq box26365_7_gram64_checked box26365_7_gram67_checked

private def box26365_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram62_right.bind (run row26365Orientation.signs 4 0x7492609296429042))).map Grid.toRows)
private def box26365_7_gram68_run0 : Option (Grid 12) := box26365_7_gram68_run0Rows.map Grid.ofRows
private theorem box26365_7_gram68_run0_eq : (box26365_7_gram62_right.bind (run row26365Orientation.signs 4 0x7492609296429042)) = box26365_7_gram68_run0 := by decide +kernel

private theorem box26365_7_gram68_run : box26365_7_gram62_right.bind (run row26365Orientation.signs 4 0x7492609296429042) = box26365_7_gram68_run0 :=
  box26365_7_gram68_run0_eq

private def box26365_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram68_run0 0 0 2 4 (-88327423421064) false).map Grid.toRows)
private def box26365_7_gram68_left : Option (Grid 12) := box26365_7_gram68_leftRows.map Grid.ofRows
private theorem box26365_7_gram68_left_eq : splitChild? row26365Orientation.signs box26365_7_gram68_run0 0 0 2 4 (-88327423421064) false = box26365_7_gram68_left := by decide +kernel

private def box26365_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram68_run0 0 0 2 4 (-88327423421064) true).map Grid.toRows)
private def box26365_7_gram68_right : Option (Grid 12) := box26365_7_gram68_rightRows.map Grid.ofRows
private theorem box26365_7_gram68_right_eq : splitChild? row26365Orientation.signs box26365_7_gram68_run0 0 0 2 4 (-88327423421064) true = box26365_7_gram68_right := by decide +kernel

private def box26365_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram68_left.bind (run row26365Orientation.signs 9 0x724074207096609290727062964276429042))).map Grid.toRows)
private def box26365_7_gram69_run0 : Option (Grid 12) := box26365_7_gram69_run0Rows.map Grid.ofRows
private theorem box26365_7_gram69_run0_eq : (box26365_7_gram68_left.bind (run row26365Orientation.signs 9 0x724074207096609290727062964276429042)) = box26365_7_gram69_run0 := by decide +kernel

private theorem box26365_7_gram69_run : box26365_7_gram68_left.bind (run row26365Orientation.signs 9 0x724074207096609290727062964276429042) = box26365_7_gram69_run0 :=
  box26365_7_gram69_run0_eq

def box26365_7_gram69 : Tree 12 := .close 9 0x724074207096609290727062964276429042
private theorem box26365_7_gram69_checked : box26365_7_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram69_run (by decide +kernel)

private def box26365_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram68_right.bind (run row26365Orientation.signs 4 0x7062764270426042))).map Grid.toRows)
private def box26365_7_gram70_run0 : Option (Grid 12) := box26365_7_gram70_run0Rows.map Grid.ofRows
private theorem box26365_7_gram70_run0_eq : (box26365_7_gram68_right.bind (run row26365Orientation.signs 4 0x7062764270426042)) = box26365_7_gram70_run0 := by decide +kernel

private theorem box26365_7_gram70_run : box26365_7_gram68_right.bind (run row26365Orientation.signs 4 0x7062764270426042) = box26365_7_gram70_run0 :=
  box26365_7_gram70_run0_eq

def box26365_7_gram70 : Tree 12 := .close 4 0x7062764270426042
private theorem box26365_7_gram70_checked : box26365_7_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram70_run (by decide +kernel)

def box26365_7_gram68 : Tree 12 := .split 4 0x7492609296429042 2 4 (-88327423421064) box26365_7_gram69 box26365_7_gram70
private theorem box26365_7_gram68_checked : box26365_7_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram68_run box26365_7_gram68_left_eq box26365_7_gram68_right_eq box26365_7_gram69_checked box26365_7_gram70_checked

def box26365_7_gram62 : Tree 12 := .split 0 0x0 2 9 (-137144582048528) box26365_7_gram63 box26365_7_gram68
private theorem box26365_7_gram62_checked : box26365_7_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram62_run box26365_7_gram62_left_eq box26365_7_gram62_right_eq box26365_7_gram63_checked box26365_7_gram68_checked

private def box26365_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram61_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_7_gram71_run0 : Option (Grid 12) := box26365_7_gram71_run0Rows.map Grid.ofRows
private theorem box26365_7_gram71_run0_eq : (box26365_7_gram61_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_7_gram71_run0 := by decide +kernel

private theorem box26365_7_gram71_run : box26365_7_gram61_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_7_gram71_run0 :=
  box26365_7_gram71_run0_eq

def box26365_7_gram71 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_7_gram71_checked : box26365_7_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram71_run (by decide +kernel)

def box26365_7_gram61 : Tree 12 := .split 0 0x0 2 4 (-67397020735380) box26365_7_gram62 box26365_7_gram71
private theorem box26365_7_gram61_checked : box26365_7_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram61_run box26365_7_gram61_left_eq box26365_7_gram61_right_eq box26365_7_gram62_checked box26365_7_gram71_checked

def box26365_7_gram51 : Tree 12 := .split 1 0x8462 2 9 (-160344178163677) box26365_7_gram52 box26365_7_gram61
theorem box26365_7_gram51_checked : box26365_7_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram51_run box26365_7_gram51_left_eq box26365_7_gram51_right_eq box26365_7_gram52_checked box26365_7_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
