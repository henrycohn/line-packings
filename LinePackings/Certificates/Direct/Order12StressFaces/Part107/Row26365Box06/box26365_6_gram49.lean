module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds

/-! # Gram checks for row 26365 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram1_right.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_6_gram49_run0 : Option (Grid 12) := box26365_6_gram49_run0Rows.map Grid.ofRows
private theorem box26365_6_gram49_run0_eq : (box26365_6_gram1_right.bind (run row26365Orientation.signs 1 0x8462)) = box26365_6_gram49_run0 := by decide +kernel

private theorem box26365_6_gram49_run : box26365_6_gram1_right.bind (run row26365Orientation.signs 1 0x8462) = box26365_6_gram49_run0 :=
  box26365_6_gram49_run0_eq

private def box26365_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram49_run0 0 0 2 9 (-159796477886777) false).map Grid.toRows)
private def box26365_6_gram49_left : Option (Grid 12) := box26365_6_gram49_leftRows.map Grid.ofRows
private theorem box26365_6_gram49_left_eq : splitChild? row26365Orientation.signs box26365_6_gram49_run0 0 0 2 9 (-159796477886777) false = box26365_6_gram49_left := by decide +kernel

private def box26365_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram49_run0 0 0 2 9 (-159796477886777) true).map Grid.toRows)
private def box26365_6_gram49_right : Option (Grid 12) := box26365_6_gram49_rightRows.map Grid.ofRows
private theorem box26365_6_gram49_right_eq : splitChild? row26365Orientation.signs box26365_6_gram49_run0 0 0 2 9 (-159796477886777) true = box26365_6_gram49_right := by decide +kernel

private theorem box26365_6_gram50_run : box26365_6_gram49_left.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram49_left :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram49_left

private def box26365_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram49_left 0 0 2 4 (-67062017012946) false).map Grid.toRows)
private def box26365_6_gram50_left : Option (Grid 12) := box26365_6_gram50_leftRows.map Grid.ofRows
private theorem box26365_6_gram50_left_eq : splitChild? row26365Orientation.signs box26365_6_gram49_left 0 0 2 4 (-67062017012946) false = box26365_6_gram50_left := by decide +kernel

private def box26365_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram49_left 0 0 2 4 (-67062017012946) true).map Grid.toRows)
private def box26365_6_gram50_right : Option (Grid 12) := box26365_6_gram50_rightRows.map Grid.ofRows
private theorem box26365_6_gram50_right_eq : splitChild? row26365Orientation.signs box26365_6_gram49_left 0 0 2 4 (-67062017012946) true = box26365_6_gram50_right := by decide +kernel

private def box26365_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram50_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_6_gram51_run0 : Option (Grid 12) := box26365_6_gram51_run0Rows.map Grid.ofRows
private theorem box26365_6_gram51_run0_eq : (box26365_6_gram50_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_6_gram51_run0 := by decide +kernel

private theorem box26365_6_gram51_run : box26365_6_gram50_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_6_gram51_run0 :=
  box26365_6_gram51_run0_eq

private def box26365_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram51_run0 0 0 2 9 (-183085206186910) false).map Grid.toRows)
private def box26365_6_gram51_left : Option (Grid 12) := box26365_6_gram51_leftRows.map Grid.ofRows
private theorem box26365_6_gram51_left_eq : splitChild? row26365Orientation.signs box26365_6_gram51_run0 0 0 2 9 (-183085206186910) false = box26365_6_gram51_left := by decide +kernel

private def box26365_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram51_run0 0 0 2 9 (-183085206186910) true).map Grid.toRows)
private def box26365_6_gram51_right : Option (Grid 12) := box26365_6_gram51_rightRows.map Grid.ofRows
private theorem box26365_6_gram51_right_eq : splitChild? row26365Orientation.signs box26365_6_gram51_run0 0 0 2 9 (-183085206186910) true = box26365_6_gram51_right := by decide +kernel

private def box26365_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram51_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_6_gram52_run0 : Option (Grid 12) := box26365_6_gram52_run0Rows.map Grid.ofRows
private theorem box26365_6_gram52_run0_eq : (box26365_6_gram51_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_6_gram52_run0 := by decide +kernel

private theorem box26365_6_gram52_run : box26365_6_gram51_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_6_gram52_run0 :=
  box26365_6_gram52_run0_eq

private def box26365_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram52_run0 0 0 2 4 (-88332611877983) false).map Grid.toRows)
private def box26365_6_gram52_left : Option (Grid 12) := box26365_6_gram52_leftRows.map Grid.ofRows
private theorem box26365_6_gram52_left_eq : splitChild? row26365Orientation.signs box26365_6_gram52_run0 0 0 2 4 (-88332611877983) false = box26365_6_gram52_left := by decide +kernel

private def box26365_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram52_run0 0 0 2 4 (-88332611877983) true).map Grid.toRows)
private def box26365_6_gram52_right : Option (Grid 12) := box26365_6_gram52_rightRows.map Grid.ofRows
private theorem box26365_6_gram52_right_eq : splitChild? row26365Orientation.signs box26365_6_gram52_run0 0 0 2 4 (-88332611877983) true = box26365_6_gram52_right := by decide +kernel

private def box26365_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram52_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b542813265a15421b980b48098403240214021308420b287b1a6a186a1655293b4838143b682b382b082908232809840874082409864804252618061846061209042604290726072a84276427042b2877492))).map Grid.toRows)
private def box26365_6_gram53_run0 : Option (Grid 12) := box26365_6_gram53_run0Rows.map Grid.ofRows
private theorem box26365_6_gram53_run0_eq : (box26365_6_gram52_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b542813265a15421b980b48098403240214021308420b287b1a6a186a1655293b4838143b682b382b082908232809840874082409864804252618061846061209042604290726072a84276427042b2877492)) = box26365_6_gram53_run0 := by decide +kernel

private def box26365_6_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram53_run0.bind (run row26365Orientation.signs 14 0x21b8b297b1a5a165b972b542813265a15421b980b480984032402140))).map Grid.toRows)
private def box26365_6_gram53_run32 : Option (Grid 12) := box26365_6_gram53_run32Rows.map Grid.ofRows
private theorem box26365_6_gram53_run32_eq : (box26365_6_gram53_run0.bind (run row26365Orientation.signs 14 0x21b8b297b1a5a165b972b542813265a15421b980b480984032402140)) = box26365_6_gram53_run32 := by decide +kernel

private theorem box26365_6_gram53_run : box26365_6_gram52_left.bind (run row26365Orientation.signs 46 0x21b8b297b1a5a165b972b542813265a15421b980b48098403240214021308420b287b1a6a186a1655293b4838143b682b382b082908232809840874082409864804252618061846061209042604290726072a84276427042b2877492) = box26365_6_gram53_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x21b8b297b1a5a165b972b542813265a15421b980b48098403240214021308420b287b1a6a186a1655293b4838143b682b382b082908232809840874082409864804252618061846061209042604290726072a84276427042b2877492 box26365_6_gram53_run0_eq (box26365_6_gram53_run32_eq)

def box26365_6_gram53 : Tree 12 := .close 46 0x21b8b297b1a5a165b972b542813265a15421b980b48098403240214021308420b287b1a6a186a1655293b4838143b682b382b082908232809840874082409864804252618061846061209042604290726072a84276427042b2877492
private theorem box26365_6_gram53_checked : box26365_6_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram53_run (by decide +kernel)

private def box26365_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram52_right.bind (run row26365Orientation.signs 13 0x8042827084608740824084306074804374928462764280427042))).map Grid.toRows)
private def box26365_6_gram54_run0 : Option (Grid 12) := box26365_6_gram54_run0Rows.map Grid.ofRows
private theorem box26365_6_gram54_run0_eq : (box26365_6_gram52_right.bind (run row26365Orientation.signs 13 0x8042827084608740824084306074804374928462764280427042)) = box26365_6_gram54_run0 := by decide +kernel

private theorem box26365_6_gram54_run : box26365_6_gram52_right.bind (run row26365Orientation.signs 13 0x8042827084608740824084306074804374928462764280427042) = box26365_6_gram54_run0 :=
  box26365_6_gram54_run0_eq

def box26365_6_gram54 : Tree 12 := .close 13 0x8042827084608740824084306074804374928462764280427042
private theorem box26365_6_gram54_checked : box26365_6_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram54_run (by decide +kernel)

def box26365_6_gram52 : Tree 12 := .split 1 0x7492 2 4 (-88332611877983) box26365_6_gram53 box26365_6_gram54
private theorem box26365_6_gram52_checked : box26365_6_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram52_run box26365_6_gram52_left_eq box26365_6_gram52_right_eq box26365_6_gram53_checked box26365_6_gram54_checked

private def box26365_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram51_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_6_gram55_run0 : Option (Grid 12) := box26365_6_gram55_run0Rows.map Grid.ofRows
private theorem box26365_6_gram55_run0_eq : (box26365_6_gram51_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_6_gram55_run0 := by decide +kernel

private theorem box26365_6_gram55_run : box26365_6_gram51_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_6_gram55_run0 :=
  box26365_6_gram55_run0_eq

private def box26365_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram55_run0 0 0 2 4 (-88332611877983) false).map Grid.toRows)
private def box26365_6_gram55_left : Option (Grid 12) := box26365_6_gram55_leftRows.map Grid.ofRows
private theorem box26365_6_gram55_left_eq : splitChild? row26365Orientation.signs box26365_6_gram55_run0 0 0 2 4 (-88332611877983) false = box26365_6_gram55_left := by decide +kernel

private def box26365_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram55_run0 0 0 2 4 (-88332611877983) true).map Grid.toRows)
private def box26365_6_gram55_right : Option (Grid 12) := box26365_6_gram55_rightRows.map Grid.ofRows
private theorem box26365_6_gram55_right_eq : splitChild? row26365Orientation.signs box26365_6_gram55_run0 0 0 2 4 (-88332611877983) true = box26365_6_gram55_right := by decide +kernel

private def box26365_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram55_left.bind (run row26365Orientation.signs 32 0xb182b152b54252a1a2615421b480214042303210b297a186b1a55293b4838143b382b0823241a821b9803280984082402140842080428061846021609340a165b0a46194a0646593b4839042604290418460634091409130b287a18660749072764270427492a8429642))).map Grid.toRows)
private def box26365_6_gram56_run0 : Option (Grid 12) := box26365_6_gram56_run0Rows.map Grid.ofRows
private theorem box26365_6_gram56_run0_eq : (box26365_6_gram55_left.bind (run row26365Orientation.signs 32 0xb182b152b54252a1a2615421b480214042303210b297a186b1a55293b4838143b382b0823241a821b9803280984082402140842080428061846021609340a165b0a46194a0646593b4839042604290418460634091409130b287a18660749072764270427492a8429642)) = box26365_6_gram56_run0 := by decide +kernel

private def box26365_6_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram56_run0.bind (run row26365Orientation.signs 21 0xb182b152b54252a1a2615421b480214042303210b297a186b1a55293b4838143b382b0823241a821b980))).map Grid.toRows)
private def box26365_6_gram56_run32 : Option (Grid 12) := box26365_6_gram56_run32Rows.map Grid.ofRows
private theorem box26365_6_gram56_run32_eq : (box26365_6_gram56_run0.bind (run row26365Orientation.signs 21 0xb182b152b54252a1a2615421b480214042303210b297a186b1a55293b4838143b382b0823241a821b980)) = box26365_6_gram56_run32 := by decide +kernel

private theorem box26365_6_gram56_run : box26365_6_gram55_left.bind (run row26365Orientation.signs 53 0xb182b152b54252a1a2615421b480214042303210b297a186b1a55293b4838143b382b0823241a821b9803280984082402140842080428061846021609340a165b0a46194a0646593b4839042604290418460634091409130b287a18660749072764270427492a8429642) = box26365_6_gram56_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0xb182b152b54252a1a2615421b480214042303210b297a186b1a55293b4838143b382b0823241a821b9803280984082402140842080428061846021609340a165b0a46194a0646593b4839042604290418460634091409130b287a18660749072764270427492a8429642 box26365_6_gram56_run0_eq (box26365_6_gram56_run32_eq)

def box26365_6_gram56 : Tree 12 := .close 53 0xb182b152b54252a1a2615421b480214042303210b297a186b1a55293b4838143b382b0823241a821b9803280984082402140842080428061846021609340a165b0a46194a0646593b4839042604290418460634091409130b287a18660749072764270427492a8429642
private theorem box26365_6_gram56_checked : box26365_6_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram56_run (by decide +kernel)

private def box26365_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram55_right.bind (run row26365Orientation.signs 11 0x82708740824084308043749270828462874280427042))).map Grid.toRows)
private def box26365_6_gram57_run0 : Option (Grid 12) := box26365_6_gram57_run0Rows.map Grid.ofRows
private theorem box26365_6_gram57_run0_eq : (box26365_6_gram55_right.bind (run row26365Orientation.signs 11 0x82708740824084308043749270828462874280427042)) = box26365_6_gram57_run0 := by decide +kernel

private theorem box26365_6_gram57_run : box26365_6_gram55_right.bind (run row26365Orientation.signs 11 0x82708740824084308043749270828462874280427042) = box26365_6_gram57_run0 :=
  box26365_6_gram57_run0_eq

def box26365_6_gram57 : Tree 12 := .close 11 0x82708740824084308043749270828462874280427042
private theorem box26365_6_gram57_checked : box26365_6_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram57_run (by decide +kernel)

def box26365_6_gram55 : Tree 12 := .split 1 0x7492 2 4 (-88332611877983) box26365_6_gram56 box26365_6_gram57
private theorem box26365_6_gram55_checked : box26365_6_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram55_run box26365_6_gram55_left_eq box26365_6_gram55_right_eq box26365_6_gram56_checked box26365_6_gram57_checked

def box26365_6_gram51 : Tree 12 := .split 1 0x8462 2 9 (-183085206186910) box26365_6_gram52 box26365_6_gram55
private theorem box26365_6_gram51_checked : box26365_6_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram51_run box26365_6_gram51_left_eq box26365_6_gram51_right_eq box26365_6_gram52_checked box26365_6_gram55_checked

private def box26365_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram50_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_6_gram58_run0 : Option (Grid 12) := box26365_6_gram58_run0Rows.map Grid.ofRows
private theorem box26365_6_gram58_run0_eq : (box26365_6_gram50_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_6_gram58_run0 := by decide +kernel

private theorem box26365_6_gram58_run : box26365_6_gram50_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_6_gram58_run0 :=
  box26365_6_gram58_run0_eq

def box26365_6_gram58 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_6_gram58_checked : box26365_6_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram58_run (by decide +kernel)

def box26365_6_gram50 : Tree 12 := .split 0 0x0 2 4 (-67062017012946) box26365_6_gram51 box26365_6_gram58
private theorem box26365_6_gram50_checked : box26365_6_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram49_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram50_run box26365_6_gram50_left_eq box26365_6_gram50_right_eq box26365_6_gram51_checked box26365_6_gram58_checked

private theorem box26365_6_gram59_run : box26365_6_gram49_right.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram49_right :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram49_right

private def box26365_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram49_right 0 0 2 4 (-67062017012946) false).map Grid.toRows)
private def box26365_6_gram59_left : Option (Grid 12) := box26365_6_gram59_leftRows.map Grid.ofRows
private theorem box26365_6_gram59_left_eq : splitChild? row26365Orientation.signs box26365_6_gram49_right 0 0 2 4 (-67062017012946) false = box26365_6_gram59_left := by decide +kernel

private def box26365_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram49_right 0 0 2 4 (-67062017012946) true).map Grid.toRows)
private def box26365_6_gram59_right : Option (Grid 12) := box26365_6_gram59_rightRows.map Grid.ofRows
private theorem box26365_6_gram59_right_eq : splitChild? row26365Orientation.signs box26365_6_gram49_right 0 0 2 4 (-67062017012946) true = box26365_6_gram59_right := by decide +kernel

private theorem box26365_6_gram60_run : box26365_6_gram59_left.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram59_left :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram59_left

private def box26365_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram59_left 0 0 2 9 (-136507749586644) false).map Grid.toRows)
private def box26365_6_gram60_left : Option (Grid 12) := box26365_6_gram60_leftRows.map Grid.ofRows
private theorem box26365_6_gram60_left_eq : splitChild? row26365Orientation.signs box26365_6_gram59_left 0 0 2 9 (-136507749586644) false = box26365_6_gram60_left := by decide +kernel

private def box26365_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram59_left 0 0 2 9 (-136507749586644) true).map Grid.toRows)
private def box26365_6_gram60_right : Option (Grid 12) := box26365_6_gram60_rightRows.map Grid.ofRows
private theorem box26365_6_gram60_right_eq : splitChild? row26365Orientation.signs box26365_6_gram59_left 0 0 2 9 (-136507749586644) true = box26365_6_gram60_right := by decide +kernel

private def box26365_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram60_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_6_gram61_run0 : Option (Grid 12) := box26365_6_gram61_run0Rows.map Grid.ofRows
private theorem box26365_6_gram61_run0_eq : (box26365_6_gram60_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_6_gram61_run0 := by decide +kernel

private theorem box26365_6_gram61_run : box26365_6_gram60_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_6_gram61_run0 :=
  box26365_6_gram61_run0_eq

private def box26365_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram61_run0 0 0 2 4 (-88332611877983) false).map Grid.toRows)
private def box26365_6_gram61_left : Option (Grid 12) := box26365_6_gram61_leftRows.map Grid.ofRows
private theorem box26365_6_gram61_left_eq : splitChild? row26365Orientation.signs box26365_6_gram61_run0 0 0 2 4 (-88332611877983) false = box26365_6_gram61_left := by decide +kernel

private def box26365_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram61_run0 0 0 2 4 (-88332611877983) true).map Grid.toRows)
private def box26365_6_gram61_right : Option (Grid 12) := box26365_6_gram61_rightRows.map Grid.ofRows
private theorem box26365_6_gram61_right_eq : splitChild? row26365Orientation.signs box26365_6_gram61_run0 0 0 2 4 (-88332611877983) true = box26365_6_gram61_right := by decide +kernel

private theorem box26365_6_gram62_run : box26365_6_gram61_left.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram61_left :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram61_left

private def box26365_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram61_left 0 0 2 9 (-148152113736711) false).map Grid.toRows)
private def box26365_6_gram62_left : Option (Grid 12) := box26365_6_gram62_leftRows.map Grid.ofRows
private theorem box26365_6_gram62_left_eq : splitChild? row26365Orientation.signs box26365_6_gram61_left 0 0 2 9 (-148152113736711) false = box26365_6_gram62_left := by decide +kernel

private def box26365_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram61_left 0 0 2 9 (-148152113736711) true).map Grid.toRows)
private def box26365_6_gram62_right : Option (Grid 12) := box26365_6_gram62_rightRows.map Grid.ofRows
private theorem box26365_6_gram62_right_eq : splitChild? row26365Orientation.signs box26365_6_gram61_left 0 0 2 9 (-148152113736711) true = box26365_6_gram62_right := by decide +kernel

private def box26365_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram62_left.bind (run row26365Orientation.signs 5 0x94209042907270427492))).map Grid.toRows)
private def box26365_6_gram63_run0 : Option (Grid 12) := box26365_6_gram63_run0Rows.map Grid.ofRows
private theorem box26365_6_gram63_run0_eq : (box26365_6_gram62_left.bind (run row26365Orientation.signs 5 0x94209042907270427492)) = box26365_6_gram63_run0 := by decide +kernel

private theorem box26365_6_gram63_run : box26365_6_gram62_left.bind (run row26365Orientation.signs 5 0x94209042907270427492) = box26365_6_gram63_run0 :=
  box26365_6_gram63_run0_eq

def box26365_6_gram63 : Tree 12 := .close 5 0x94209042907270427492
private theorem box26365_6_gram63_checked : box26365_6_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram63_run (by decide +kernel)

private def box26365_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram62_right.bind (run row26365Orientation.signs 7 0x7062764270426042749260929642))).map Grid.toRows)
private def box26365_6_gram64_run0 : Option (Grid 12) := box26365_6_gram64_run0Rows.map Grid.ofRows
private theorem box26365_6_gram64_run0_eq : (box26365_6_gram62_right.bind (run row26365Orientation.signs 7 0x7062764270426042749260929642)) = box26365_6_gram64_run0 := by decide +kernel

private theorem box26365_6_gram64_run : box26365_6_gram62_right.bind (run row26365Orientation.signs 7 0x7062764270426042749260929642) = box26365_6_gram64_run0 :=
  box26365_6_gram64_run0_eq

def box26365_6_gram64 : Tree 12 := .close 7 0x7062764270426042749260929642
private theorem box26365_6_gram64_checked : box26365_6_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram64_run (by decide +kernel)

def box26365_6_gram62 : Tree 12 := .split 0 0x0 2 9 (-148152113736711) box26365_6_gram63 box26365_6_gram64
private theorem box26365_6_gram62_checked : box26365_6_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram61_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram62_run box26365_6_gram62_left_eq box26365_6_gram62_right_eq box26365_6_gram63_checked box26365_6_gram64_checked

private def box26365_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram61_right.bind (run row26365Orientation.signs 11 0x80428470827087408430872080437492846280427042))).map Grid.toRows)
private def box26365_6_gram65_run0 : Option (Grid 12) := box26365_6_gram65_run0Rows.map Grid.ofRows
private theorem box26365_6_gram65_run0_eq : (box26365_6_gram61_right.bind (run row26365Orientation.signs 11 0x80428470827087408430872080437492846280427042)) = box26365_6_gram65_run0 := by decide +kernel

private theorem box26365_6_gram65_run : box26365_6_gram61_right.bind (run row26365Orientation.signs 11 0x80428470827087408430872080437492846280427042) = box26365_6_gram65_run0 :=
  box26365_6_gram65_run0_eq

def box26365_6_gram65 : Tree 12 := .close 11 0x80428470827087408430872080437492846280427042
private theorem box26365_6_gram65_checked : box26365_6_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram65_run (by decide +kernel)

def box26365_6_gram61 : Tree 12 := .split 1 0x7492 2 4 (-88332611877983) box26365_6_gram62 box26365_6_gram65
private theorem box26365_6_gram61_checked : box26365_6_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram61_run box26365_6_gram61_left_eq box26365_6_gram61_right_eq box26365_6_gram62_checked box26365_6_gram65_checked

private def box26365_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram60_right.bind (run row26365Orientation.signs 4 0x7492609290729642))).map Grid.toRows)
private def box26365_6_gram66_run0 : Option (Grid 12) := box26365_6_gram66_run0Rows.map Grid.ofRows
private theorem box26365_6_gram66_run0_eq : (box26365_6_gram60_right.bind (run row26365Orientation.signs 4 0x7492609290729642)) = box26365_6_gram66_run0 := by decide +kernel

private theorem box26365_6_gram66_run : box26365_6_gram60_right.bind (run row26365Orientation.signs 4 0x7492609290729642) = box26365_6_gram66_run0 :=
  box26365_6_gram66_run0_eq

private def box26365_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram66_run0 0 0 2 4 (-88332611877983) false).map Grid.toRows)
private def box26365_6_gram66_left : Option (Grid 12) := box26365_6_gram66_leftRows.map Grid.ofRows
private theorem box26365_6_gram66_left_eq : splitChild? row26365Orientation.signs box26365_6_gram66_run0 0 0 2 4 (-88332611877983) false = box26365_6_gram66_left := by decide +kernel

private def box26365_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram66_run0 0 0 2 4 (-88332611877983) true).map Grid.toRows)
private def box26365_6_gram66_right : Option (Grid 12) := box26365_6_gram66_rightRows.map Grid.ofRows
private theorem box26365_6_gram66_right_eq : splitChild? row26365Orientation.signs box26365_6_gram66_run0 0 0 2 4 (-88332611877983) true = box26365_6_gram66_right := by decide +kernel

private def box26365_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram66_left.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042))).map Grid.toRows)
private def box26365_6_gram67_run0 : Option (Grid 12) := box26365_6_gram67_run0Rows.map Grid.ofRows
private theorem box26365_6_gram67_run0_eq : (box26365_6_gram66_left.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042)) = box26365_6_gram67_run0 := by decide +kernel

private theorem box26365_6_gram67_run : box26365_6_gram66_left.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042) = box26365_6_gram67_run0 :=
  box26365_6_gram67_run0_eq

def box26365_6_gram67 : Tree 12 := .close 7 0x7420709676927492609296429042
private theorem box26365_6_gram67_checked : box26365_6_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram67_run (by decide +kernel)

private def box26365_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram66_right.bind (run row26365Orientation.signs 4 0x7062764270426042))).map Grid.toRows)
private def box26365_6_gram68_run0 : Option (Grid 12) := box26365_6_gram68_run0Rows.map Grid.ofRows
private theorem box26365_6_gram68_run0_eq : (box26365_6_gram66_right.bind (run row26365Orientation.signs 4 0x7062764270426042)) = box26365_6_gram68_run0 := by decide +kernel

private theorem box26365_6_gram68_run : box26365_6_gram66_right.bind (run row26365Orientation.signs 4 0x7062764270426042) = box26365_6_gram68_run0 :=
  box26365_6_gram68_run0_eq

def box26365_6_gram68 : Tree 12 := .close 4 0x7062764270426042
private theorem box26365_6_gram68_checked : box26365_6_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram68_run (by decide +kernel)

def box26365_6_gram66 : Tree 12 := .split 4 0x7492609290729642 2 4 (-88332611877983) box26365_6_gram67 box26365_6_gram68
private theorem box26365_6_gram66_checked : box26365_6_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram66_run box26365_6_gram66_left_eq box26365_6_gram66_right_eq box26365_6_gram67_checked box26365_6_gram68_checked

def box26365_6_gram60 : Tree 12 := .split 0 0x0 2 9 (-136507749586644) box26365_6_gram61 box26365_6_gram66
private theorem box26365_6_gram60_checked : box26365_6_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram60_run box26365_6_gram60_left_eq box26365_6_gram60_right_eq box26365_6_gram61_checked box26365_6_gram66_checked

private def box26365_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram59_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_6_gram69_run0 : Option (Grid 12) := box26365_6_gram69_run0Rows.map Grid.ofRows
private theorem box26365_6_gram69_run0_eq : (box26365_6_gram59_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_6_gram69_run0 := by decide +kernel

private theorem box26365_6_gram69_run : box26365_6_gram59_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_6_gram69_run0 :=
  box26365_6_gram69_run0_eq

def box26365_6_gram69 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_6_gram69_checked : box26365_6_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram69_run (by decide +kernel)

def box26365_6_gram59 : Tree 12 := .split 0 0x0 2 4 (-67062017012946) box26365_6_gram60 box26365_6_gram69
private theorem box26365_6_gram59_checked : box26365_6_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram59_run box26365_6_gram59_left_eq box26365_6_gram59_right_eq box26365_6_gram60_checked box26365_6_gram69_checked

def box26365_6_gram49 : Tree 12 := .split 1 0x8462 2 9 (-159796477886777) box26365_6_gram50 box26365_6_gram59
theorem box26365_6_gram49_checked : box26365_6_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram49_run box26365_6_gram49_left_eq box26365_6_gram49_right_eq box26365_6_gram50_checked box26365_6_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
