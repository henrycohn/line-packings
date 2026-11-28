module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27135_9_start : Option (Grid 12) := box27135_9_startRows.map Grid.ofRows
private theorem box27135_9_start_eq : (some (angleStart row27135Pattern row27135Cuts (207112806300908, 207482242207841))) = box27135_9_start := by decide +kernel

private def box27135_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130))).map Grid.toRows)
private def box27135_9_gram0_run0 : Option (Grid 12) := box27135_9_gram0_run0Rows.map Grid.ofRows
private theorem box27135_9_gram0_run0_eq : (box27135_9_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130)) = box27135_9_gram0_run0 := by decide +kernel

private theorem box27135_9_gram0_run : box27135_9_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130) = box27135_9_gram0_run0 :=
  box27135_9_gram0_run0_eq

private def box27135_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram0_run0 0 0 0 9 (-67451422506902) false).map Grid.toRows)
private def box27135_9_gram0_left : Option (Grid 12) := box27135_9_gram0_leftRows.map Grid.ofRows
private theorem box27135_9_gram0_left_eq : splitChild? row27135Orientation.signs box27135_9_gram0_run0 0 0 0 9 (-67451422506902) false = box27135_9_gram0_left := by decide +kernel

private def box27135_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram0_run0 0 0 0 9 (-67451422506902) true).map Grid.toRows)
private def box27135_9_gram0_right : Option (Grid 12) := box27135_9_gram0_rightRows.map Grid.ofRows
private theorem box27135_9_gram0_right_eq : splitChild? row27135Orientation.signs box27135_9_gram0_run0 0 0 0 9 (-67451422506902) true = box27135_9_gram0_right := by decide +kernel

private theorem box27135_9_gram1_run : box27135_9_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_9_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_9_gram0_left

private def box27135_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram0_left 0 0 4 6 (-99932984032999) false).map Grid.toRows)
private def box27135_9_gram1_left : Option (Grid 12) := box27135_9_gram1_leftRows.map Grid.ofRows
private theorem box27135_9_gram1_left_eq : splitChild? row27135Orientation.signs box27135_9_gram0_left 0 0 4 6 (-99932984032999) false = box27135_9_gram1_left := by decide +kernel

private def box27135_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram0_left 0 0 4 6 (-99932984032999) true).map Grid.toRows)
private def box27135_9_gram1_right : Option (Grid 12) := box27135_9_gram1_rightRows.map Grid.ofRows
private theorem box27135_9_gram1_right_eq : splitChild? row27135Orientation.signs box27135_9_gram0_left 0 0 4 6 (-99932984032999) true = box27135_9_gram1_right := by decide +kernel

private def box27135_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694))).map Grid.toRows)
private def box27135_9_gram2_run0 : Option (Grid 12) := box27135_9_gram2_run0Rows.map Grid.ofRows
private theorem box27135_9_gram2_run0_eq : (box27135_9_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694)) = box27135_9_gram2_run0 := by decide +kernel

private theorem box27135_9_gram2_run : box27135_9_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694) = box27135_9_gram2_run0 :=
  box27135_9_gram2_run0_eq

def box27135_9_gram2 : Tree 12 := .close 10 0x43213240214042a6429664a992a6a69464a9a694
private theorem box27135_9_gram2_checked : box27135_9_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram2_run (by decide +kernel)

private theorem box27135_9_gram3_run : box27135_9_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_9_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_9_gram1_right

private def box27135_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram1_right 0 0 0 9 (-116858790993882) false).map Grid.toRows)
private def box27135_9_gram3_left : Option (Grid 12) := box27135_9_gram3_leftRows.map Grid.ofRows
private theorem box27135_9_gram3_left_eq : splitChild? row27135Orientation.signs box27135_9_gram1_right 0 0 0 9 (-116858790993882) false = box27135_9_gram3_left := by decide +kernel

private def box27135_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram1_right 0 0 0 9 (-116858790993882) true).map Grid.toRows)
private def box27135_9_gram3_right : Option (Grid 12) := box27135_9_gram3_rightRows.map Grid.ofRows
private theorem box27135_9_gram3_right_eq : splitChild? row27135Orientation.signs box27135_9_gram1_right 0 0 0 9 (-116858790993882) true = box27135_9_gram3_right := by decide +kernel

private def box27135_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_9_gram4_run0 : Option (Grid 12) := box27135_9_gram4_run0Rows.map Grid.ofRows
private theorem box27135_9_gram4_run0_eq : (box27135_9_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_9_gram4_run0 := by decide +kernel

private theorem box27135_9_gram4_run : box27135_9_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_9_gram4_run0 :=
  box27135_9_gram4_run0_eq

private def box27135_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram4_run0 0 0 4 6 (-61625195447457) false).map Grid.toRows)
private def box27135_9_gram4_left : Option (Grid 12) := box27135_9_gram4_leftRows.map Grid.ofRows
private theorem box27135_9_gram4_left_eq : splitChild? row27135Orientation.signs box27135_9_gram4_run0 0 0 4 6 (-61625195447457) false = box27135_9_gram4_left := by decide +kernel

private def box27135_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram4_run0 0 0 4 6 (-61625195447457) true).map Grid.toRows)
private def box27135_9_gram4_right : Option (Grid 12) := box27135_9_gram4_rightRows.map Grid.ofRows
private theorem box27135_9_gram4_right_eq : splitChild? row27135Orientation.signs box27135_9_gram4_run0 0 0 4 6 (-61625195447457) true = box27135_9_gram4_right := by decide +kernel

private theorem box27135_9_gram5_run : box27135_9_gram4_left.bind (run row27135Orientation.signs 0 0x0) = box27135_9_gram4_left :=
  run_from_zero row27135Orientation.signs 0 box27135_9_gram4_left

private def box27135_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram4_left 0 0 4 6 (-80779089740228) false).map Grid.toRows)
private def box27135_9_gram5_left : Option (Grid 12) := box27135_9_gram5_leftRows.map Grid.ofRows
private theorem box27135_9_gram5_left_eq : splitChild? row27135Orientation.signs box27135_9_gram4_left 0 0 4 6 (-80779089740228) false = box27135_9_gram5_left := by decide +kernel

private def box27135_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram4_left 0 0 4 6 (-80779089740228) true).map Grid.toRows)
private def box27135_9_gram5_right : Option (Grid 12) := box27135_9_gram5_rightRows.map Grid.ofRows
private theorem box27135_9_gram5_right_eq : splitChild? row27135Orientation.signs box27135_9_gram4_left 0 0 4 6 (-80779089740228) true = box27135_9_gram5_right := by decide +kernel

private def box27135_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694))).map Grid.toRows)
private def box27135_9_gram6_run0 : Option (Grid 12) := box27135_9_gram6_run0Rows.map Grid.ofRows
private theorem box27135_9_gram6_run0_eq : (box27135_9_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694)) = box27135_9_gram6_run0 := by decide +kernel

private theorem box27135_9_gram6_run : box27135_9_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694) = box27135_9_gram6_run0 :=
  box27135_9_gram6_run0_eq

def box27135_9_gram6 : Tree 12 := .close 3 0x906292a6a694
private theorem box27135_9_gram6_checked : box27135_9_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram6_run (by decide +kernel)

private def box27135_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094))).map Grid.toRows)
private def box27135_9_gram7_run0 : Option (Grid 12) := box27135_9_gram7_run0Rows.map Grid.ofRows
private theorem box27135_9_gram7_run0_eq : (box27135_9_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094)) = box27135_9_gram7_run0 := by decide +kernel

private theorem box27135_9_gram7_run : box27135_9_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094) = box27135_9_gram7_run0 :=
  box27135_9_gram7_run0_eq

def box27135_9_gram7 : Tree 12 := .close 4 0x906292a6a6946094
private theorem box27135_9_gram7_checked : box27135_9_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27135_9_gram7_run (by decide +kernel)

def box27135_9_gram5 : Tree 12 := .split 0 0x0 4 6 (-80779089740228) box27135_9_gram6 box27135_9_gram7
private theorem box27135_9_gram5_checked : box27135_9_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_9_gram5_run box27135_9_gram5_left_eq box27135_9_gram5_right_eq box27135_9_gram6_checked box27135_9_gram7_checked

private def box27135_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram4_right.bind (run row27135Orientation.signs 2 0x61946094))).map Grid.toRows)
private def box27135_9_gram8_run0 : Option (Grid 12) := box27135_9_gram8_run0Rows.map Grid.ofRows
private theorem box27135_9_gram8_run0_eq : (box27135_9_gram4_right.bind (run row27135Orientation.signs 2 0x61946094)) = box27135_9_gram8_run0 := by decide +kernel

private theorem box27135_9_gram8_run : box27135_9_gram4_right.bind (run row27135Orientation.signs 2 0x61946094) = box27135_9_gram8_run0 :=
  box27135_9_gram8_run0_eq

private def box27135_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram8_run0 0 0 0 9 (-141562475237372) false).map Grid.toRows)
private def box27135_9_gram8_left : Option (Grid 12) := box27135_9_gram8_leftRows.map Grid.ofRows
private theorem box27135_9_gram8_left_eq : splitChild? row27135Orientation.signs box27135_9_gram8_run0 0 0 0 9 (-141562475237372) false = box27135_9_gram8_left := by decide +kernel

private def box27135_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram8_run0 0 0 0 9 (-141562475237372) true).map Grid.toRows)
private def box27135_9_gram8_right : Option (Grid 12) := box27135_9_gram8_rightRows.map Grid.ofRows
private theorem box27135_9_gram8_right_eq : splitChild? row27135Orientation.signs box27135_9_gram8_run0 0 0 0 9 (-141562475237372) true = box27135_9_gram8_right := by decide +kernel

private def box27135_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram8_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_9_gram9_run0 : Option (Grid 12) := box27135_9_gram9_run0Rows.map Grid.ofRows
private theorem box27135_9_gram9_run0_eq : (box27135_9_gram8_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_9_gram9_run0 := by decide +kernel

private theorem box27135_9_gram9_run : box27135_9_gram8_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_9_gram9_run0 :=
  box27135_9_gram9_run0_eq

def box27135_9_gram9 : Tree 12 := .close 1 0x9140
private theorem box27135_9_gram9_checked : box27135_9_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram9_run (by decide +kernel)

private def box27135_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram8_right.bind (run row27135Orientation.signs 2 0xa1939340))).map Grid.toRows)
private def box27135_9_gram10_run0 : Option (Grid 12) := box27135_9_gram10_run0Rows.map Grid.ofRows
private theorem box27135_9_gram10_run0_eq : (box27135_9_gram8_right.bind (run row27135Orientation.signs 2 0xa1939340)) = box27135_9_gram10_run0 := by decide +kernel

private theorem box27135_9_gram10_run : box27135_9_gram8_right.bind (run row27135Orientation.signs 2 0xa1939340) = box27135_9_gram10_run0 :=
  box27135_9_gram10_run0_eq

private def box27135_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram10_run0 0 0 4 6 (-42471301154686) false).map Grid.toRows)
private def box27135_9_gram10_left : Option (Grid 12) := box27135_9_gram10_leftRows.map Grid.ofRows
private theorem box27135_9_gram10_left_eq : splitChild? row27135Orientation.signs box27135_9_gram10_run0 0 0 4 6 (-42471301154686) false = box27135_9_gram10_left := by decide +kernel

private def box27135_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram10_run0 0 0 4 6 (-42471301154686) true).map Grid.toRows)
private def box27135_9_gram10_right : Option (Grid 12) := box27135_9_gram10_rightRows.map Grid.ofRows
private theorem box27135_9_gram10_right_eq : splitChild? row27135Orientation.signs box27135_9_gram10_run0 0 0 4 6 (-42471301154686) true = box27135_9_gram10_right := by decide +kernel

private def box27135_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram10_left.bind (run row27135Orientation.signs 32 0x60424231219032509140213042a64296329691a492539062509132509340a2639253906253915261504154312160325052b661a495a365a3a193925353915261504154312160321052b691a461a495a365a354a3a193539191a4639495a350a3a19353919340a140a094a364a064906221606340631092a661a4a694))).map Grid.toRows)
private def box27135_9_gram11_run0 : Option (Grid 12) := box27135_9_gram11_run0Rows.map Grid.ofRows
private theorem box27135_9_gram11_run0_eq : (box27135_9_gram10_left.bind (run row27135Orientation.signs 32 0x60424231219032509140213042a64296329691a492539062509132509340a2639253906253915261504154312160325052b661a495a365a3a193925353915261504154312160321052b691a461a495a365a354a3a193539191a4639495a350a3a19353919340a140a094a364a064906221606340631092a661a4a694)) = box27135_9_gram11_run0 := by decide +kernel

private def box27135_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram11_run0.bind (run row27135Orientation.signs 30 0x60424231219032509140213042a64296329691a492539062509132509340a2639253906253915261504154312160325052b661a495a365a3a1939253))).map Grid.toRows)
private def box27135_9_gram11_run32 : Option (Grid 12) := box27135_9_gram11_run32Rows.map Grid.ofRows
private theorem box27135_9_gram11_run32_eq : (box27135_9_gram11_run0.bind (run row27135Orientation.signs 30 0x60424231219032509140213042a64296329691a492539062509132509340a2639253906253915261504154312160325052b661a495a365a3a1939253)) = box27135_9_gram11_run32 := by decide +kernel

private theorem box27135_9_gram11_run : box27135_9_gram10_left.bind (run row27135Orientation.signs 62 0x60424231219032509140213042a64296329691a492539062509132509340a2639253906253915261504154312160325052b661a495a365a3a193925353915261504154312160321052b691a461a495a365a354a3a193539191a4639495a350a3a19353919340a140a094a364a064906221606340631092a661a4a694) = box27135_9_gram11_run32 :=
  run_from_eq row27135Orientation.signs 32 30 0x60424231219032509140213042a64296329691a492539062509132509340a2639253906253915261504154312160325052b661a495a365a3a193925353915261504154312160321052b691a461a495a365a354a3a193539191a4639495a350a3a19353919340a140a094a364a064906221606340631092a661a4a694 box27135_9_gram11_run0_eq (box27135_9_gram11_run32_eq)

def box27135_9_gram11 : Tree 12 := .close 62 0x60424231219032509140213042a64296329691a492539062509132509340a2639253906253915261504154312160325052b661a495a365a3a193925353915261504154312160321052b691a461a495a365a354a3a193539191a4639495a350a3a19353919340a140a094a364a064906221606340631092a661a4a694
private theorem box27135_9_gram11_checked : box27135_9_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram11_run (by decide +kernel)

private def box27135_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram10_right.bind (run row27135Orientation.signs 7 0x209692312160614061a4a6946094))).map Grid.toRows)
private def box27135_9_gram12_run0 : Option (Grid 12) := box27135_9_gram12_run0Rows.map Grid.ofRows
private theorem box27135_9_gram12_run0_eq : (box27135_9_gram10_right.bind (run row27135Orientation.signs 7 0x209692312160614061a4a6946094)) = box27135_9_gram12_run0 := by decide +kernel

private theorem box27135_9_gram12_run : box27135_9_gram10_right.bind (run row27135Orientation.signs 7 0x209692312160614061a4a6946094) = box27135_9_gram12_run0 :=
  box27135_9_gram12_run0_eq

def box27135_9_gram12 : Tree 12 := .close 7 0x209692312160614061a4a6946094
private theorem box27135_9_gram12_checked : box27135_9_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_9_gram12_run (by decide +kernel)

def box27135_9_gram10 : Tree 12 := .split 2 0xa1939340 4 6 (-42471301154686) box27135_9_gram11 box27135_9_gram12
private theorem box27135_9_gram10_checked : box27135_9_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram10_run box27135_9_gram10_left_eq box27135_9_gram10_right_eq box27135_9_gram11_checked box27135_9_gram12_checked

def box27135_9_gram8 : Tree 12 := .split 2 0x61946094 0 9 (-141562475237372) box27135_9_gram9 box27135_9_gram10
private theorem box27135_9_gram8_checked : box27135_9_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram8_run box27135_9_gram8_left_eq box27135_9_gram8_right_eq box27135_9_gram9_checked box27135_9_gram10_checked

def box27135_9_gram4 : Tree 12 := .split 1 0x6094 4 6 (-61625195447457) box27135_9_gram5 box27135_9_gram8
private theorem box27135_9_gram4_checked : box27135_9_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_9_gram4_run box27135_9_gram4_left_eq box27135_9_gram4_right_eq box27135_9_gram5_checked box27135_9_gram8_checked

private def box27135_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram3_right.bind (run row27135Orientation.signs 3 0x504354919140))).map Grid.toRows)
private def box27135_9_gram13_run0 : Option (Grid 12) := box27135_9_gram13_run0Rows.map Grid.ofRows
private theorem box27135_9_gram13_run0_eq : (box27135_9_gram3_right.bind (run row27135Orientation.signs 3 0x504354919140)) = box27135_9_gram13_run0 := by decide +kernel

private theorem box27135_9_gram13_run : box27135_9_gram3_right.bind (run row27135Orientation.signs 3 0x504354919140) = box27135_9_gram13_run0 :=
  box27135_9_gram13_run0_eq

private def box27135_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram13_run0 0 0 4 6 (-61625195447457) false).map Grid.toRows)
private def box27135_9_gram13_left : Option (Grid 12) := box27135_9_gram13_leftRows.map Grid.ofRows
private theorem box27135_9_gram13_left_eq : splitChild? row27135Orientation.signs box27135_9_gram13_run0 0 0 4 6 (-61625195447457) false = box27135_9_gram13_left := by decide +kernel

private def box27135_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram13_run0 0 0 4 6 (-61625195447457) true).map Grid.toRows)
private def box27135_9_gram13_right : Option (Grid 12) := box27135_9_gram13_rightRows.map Grid.ofRows
private theorem box27135_9_gram13_right_eq : splitChild? row27135Orientation.signs box27135_9_gram13_run0 0 0 4 6 (-61625195447457) true = box27135_9_gram13_right := by decide +kernel

private def box27135_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694))).map Grid.toRows)
private def box27135_9_gram14_run0 : Option (Grid 12) := box27135_9_gram14_run0Rows.map Grid.ofRows
private theorem box27135_9_gram14_run0_eq : (box27135_9_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694)) = box27135_9_gram14_run0 := by decide +kernel

private theorem box27135_9_gram14_run : box27135_9_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694) = box27135_9_gram14_run0 :=
  box27135_9_gram14_run0_eq

private def box27135_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram14_run0 0 0 0 9 (-92155106750392) false).map Grid.toRows)
private def box27135_9_gram14_left : Option (Grid 12) := box27135_9_gram14_leftRows.map Grid.ofRows
private theorem box27135_9_gram14_left_eq : splitChild? row27135Orientation.signs box27135_9_gram14_run0 0 0 0 9 (-92155106750392) false = box27135_9_gram14_left := by decide +kernel

private def box27135_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram14_run0 0 0 0 9 (-92155106750392) true).map Grid.toRows)
private def box27135_9_gram14_right : Option (Grid 12) := box27135_9_gram14_rightRows.map Grid.ofRows
private theorem box27135_9_gram14_right_eq : splitChild? row27135Orientation.signs box27135_9_gram14_run0 0 0 0 9 (-92155106750392) true = box27135_9_gram14_right := by decide +kernel

private def box27135_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140))).map Grid.toRows)
private def box27135_9_gram15_run0 : Option (Grid 12) := box27135_9_gram15_run0Rows.map Grid.ofRows
private theorem box27135_9_gram15_run0_eq : (box27135_9_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140)) = box27135_9_gram15_run0 := by decide +kernel

private theorem box27135_9_gram15_run : box27135_9_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140) = box27135_9_gram15_run0 :=
  box27135_9_gram15_run0_eq

private def box27135_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram15_run0 0 0 4 6 (-80779089740228) false).map Grid.toRows)
private def box27135_9_gram15_left : Option (Grid 12) := box27135_9_gram15_leftRows.map Grid.ofRows
private theorem box27135_9_gram15_left_eq : splitChild? row27135Orientation.signs box27135_9_gram15_run0 0 0 4 6 (-80779089740228) false = box27135_9_gram15_left := by decide +kernel

private def box27135_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram15_run0 0 0 4 6 (-80779089740228) true).map Grid.toRows)
private def box27135_9_gram15_right : Option (Grid 12) := box27135_9_gram15_rightRows.map Grid.ofRows
private theorem box27135_9_gram15_right_eq : splitChild? row27135Orientation.signs box27135_9_gram15_run0 0 0 4 6 (-80779089740228) true = box27135_9_gram15_right := by decide +kernel

private def box27135_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram15_left.bind (run row27135Orientation.signs 13 0x976276409720742070a997a692a642a6429676a4a69460946043))).map Grid.toRows)
private def box27135_9_gram16_run0 : Option (Grid 12) := box27135_9_gram16_run0Rows.map Grid.ofRows
private theorem box27135_9_gram16_run0_eq : (box27135_9_gram15_left.bind (run row27135Orientation.signs 13 0x976276409720742070a997a692a642a6429676a4a69460946043)) = box27135_9_gram16_run0 := by decide +kernel

private theorem box27135_9_gram16_run : box27135_9_gram15_left.bind (run row27135Orientation.signs 13 0x976276409720742070a997a692a642a6429676a4a69460946043) = box27135_9_gram16_run0 :=
  box27135_9_gram16_run0_eq

def box27135_9_gram16 : Tree 12 := .close 13 0x976276409720742070a997a692a642a6429676a4a69460946043
private theorem box27135_9_gram16_checked : box27135_9_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram16_run (by decide +kernel)

private def box27135_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram15_right.bind (run row27135Orientation.signs 5 0x906292a6a69460946043))).map Grid.toRows)
private def box27135_9_gram17_run0 : Option (Grid 12) := box27135_9_gram17_run0Rows.map Grid.ofRows
private theorem box27135_9_gram17_run0_eq : (box27135_9_gram15_right.bind (run row27135Orientation.signs 5 0x906292a6a69460946043)) = box27135_9_gram17_run0 := by decide +kernel

private theorem box27135_9_gram17_run : box27135_9_gram15_right.bind (run row27135Orientation.signs 5 0x906292a6a69460946043) = box27135_9_gram17_run0 :=
  box27135_9_gram17_run0_eq

def box27135_9_gram17 : Tree 12 := .close 5 0x906292a6a69460946043
private theorem box27135_9_gram17_checked : box27135_9_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box27135_9_gram17_run (by decide +kernel)

def box27135_9_gram15 : Tree 12 := .split 5 0x639493409310a0949140 4 6 (-80779089740228) box27135_9_gram16 box27135_9_gram17
private theorem box27135_9_gram15_checked : box27135_9_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box27135_9_gram15_run box27135_9_gram15_left_eq box27135_9_gram15_right_eq box27135_9_gram16_checked box27135_9_gram17_checked

private def box27135_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram14_right.bind (run row27135Orientation.signs 23 0x7642423121603250764061402130521052b642a6429665a460946143604354a032a66394a0945091934091409310))).map Grid.toRows)
private def box27135_9_gram18_run0 : Option (Grid 12) := box27135_9_gram18_run0Rows.map Grid.ofRows
private theorem box27135_9_gram18_run0_eq : (box27135_9_gram14_right.bind (run row27135Orientation.signs 23 0x7642423121603250764061402130521052b642a6429665a460946143604354a032a66394a0945091934091409310)) = box27135_9_gram18_run0 := by decide +kernel

private theorem box27135_9_gram18_run : box27135_9_gram14_right.bind (run row27135Orientation.signs 23 0x7642423121603250764061402130521052b642a6429665a460946143604354a032a66394a0945091934091409310) = box27135_9_gram18_run0 :=
  box27135_9_gram18_run0_eq

def box27135_9_gram18 : Tree 12 := .close 23 0x7642423121603250764061402130521052b642a6429665a460946143604354a032a66394a0945091934091409310
private theorem box27135_9_gram18_checked : box27135_9_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27135_9_gram18_run (by decide +kernel)

def box27135_9_gram14 : Tree 12 := .split 2 0x92a6a694 0 9 (-92155106750392) box27135_9_gram15 box27135_9_gram18
private theorem box27135_9_gram14_checked : box27135_9_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27135_9_gram14_run box27135_9_gram14_left_eq box27135_9_gram14_right_eq box27135_9_gram15_checked box27135_9_gram18_checked

private theorem box27135_9_gram19_run : box27135_9_gram13_right.bind (run row27135Orientation.signs 0 0x0) = box27135_9_gram13_right :=
  run_from_zero row27135Orientation.signs 0 box27135_9_gram13_right

private def box27135_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram13_right 0 0 0 9 (-92155106750392) false).map Grid.toRows)
private def box27135_9_gram19_left : Option (Grid 12) := box27135_9_gram19_leftRows.map Grid.ofRows
private theorem box27135_9_gram19_left_eq : splitChild? row27135Orientation.signs box27135_9_gram13_right 0 0 0 9 (-92155106750392) false = box27135_9_gram19_left := by decide +kernel

private def box27135_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram13_right 0 0 0 9 (-92155106750392) true).map Grid.toRows)
private def box27135_9_gram19_right : Option (Grid 12) := box27135_9_gram19_rightRows.map Grid.ofRows
private theorem box27135_9_gram19_right_eq : splitChild? row27135Orientation.signs box27135_9_gram13_right 0 0 0 9 (-92155106750392) true = box27135_9_gram19_right := by decide +kernel

private def box27135_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram19_left.bind (run row27135Orientation.signs 8 0xa3945490934093105210609450919140))).map Grid.toRows)
private def box27135_9_gram20_run0 : Option (Grid 12) := box27135_9_gram20_run0Rows.map Grid.ofRows
private theorem box27135_9_gram20_run0_eq : (box27135_9_gram19_left.bind (run row27135Orientation.signs 8 0xa3945490934093105210609450919140)) = box27135_9_gram20_run0 := by decide +kernel

private theorem box27135_9_gram20_run : box27135_9_gram19_left.bind (run row27135Orientation.signs 8 0xa3945490934093105210609450919140) = box27135_9_gram20_run0 :=
  box27135_9_gram20_run0_eq

private def box27135_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram20_run0 0 0 4 6 (-42471301154686) false).map Grid.toRows)
private def box27135_9_gram20_left : Option (Grid 12) := box27135_9_gram20_leftRows.map Grid.ofRows
private theorem box27135_9_gram20_left_eq : splitChild? row27135Orientation.signs box27135_9_gram20_run0 0 0 4 6 (-42471301154686) false = box27135_9_gram20_left := by decide +kernel

private def box27135_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram20_run0 0 0 4 6 (-42471301154686) true).map Grid.toRows)
private def box27135_9_gram20_right : Option (Grid 12) := box27135_9_gram20_rightRows.map Grid.ofRows
private theorem box27135_9_gram20_right_eq : splitChild? row27135Orientation.signs box27135_9_gram20_run0 0 0 4 6 (-42471301154686) true = box27135_9_gram20_right := by decide +kernel

private def box27135_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram20_left.bind (run row27135Orientation.signs 13 0x60424231423042969250325052102130325052b692a665a4a694))).map Grid.toRows)
private def box27135_9_gram21_run0 : Option (Grid 12) := box27135_9_gram21_run0Rows.map Grid.ofRows
private theorem box27135_9_gram21_run0_eq : (box27135_9_gram20_left.bind (run row27135Orientation.signs 13 0x60424231423042969250325052102130325052b692a665a4a694)) = box27135_9_gram21_run0 := by decide +kernel

private theorem box27135_9_gram21_run : box27135_9_gram20_left.bind (run row27135Orientation.signs 13 0x60424231423042969250325052102130325052b692a665a4a694) = box27135_9_gram21_run0 :=
  box27135_9_gram21_run0_eq

def box27135_9_gram21 : Tree 12 := .close 13 0x60424231423042969250325052102130325052b692a665a4a694
private theorem box27135_9_gram21_checked : box27135_9_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram21_run (by decide +kernel)

private def box27135_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram20_right.bind (run row27135Orientation.signs 3 0x7062a6946094))).map Grid.toRows)
private def box27135_9_gram22_run0 : Option (Grid 12) := box27135_9_gram22_run0Rows.map Grid.ofRows
private theorem box27135_9_gram22_run0_eq : (box27135_9_gram20_right.bind (run row27135Orientation.signs 3 0x7062a6946094)) = box27135_9_gram22_run0 := by decide +kernel

private theorem box27135_9_gram22_run : box27135_9_gram20_right.bind (run row27135Orientation.signs 3 0x7062a6946094) = box27135_9_gram22_run0 :=
  box27135_9_gram22_run0_eq

private def box27135_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram22_run0 0 0 0 9 (-104506948872137) false).map Grid.toRows)
private def box27135_9_gram22_left : Option (Grid 12) := box27135_9_gram22_leftRows.map Grid.ofRows
private theorem box27135_9_gram22_left_eq : splitChild? row27135Orientation.signs box27135_9_gram22_run0 0 0 0 9 (-104506948872137) false = box27135_9_gram22_left := by decide +kernel

private def box27135_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram22_run0 0 0 0 9 (-104506948872137) true).map Grid.toRows)
private def box27135_9_gram22_right : Option (Grid 12) := box27135_9_gram22_rightRows.map Grid.ofRows
private theorem box27135_9_gram22_right_eq : splitChild? row27135Orientation.signs box27135_9_gram22_run0 0 0 0 9 (-104506948872137) true = box27135_9_gram22_right := by decide +kernel

private def box27135_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram22_left.bind (run row27135Orientation.signs 22 0x92a0a2909250a09452a3a26390629231325052b665a3a693539150916340a3946394609495a3539193409140))).map Grid.toRows)
private def box27135_9_gram23_run0 : Option (Grid 12) := box27135_9_gram23_run0Rows.map Grid.ofRows
private theorem box27135_9_gram23_run0_eq : (box27135_9_gram22_left.bind (run row27135Orientation.signs 22 0x92a0a2909250a09452a3a26390629231325052b665a3a693539150916340a3946394609495a3539193409140)) = box27135_9_gram23_run0 := by decide +kernel

private theorem box27135_9_gram23_run : box27135_9_gram22_left.bind (run row27135Orientation.signs 22 0x92a0a2909250a09452a3a26390629231325052b665a3a693539150916340a3946394609495a3539193409140) = box27135_9_gram23_run0 :=
  box27135_9_gram23_run0_eq

def box27135_9_gram23 : Tree 12 := .close 22 0x92a0a2909250a09452a3a26390629231325052b665a3a693539150916340a3946394609495a3539193409140
private theorem box27135_9_gram23_checked : box27135_9_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram23_run (by decide +kernel)

private def box27135_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram22_right.bind (run row27135Orientation.signs 31 0x72a0a290a2609260925052a760a77064a26392536072325076407540762052b6706495a365a3543163407620521070a4a3946394a0945391509193409140))).map Grid.toRows)
private def box27135_9_gram24_run0 : Option (Grid 12) := box27135_9_gram24_run0Rows.map Grid.ofRows
private theorem box27135_9_gram24_run0_eq : (box27135_9_gram22_right.bind (run row27135Orientation.signs 31 0x72a0a290a2609260925052a760a77064a26392536072325076407540762052b6706495a365a3543163407620521070a4a3946394a0945391509193409140)) = box27135_9_gram24_run0 := by decide +kernel

private theorem box27135_9_gram24_run : box27135_9_gram22_right.bind (run row27135Orientation.signs 31 0x72a0a290a2609260925052a760a77064a26392536072325076407540762052b6706495a365a3543163407620521070a4a3946394a0945391509193409140) = box27135_9_gram24_run0 :=
  box27135_9_gram24_run0_eq

def box27135_9_gram24 : Tree 12 := .close 31 0x72a0a290a2609260925052a760a77064a26392536072325076407540762052b6706495a365a3543163407620521070a4a3946394a0945391509193409140
private theorem box27135_9_gram24_checked : box27135_9_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27135_9_gram24_run (by decide +kernel)

def box27135_9_gram22 : Tree 12 := .split 3 0x7062a6946094 0 9 (-104506948872137) box27135_9_gram23 box27135_9_gram24
private theorem box27135_9_gram22_checked : box27135_9_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram22_run box27135_9_gram22_left_eq box27135_9_gram22_right_eq box27135_9_gram23_checked box27135_9_gram24_checked

def box27135_9_gram20 : Tree 12 := .split 8 0xa3945490934093105210609450919140 4 6 (-42471301154686) box27135_9_gram21 box27135_9_gram22
private theorem box27135_9_gram20_checked : box27135_9_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box27135_9_gram20_run box27135_9_gram20_left_eq box27135_9_gram20_right_eq box27135_9_gram21_checked box27135_9_gram22_checked

private def box27135_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram19_right.bind (run row27135Orientation.signs 11 0x52105091a14095a3534154a0a394a094934091409310))).map Grid.toRows)
private def box27135_9_gram25_run0 : Option (Grid 12) := box27135_9_gram25_run0Rows.map Grid.ofRows
private theorem box27135_9_gram25_run0_eq : (box27135_9_gram19_right.bind (run row27135Orientation.signs 11 0x52105091a14095a3534154a0a394a094934091409310)) = box27135_9_gram25_run0 := by decide +kernel

private theorem box27135_9_gram25_run : box27135_9_gram19_right.bind (run row27135Orientation.signs 11 0x52105091a14095a3534154a0a394a094934091409310) = box27135_9_gram25_run0 :=
  box27135_9_gram25_run0_eq

private def box27135_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram25_run0 0 0 4 6 (-42471301154686) false).map Grid.toRows)
private def box27135_9_gram25_left : Option (Grid 12) := box27135_9_gram25_leftRows.map Grid.ofRows
private theorem box27135_9_gram25_left_eq : splitChild? row27135Orientation.signs box27135_9_gram25_run0 0 0 4 6 (-42471301154686) false = box27135_9_gram25_left := by decide +kernel

private def box27135_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram25_run0 0 0 4 6 (-42471301154686) true).map Grid.toRows)
private def box27135_9_gram25_right : Option (Grid 12) := box27135_9_gram25_rightRows.map Grid.ofRows
private theorem box27135_9_gram25_right_eq : splitChild? row27135Orientation.signs box27135_9_gram25_run0 0 0 4 6 (-42471301154686) true = box27135_9_gram25_right := by decide +kernel

private def box27135_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram25_left.bind (run row27135Orientation.signs 11 0x764060946074706476a2a231325060a952b665a4a694))).map Grid.toRows)
private def box27135_9_gram26_run0 : Option (Grid 12) := box27135_9_gram26_run0Rows.map Grid.ofRows
private theorem box27135_9_gram26_run0_eq : (box27135_9_gram25_left.bind (run row27135Orientation.signs 11 0x764060946074706476a2a231325060a952b665a4a694)) = box27135_9_gram26_run0 := by decide +kernel

private theorem box27135_9_gram26_run : box27135_9_gram25_left.bind (run row27135Orientation.signs 11 0x764060946074706476a2a231325060a952b665a4a694) = box27135_9_gram26_run0 :=
  box27135_9_gram26_run0_eq

def box27135_9_gram26 : Tree 12 := .close 11 0x764060946074706476a2a231325060a952b665a4a694
private theorem box27135_9_gram26_checked : box27135_9_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram26_run (by decide +kernel)

private def box27135_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram25_right.bind (run row27135Orientation.signs 4 0x4296a69463946094))).map Grid.toRows)
private def box27135_9_gram27_run0 : Option (Grid 12) := box27135_9_gram27_run0Rows.map Grid.ofRows
private theorem box27135_9_gram27_run0_eq : (box27135_9_gram25_right.bind (run row27135Orientation.signs 4 0x4296a69463946094)) = box27135_9_gram27_run0 := by decide +kernel

private theorem box27135_9_gram27_run : box27135_9_gram25_right.bind (run row27135Orientation.signs 4 0x4296a69463946094) = box27135_9_gram27_run0 :=
  box27135_9_gram27_run0_eq

private def box27135_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram27_run0 0 0 0 9 (-79803264628647) false).map Grid.toRows)
private def box27135_9_gram27_left : Option (Grid 12) := box27135_9_gram27_leftRows.map Grid.ofRows
private theorem box27135_9_gram27_left_eq : splitChild? row27135Orientation.signs box27135_9_gram27_run0 0 0 0 9 (-79803264628647) false = box27135_9_gram27_left := by decide +kernel

private def box27135_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram27_run0 0 0 0 9 (-79803264628647) true).map Grid.toRows)
private def box27135_9_gram27_right : Option (Grid 12) := box27135_9_gram27_rightRows.map Grid.ofRows
private theorem box27135_9_gram27_right_eq : splitChild? row27135Orientation.signs box27135_9_gram27_run0 0 0 0 9 (-79803264628647) true = box27135_9_gram27_right := by decide +kernel

private def box27135_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram27_left.bind (run row27135Orientation.signs 13 0xa072a23121902130325052b665a370a4a3946394a09493409140))).map Grid.toRows)
private def box27135_9_gram28_run0 : Option (Grid 12) := box27135_9_gram28_run0Rows.map Grid.ofRows
private theorem box27135_9_gram28_run0_eq : (box27135_9_gram27_left.bind (run row27135Orientation.signs 13 0xa072a23121902130325052b665a370a4a3946394a09493409140)) = box27135_9_gram28_run0 := by decide +kernel

private theorem box27135_9_gram28_run : box27135_9_gram27_left.bind (run row27135Orientation.signs 13 0xa072a23121902130325052b665a370a4a3946394a09493409140) = box27135_9_gram28_run0 :=
  box27135_9_gram28_run0_eq

def box27135_9_gram28 : Tree 12 := .close 13 0xa072a23121902130325052b665a370a4a3946394a09493409140
private theorem box27135_9_gram28_checked : box27135_9_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram28_run (by decide +kernel)

private def box27135_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram27_right.bind (run row27135Orientation.signs 23 0x9062604242314290219092503250213052b665a46072509154a03250521052b670a4a09495a365a3509193409140))).map Grid.toRows)
private def box27135_9_gram29_run0 : Option (Grid 12) := box27135_9_gram29_run0Rows.map Grid.ofRows
private theorem box27135_9_gram29_run0_eq : (box27135_9_gram27_right.bind (run row27135Orientation.signs 23 0x9062604242314290219092503250213052b665a46072509154a03250521052b670a4a09495a365a3509193409140)) = box27135_9_gram29_run0 := by decide +kernel

private theorem box27135_9_gram29_run : box27135_9_gram27_right.bind (run row27135Orientation.signs 23 0x9062604242314290219092503250213052b665a46072509154a03250521052b670a4a09495a365a3509193409140) = box27135_9_gram29_run0 :=
  box27135_9_gram29_run0_eq

def box27135_9_gram29 : Tree 12 := .close 23 0x9062604242314290219092503250213052b665a46072509154a03250521052b670a4a09495a365a3509193409140
private theorem box27135_9_gram29_checked : box27135_9_gram29.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box27135_9_gram29_run (by decide +kernel)

def box27135_9_gram27 : Tree 12 := .split 4 0x4296a69463946094 0 9 (-79803264628647) box27135_9_gram28 box27135_9_gram29
private theorem box27135_9_gram27_checked : box27135_9_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram27_run box27135_9_gram27_left_eq box27135_9_gram27_right_eq box27135_9_gram28_checked box27135_9_gram29_checked

def box27135_9_gram25 : Tree 12 := .split 11 0x52105091a14095a3534154a0a394a094934091409310 4 6 (-42471301154686) box27135_9_gram26 box27135_9_gram27
private theorem box27135_9_gram25_checked : box27135_9_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram25_run box27135_9_gram25_left_eq box27135_9_gram25_right_eq box27135_9_gram26_checked box27135_9_gram27_checked

def box27135_9_gram19 : Tree 12 := .split 0 0x0 0 9 (-92155106750392) box27135_9_gram20 box27135_9_gram25
private theorem box27135_9_gram19_checked : box27135_9_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram19_run box27135_9_gram19_left_eq box27135_9_gram19_right_eq box27135_9_gram20_checked box27135_9_gram25_checked

def box27135_9_gram13 : Tree 12 := .split 3 0x504354919140 4 6 (-61625195447457) box27135_9_gram14 box27135_9_gram19
private theorem box27135_9_gram13_checked : box27135_9_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram13_run box27135_9_gram13_left_eq box27135_9_gram13_right_eq box27135_9_gram14_checked box27135_9_gram19_checked

def box27135_9_gram3 : Tree 12 := .split 0 0x0 0 9 (-116858790993882) box27135_9_gram4 box27135_9_gram13
private theorem box27135_9_gram3_checked : box27135_9_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram3_run box27135_9_gram3_left_eq box27135_9_gram3_right_eq box27135_9_gram4_checked box27135_9_gram13_checked

def box27135_9_gram1 : Tree 12 := .split 0 0x0 4 6 (-99932984032999) box27135_9_gram2 box27135_9_gram3
private theorem box27135_9_gram1_checked : box27135_9_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_9_gram1_run box27135_9_gram1_left_eq box27135_9_gram1_right_eq box27135_9_gram2_checked box27135_9_gram3_checked

private def box27135_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091))).map Grid.toRows)
private def box27135_9_gram30_run0 : Option (Grid 12) := box27135_9_gram30_run0Rows.map Grid.ofRows
private theorem box27135_9_gram30_run0_eq : (box27135_9_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091)) = box27135_9_gram30_run0 := by decide +kernel

private def box27135_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram30_run0.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a05490))).map Grid.toRows)
private def box27135_9_gram30_run32 : Option (Grid 12) := box27135_9_gram30_run32Rows.map Grid.ofRows
private theorem box27135_9_gram30_run32_eq : (box27135_9_gram30_run0.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a05490)) = box27135_9_gram30_run32 := by decide +kernel

private def box27135_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram30_run32.bind (run row27135Orientation.signs 12 0x90a5a094a0535341504195a0549090a5a394a094a0535341))).map Grid.toRows)
private def box27135_9_gram30_run64 : Option (Grid 12) := box27135_9_gram30_run64Rows.map Grid.ofRows
private theorem box27135_9_gram30_run64_eq : (box27135_9_gram30_run32.bind (run row27135Orientation.signs 12 0x90a5a094a0535341504195a0549090a5a394a094a0535341)) = box27135_9_gram30_run64 := by decide +kernel

private theorem box27135_9_gram30_run : box27135_9_gram0_right.bind (run row27135Orientation.signs 76 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091) = box27135_9_gram30_run64 :=
  run_from_eq row27135Orientation.signs 32 44 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091 box27135_9_gram30_run0_eq (run_from_eq row27135Orientation.signs 32 12 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a05490 box27135_9_gram30_run32_eq (box27135_9_gram30_run64_eq))

private def box27135_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram30_run64 0 0 4 6 (-99932984032999) false).map Grid.toRows)
private def box27135_9_gram30_left : Option (Grid 12) := box27135_9_gram30_leftRows.map Grid.ofRows
private theorem box27135_9_gram30_left_eq : splitChild? row27135Orientation.signs box27135_9_gram30_run64 0 0 4 6 (-99932984032999) false = box27135_9_gram30_left := by decide +kernel

private def box27135_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_9_gram30_run64 0 0 4 6 (-99932984032999) true).map Grid.toRows)
private def box27135_9_gram30_right : Option (Grid 12) := box27135_9_gram30_rightRows.map Grid.ofRows
private theorem box27135_9_gram30_right_eq : splitChild? row27135Orientation.signs box27135_9_gram30_run64 0 0 4 6 (-99932984032999) true = box27135_9_gram30_right := by decide +kernel

private def box27135_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094))).map Grid.toRows)
private def box27135_9_gram31_run0 : Option (Grid 12) := box27135_9_gram31_run0Rows.map Grid.ofRows
private theorem box27135_9_gram31_run0_eq : (box27135_9_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094)) = box27135_9_gram31_run0 := by decide +kernel

private theorem box27135_9_gram31_run : box27135_9_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094) = box27135_9_gram31_run0 :=
  box27135_9_gram31_run0_eq

def box27135_9_gram31 : Tree 12 := .close 3 0x60a4a6946094
private theorem box27135_9_gram31_checked : box27135_9_gram31.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27135_9_gram31_run (by decide +kernel)

private def box27135_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram30_right.bind (run row27135Orientation.signs 32 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340))).map Grid.toRows)
private def box27135_9_gram32_run0 : Option (Grid 12) := box27135_9_gram32_run0Rows.map Grid.ofRows
private theorem box27135_9_gram32_run0_eq : (box27135_9_gram30_right.bind (run row27135Orientation.signs 32 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340)) = box27135_9_gram32_run0 := by decide +kernel

private def box27135_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram32_run0.bind (run row27135Orientation.signs 32 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a05353415041))).map Grid.toRows)
private def box27135_9_gram32_run32 : Option (Grid 12) := box27135_9_gram32_run32Rows.map Grid.ofRows
private theorem box27135_9_gram32_run32_eq : (box27135_9_gram32_run0.bind (run row27135Orientation.signs 32 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a05353415041)) = box27135_9_gram32_run32 := by decide +kernel

private def box27135_9_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram32_run32.bind (run row27135Orientation.signs 32 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a0549095409340))).map Grid.toRows)
private def box27135_9_gram32_run64 : Option (Grid 12) := box27135_9_gram32_run64Rows.map Grid.ofRows
private theorem box27135_9_gram32_run64_eq : (box27135_9_gram32_run32.bind (run row27135Orientation.signs 32 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a0549095409340)) = box27135_9_gram32_run64 := by decide +kernel

private def box27135_9_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_9_gram32_run64.bind (run row27135Orientation.signs 9 0xa072a2313250a140521050a952b690a5a394))).map Grid.toRows)
private def box27135_9_gram32_run96 : Option (Grid 12) := box27135_9_gram32_run96Rows.map Grid.ofRows
private theorem box27135_9_gram32_run96_eq : (box27135_9_gram32_run64.bind (run row27135Orientation.signs 9 0xa072a2313250a140521050a952b690a5a394)) = box27135_9_gram32_run96 := by decide +kernel

private theorem box27135_9_gram32_run : box27135_9_gram30_right.bind (run row27135Orientation.signs 105 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340) = box27135_9_gram32_run96 :=
  run_from_eq row27135Orientation.signs 32 73 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 box27135_9_gram32_run0_eq (run_from_eq row27135Orientation.signs 32 41 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a05353415041 box27135_9_gram32_run32_eq (run_from_eq row27135Orientation.signs 32 9 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a0549095409340 box27135_9_gram32_run64_eq (box27135_9_gram32_run96_eq)))

def box27135_9_gram32 : Tree 12 := .close 105 0xa072a2313250a140521050a952b690a5a394a094a053534195a0659054909540934050a990a5a394a094a05360725341504195a054909540934050a990a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340
private theorem box27135_9_gram32_checked : box27135_9_gram32.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27135_9_gram32_run (by decide +kernel)

def box27135_9_gram30 : Tree 12 := .split 76 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091 4 6 (-99932984032999) box27135_9_gram31 box27135_9_gram32
private theorem box27135_9_gram30_checked : box27135_9_gram30.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_9_gram30_run box27135_9_gram30_left_eq box27135_9_gram30_right_eq box27135_9_gram31_checked box27135_9_gram32_checked

def box27135_9_gram0 : Tree 12 := .split 10 0x21303210213032102130321064a9a04390412130 0 9 (-67451422506902) box27135_9_gram1 box27135_9_gram30
private theorem box27135_9_gram0_checked : box27135_9_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_9_start = true :=
  Tree.checkToFrom_split_eq box27135_9_gram0_run box27135_9_gram0_left_eq box27135_9_gram0_right_eq box27135_9_gram1_checked box27135_9_gram30_checked

def box27135_9 : CoherenceTree 12 := .box box27135_9_gram0

theorem box27135_9_checked : box27135_9.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27135_9_gram0)
    box27135_9_start_eq box27135_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
