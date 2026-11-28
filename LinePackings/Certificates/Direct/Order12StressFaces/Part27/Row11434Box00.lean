module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11434_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11434_0_start : Option (Grid 12) := box11434_0_startRows.map Grid.ofRows
private theorem box11434_0_start_eq : (some (angleStart row11434Pattern row11434Cuts (203787883138514, 204157319045446))) = box11434_0_start := by decide +kernel

private def box11434_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_start.bind (run row11434Orientation.signs 3 0x213086ba3270))).map Grid.toRows)
private def box11434_0_gram0_run0 : Option (Grid 12) := box11434_0_gram0_run0Rows.map Grid.ofRows
private theorem box11434_0_gram0_run0_eq : (box11434_0_start.bind (run row11434Orientation.signs 3 0x213086ba3270)) = box11434_0_gram0_run0 := by decide +kernel

private theorem box11434_0_gram0_run : box11434_0_start.bind (run row11434Orientation.signs 3 0x213086ba3270) = box11434_0_gram0_run0 :=
  box11434_0_gram0_run0_eq

private def box11434_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram0_run0 0 0 5 6 (108883598559678) false).map Grid.toRows)
private def box11434_0_gram0_left : Option (Grid 12) := box11434_0_gram0_leftRows.map Grid.ofRows
private theorem box11434_0_gram0_left_eq : splitChild? row11434Orientation.signs box11434_0_gram0_run0 0 0 5 6 (108883598559678) false = box11434_0_gram0_left := by decide +kernel

private def box11434_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram0_run0 0 0 5 6 (108883598559678) true).map Grid.toRows)
private def box11434_0_gram0_right : Option (Grid 12) := box11434_0_gram0_rightRows.map Grid.ofRows
private theorem box11434_0_gram0_right_eq : splitChild? row11434Orientation.signs box11434_0_gram0_run0 0 0 5 6 (108883598559678) true = box11434_0_gram0_right := by decide +kernel

private def box11434_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box11434_0_gram1_run0 : Option (Grid 12) := box11434_0_gram1_run0Rows.map Grid.ofRows
private theorem box11434_0_gram1_run0_eq : (box11434_0_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265)) = box11434_0_gram1_run0 := by decide +kernel

private theorem box11434_0_gram1_run : box11434_0_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265) = box11434_0_gram1_run0 :=
  box11434_0_gram1_run0_eq

private def box11434_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram1_run0 0 0 5 9 (103351711889691) false).map Grid.toRows)
private def box11434_0_gram1_left : Option (Grid 12) := box11434_0_gram1_leftRows.map Grid.ofRows
private theorem box11434_0_gram1_left_eq : splitChild? row11434Orientation.signs box11434_0_gram1_run0 0 0 5 9 (103351711889691) false = box11434_0_gram1_left := by decide +kernel

private def box11434_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram1_run0 0 0 5 9 (103351711889691) true).map Grid.toRows)
private def box11434_0_gram1_right : Option (Grid 12) := box11434_0_gram1_rightRows.map Grid.ofRows
private theorem box11434_0_gram1_right_eq : splitChild? row11434Orientation.signs box11434_0_gram1_run0 0 0 5 9 (103351711889691) true = box11434_0_gram1_right := by decide +kernel

private def box11434_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram1_left.bind (run row11434Orientation.signs 12 0x324140312130432032414031213032414320403143204031))).map Grid.toRows)
private def box11434_0_gram2_run0 : Option (Grid 12) := box11434_0_gram2_run0Rows.map Grid.ofRows
private theorem box11434_0_gram2_run0_eq : (box11434_0_gram1_left.bind (run row11434Orientation.signs 12 0x324140312130432032414031213032414320403143204031)) = box11434_0_gram2_run0 := by decide +kernel

private theorem box11434_0_gram2_run : box11434_0_gram1_left.bind (run row11434Orientation.signs 12 0x324140312130432032414031213032414320403143204031) = box11434_0_gram2_run0 :=
  box11434_0_gram2_run0_eq

private def box11434_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram2_run0 0 0 5 6 (61246738316794) false).map Grid.toRows)
private def box11434_0_gram2_left : Option (Grid 12) := box11434_0_gram2_leftRows.map Grid.ofRows
private theorem box11434_0_gram2_left_eq : splitChild? row11434Orientation.signs box11434_0_gram2_run0 0 0 5 6 (61246738316794) false = box11434_0_gram2_left := by decide +kernel

private def box11434_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram2_run0 0 0 5 6 (61246738316794) true).map Grid.toRows)
private def box11434_0_gram2_right : Option (Grid 12) := box11434_0_gram2_rightRows.map Grid.ofRows
private theorem box11434_0_gram2_right_eq : splitChild? row11434Orientation.signs box11434_0_gram2_run0 0 0 5 6 (61246738316794) true = box11434_0_gram2_right := by decide +kernel

private def box11434_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram2_left.bind (run row11434Orientation.signs 32 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320))).map Grid.toRows)
private def box11434_0_gram3_run0 : Option (Grid 12) := box11434_0_gram3_run0Rows.map Grid.ofRows
private theorem box11434_0_gram3_run0_eq : (box11434_0_gram2_left.bind (run row11434Orientation.signs 32 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320)) = box11434_0_gram3_run0 := by decide +kernel

private def box11434_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram3_run0.bind (run row11434Orientation.signs 3 0x318281323241))).map Grid.toRows)
private def box11434_0_gram3_run32 : Option (Grid 12) := box11434_0_gram3_run32Rows.map Grid.ofRows
private theorem box11434_0_gram3_run32_eq : (box11434_0_gram3_run0.bind (run row11434Orientation.signs 3 0x318281323241)) = box11434_0_gram3_run32 := by decide +kernel

private theorem box11434_0_gram3_run : box11434_0_gram2_left.bind (run row11434Orientation.signs 35 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320) = box11434_0_gram3_run32 :=
  run_from_eq row11434Orientation.signs 32 3 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320 box11434_0_gram3_run0_eq (box11434_0_gram3_run32_eq)

def box11434_0_gram3 : Tree 12 := .close 35 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320
private theorem box11434_0_gram3_checked : box11434_0_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_0_gram3_run (by decide +kernel)

private def box11434_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654))).map Grid.toRows)
private def box11434_0_gram4_run0 : Option (Grid 12) := box11434_0_gram4_run0Rows.map Grid.ofRows
private theorem box11434_0_gram4_run0_eq : (box11434_0_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654)) = box11434_0_gram4_run0 := by decide +kernel

private theorem box11434_0_gram4_run : box11434_0_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654) = box11434_0_gram4_run0 :=
  box11434_0_gram4_run0_eq

private def box11434_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram4_run0 0 0 5 9 (58480794981800) false).map Grid.toRows)
private def box11434_0_gram4_left : Option (Grid 12) := box11434_0_gram4_leftRows.map Grid.ofRows
private theorem box11434_0_gram4_left_eq : splitChild? row11434Orientation.signs box11434_0_gram4_run0 0 0 5 9 (58480794981800) false = box11434_0_gram4_left := by decide +kernel

private def box11434_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram4_run0 0 0 5 9 (58480794981800) true).map Grid.toRows)
private def box11434_0_gram4_right : Option (Grid 12) := box11434_0_gram4_rightRows.map Grid.ofRows
private theorem box11434_0_gram4_right_eq : splitChild? row11434Orientation.signs box11434_0_gram4_run0 0 0 5 9 (58480794981800) true = box11434_0_gram4_right := by decide +kernel

private def box11434_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram4_left.bind (run row11434Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241))).map Grid.toRows)
private def box11434_0_gram5_run0 : Option (Grid 12) := box11434_0_gram5_run0Rows.map Grid.ofRows
private theorem box11434_0_gram5_run0_eq : (box11434_0_gram4_left.bind (run row11434Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241)) = box11434_0_gram5_run0 := by decide +kernel

private theorem box11434_0_gram5_run : box11434_0_gram4_left.bind (run row11434Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241) = box11434_0_gram5_run0 :=
  box11434_0_gram5_run0_eq

private def box11434_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram5_run0 0 0 5 6 (85065168438236) false).map Grid.toRows)
private def box11434_0_gram5_left : Option (Grid 12) := box11434_0_gram5_leftRows.map Grid.ofRows
private theorem box11434_0_gram5_left_eq : splitChild? row11434Orientation.signs box11434_0_gram5_run0 0 0 5 6 (85065168438236) false = box11434_0_gram5_left := by decide +kernel

private def box11434_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram5_run0 0 0 5 6 (85065168438236) true).map Grid.toRows)
private def box11434_0_gram5_right : Option (Grid 12) := box11434_0_gram5_rightRows.map Grid.ofRows
private theorem box11434_0_gram5_right_eq : splitChild? row11434Orientation.signs box11434_0_gram5_run0 0 0 5 6 (85065168438236) true = box11434_0_gram5_right := by decide +kernel

private def box11434_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram5_left.bind (run row11434Orientation.signs 28 0x87a5a7958592a982a7829782873282312130321021838172324121304320a965a952324140312130432082baa26542653241403121304320))).map Grid.toRows)
private def box11434_0_gram6_run0 : Option (Grid 12) := box11434_0_gram6_run0Rows.map Grid.ofRows
private theorem box11434_0_gram6_run0_eq : (box11434_0_gram5_left.bind (run row11434Orientation.signs 28 0x87a5a7958592a982a7829782873282312130321021838172324121304320a965a952324140312130432082baa26542653241403121304320)) = box11434_0_gram6_run0 := by decide +kernel

private theorem box11434_0_gram6_run : box11434_0_gram5_left.bind (run row11434Orientation.signs 28 0x87a5a7958592a982a7829782873282312130321021838172324121304320a965a952324140312130432082baa26542653241403121304320) = box11434_0_gram6_run0 :=
  box11434_0_gram6_run0_eq

def box11434_0_gram6 : Tree 12 := .close 28 0x87a5a7958592a982a7829782873282312130321021838172324121304320a965a952324140312130432082baa26542653241403121304320
private theorem box11434_0_gram6_checked : box11434_0_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box11434_0_gram6_run (by decide +kernel)

private def box11434_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram5_right.bind (run row11434Orientation.signs 18 0x3120218381723241823021304320324140312130432082bab276a2654265765432412130))).map Grid.toRows)
private def box11434_0_gram7_run0 : Option (Grid 12) := box11434_0_gram7_run0Rows.map Grid.ofRows
private theorem box11434_0_gram7_run0_eq : (box11434_0_gram5_right.bind (run row11434Orientation.signs 18 0x3120218381723241823021304320324140312130432082bab276a2654265765432412130)) = box11434_0_gram7_run0 := by decide +kernel

private theorem box11434_0_gram7_run : box11434_0_gram5_right.bind (run row11434Orientation.signs 18 0x3120218381723241823021304320324140312130432082bab276a2654265765432412130) = box11434_0_gram7_run0 :=
  box11434_0_gram7_run0_eq

def box11434_0_gram7 : Tree 12 := .close 18 0x3120218381723241823021304320324140312130432082bab276a2654265765432412130
private theorem box11434_0_gram7_checked : box11434_0_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box11434_0_gram7_run (by decide +kernel)

def box11434_0_gram5 : Tree 12 := .split 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241 5 6 (85065168438236) box11434_0_gram6 box11434_0_gram7
private theorem box11434_0_gram5_checked : box11434_0_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_0_gram5_run box11434_0_gram5_left_eq box11434_0_gram5_right_eq box11434_0_gram6_checked box11434_0_gram7_checked

private def box11434_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram4_right.bind (run row11434Orientation.signs 2 0x82953241))).map Grid.toRows)
private def box11434_0_gram8_run0 : Option (Grid 12) := box11434_0_gram8_run0Rows.map Grid.ofRows
private theorem box11434_0_gram8_run0_eq : (box11434_0_gram4_right.bind (run row11434Orientation.signs 2 0x82953241)) = box11434_0_gram8_run0 := by decide +kernel

private theorem box11434_0_gram8_run : box11434_0_gram4_right.bind (run row11434Orientation.signs 2 0x82953241) = box11434_0_gram8_run0 :=
  box11434_0_gram8_run0_eq

private def box11434_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram8_run0 0 0 5 6 (85065168438236) false).map Grid.toRows)
private def box11434_0_gram8_left : Option (Grid 12) := box11434_0_gram8_leftRows.map Grid.ofRows
private theorem box11434_0_gram8_left_eq : splitChild? row11434Orientation.signs box11434_0_gram8_run0 0 0 5 6 (85065168438236) false = box11434_0_gram8_left := by decide +kernel

private def box11434_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram8_run0 0 0 5 6 (85065168438236) true).map Grid.toRows)
private def box11434_0_gram8_right : Option (Grid 12) := box11434_0_gram8_rightRows.map Grid.ofRows
private theorem box11434_0_gram8_right_eq : splitChild? row11434Orientation.signs box11434_0_gram8_run0 0 0 5 6 (85065168438236) true = box11434_0_gram8_right := by decide +kernel

private def box11434_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram8_left.bind (run row11434Orientation.signs 23 0x83212130321021838132823121303210218381723241214021304320324140312130432082baa265426532412130))).map Grid.toRows)
private def box11434_0_gram9_run0 : Option (Grid 12) := box11434_0_gram9_run0Rows.map Grid.ofRows
private theorem box11434_0_gram9_run0_eq : (box11434_0_gram8_left.bind (run row11434Orientation.signs 23 0x83212130321021838132823121303210218381723241214021304320324140312130432082baa265426532412130)) = box11434_0_gram9_run0 := by decide +kernel

private theorem box11434_0_gram9_run : box11434_0_gram8_left.bind (run row11434Orientation.signs 23 0x83212130321021838132823121303210218381723241214021304320324140312130432082baa265426532412130) = box11434_0_gram9_run0 :=
  box11434_0_gram9_run0_eq

def box11434_0_gram9 : Tree 12 := .close 23 0x83212130321021838132823121303210218381723241214021304320324140312130432082baa265426532412130
private theorem box11434_0_gram9_checked : box11434_0_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box11434_0_gram9_run (by decide +kernel)

private def box11434_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram8_right.bind (run row11434Orientation.signs 17 0x8231213032102183817232412130432082bab276a265426576543241403121304320))).map Grid.toRows)
private def box11434_0_gram10_run0 : Option (Grid 12) := box11434_0_gram10_run0Rows.map Grid.ofRows
private theorem box11434_0_gram10_run0_eq : (box11434_0_gram8_right.bind (run row11434Orientation.signs 17 0x8231213032102183817232412130432082bab276a265426576543241403121304320)) = box11434_0_gram10_run0 := by decide +kernel

private theorem box11434_0_gram10_run : box11434_0_gram8_right.bind (run row11434Orientation.signs 17 0x8231213032102183817232412130432082bab276a265426576543241403121304320) = box11434_0_gram10_run0 :=
  box11434_0_gram10_run0_eq

def box11434_0_gram10 : Tree 12 := .close 17 0x8231213032102183817232412130432082bab276a265426576543241403121304320
private theorem box11434_0_gram10_checked : box11434_0_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box11434_0_gram10_run (by decide +kernel)

def box11434_0_gram8 : Tree 12 := .split 2 0x82953241 5 6 (85065168438236) box11434_0_gram9 box11434_0_gram10
private theorem box11434_0_gram8_checked : box11434_0_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_0_gram8_run box11434_0_gram8_left_eq box11434_0_gram8_right_eq box11434_0_gram9_checked box11434_0_gram10_checked

def box11434_0_gram4 : Tree 12 := .split 4 0x42a6b276a2657654 5 9 (58480794981800) box11434_0_gram5 box11434_0_gram8
private theorem box11434_0_gram4_checked : box11434_0_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_0_gram4_run box11434_0_gram4_left_eq box11434_0_gram4_right_eq box11434_0_gram5_checked box11434_0_gram8_checked

def box11434_0_gram2 : Tree 12 := .split 12 0x324140312130432032414031213032414320403143204031 5 6 (61246738316794) box11434_0_gram3 box11434_0_gram4
private theorem box11434_0_gram2_checked : box11434_0_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_0_gram2_run box11434_0_gram2_left_eq box11434_0_gram2_right_eq box11434_0_gram3_checked box11434_0_gram4_checked

private def box11434_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram1_right.bind (run row11434Orientation.signs 12 0x403143203241403121304320324140314320403143204031))).map Grid.toRows)
private def box11434_0_gram11_run0 : Option (Grid 12) := box11434_0_gram11_run0Rows.map Grid.ofRows
private theorem box11434_0_gram11_run0_eq : (box11434_0_gram1_right.bind (run row11434Orientation.signs 12 0x403143203241403121304320324140314320403143204031)) = box11434_0_gram11_run0 := by decide +kernel

private theorem box11434_0_gram11_run : box11434_0_gram1_right.bind (run row11434Orientation.signs 12 0x403143203241403121304320324140314320403143204031) = box11434_0_gram11_run0 :=
  box11434_0_gram11_run0_eq

private def box11434_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram11_run0 0 0 5 6 (61246738316794) false).map Grid.toRows)
private def box11434_0_gram11_left : Option (Grid 12) := box11434_0_gram11_leftRows.map Grid.ofRows
private theorem box11434_0_gram11_left_eq : splitChild? row11434Orientation.signs box11434_0_gram11_run0 0 0 5 6 (61246738316794) false = box11434_0_gram11_left := by decide +kernel

private def box11434_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram11_run0 0 0 5 6 (61246738316794) true).map Grid.toRows)
private def box11434_0_gram11_right : Option (Grid 12) := box11434_0_gram11_rightRows.map Grid.ofRows
private theorem box11434_0_gram11_right_eq : splitChild? row11434Orientation.signs box11434_0_gram11_run0 0 0 5 6 (61246738316794) true = box11434_0_gram11_right := by decide +kernel

private def box11434_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram11_left.bind (run row11434Orientation.signs 32 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320))).map Grid.toRows)
private def box11434_0_gram12_run0 : Option (Grid 12) := box11434_0_gram12_run0Rows.map Grid.ofRows
private theorem box11434_0_gram12_run0_eq : (box11434_0_gram11_left.bind (run row11434Orientation.signs 32 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320)) = box11434_0_gram12_run0 := by decide +kernel

private def box11434_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram12_run0.bind (run row11434Orientation.signs 3 0x318281323241))).map Grid.toRows)
private def box11434_0_gram12_run32 : Option (Grid 12) := box11434_0_gram12_run32Rows.map Grid.ofRows
private theorem box11434_0_gram12_run32_eq : (box11434_0_gram12_run0.bind (run row11434Orientation.signs 3 0x318281323241)) = box11434_0_gram12_run32 := by decide +kernel

private theorem box11434_0_gram12_run : box11434_0_gram11_left.bind (run row11434Orientation.signs 35 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320) = box11434_0_gram12_run32 :=
  run_from_eq row11434Orientation.signs 32 3 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320 box11434_0_gram12_run0_eq (box11434_0_gram12_run32_eq)

def box11434_0_gram12 : Tree 12 := .close 35 0x3182813232418231213043208120321082bab2764265218376a265a28172324140312130432082bab276a265426576a265a2324140312130432042a6a2653241403121304320
private theorem box11434_0_gram12_checked : box11434_0_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box11434_0_gram12_run (by decide +kernel)

private def box11434_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram11_right.bind (run row11434Orientation.signs 12 0x82ba97b676b997b6b2765194879276b982a6869582959765))).map Grid.toRows)
private def box11434_0_gram13_run0 : Option (Grid 12) := box11434_0_gram13_run0Rows.map Grid.ofRows
private theorem box11434_0_gram13_run0_eq : (box11434_0_gram11_right.bind (run row11434Orientation.signs 12 0x82ba97b676b997b6b2765194879276b982a6869582959765)) = box11434_0_gram13_run0 := by decide +kernel

private theorem box11434_0_gram13_run : box11434_0_gram11_right.bind (run row11434Orientation.signs 12 0x82ba97b676b997b6b2765194879276b982a6869582959765) = box11434_0_gram13_run0 :=
  box11434_0_gram13_run0_eq

private def box11434_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram13_run0 0 0 5 9 (140547456604610) false).map Grid.toRows)
private def box11434_0_gram13_left : Option (Grid 12) := box11434_0_gram13_leftRows.map Grid.ofRows
private theorem box11434_0_gram13_left_eq : splitChild? row11434Orientation.signs box11434_0_gram13_run0 0 0 5 9 (140547456604610) false = box11434_0_gram13_left := by decide +kernel

private def box11434_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram13_run0 0 0 5 9 (140547456604610) true).map Grid.toRows)
private def box11434_0_gram13_right : Option (Grid 12) := box11434_0_gram13_rightRows.map Grid.ofRows
private theorem box11434_0_gram13_right_eq : splitChild? row11434Orientation.signs box11434_0_gram13_run0 0 0 5 9 (140547456604610) true = box11434_0_gram13_right := by decide +kernel

private def box11434_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram13_left.bind (run row11434Orientation.signs 7 0x76b997b6324140312130432076b9))).map Grid.toRows)
private def box11434_0_gram14_run0 : Option (Grid 12) := box11434_0_gram14_run0Rows.map Grid.ofRows
private theorem box11434_0_gram14_run0_eq : (box11434_0_gram13_left.bind (run row11434Orientation.signs 7 0x76b997b6324140312130432076b9)) = box11434_0_gram14_run0 := by decide +kernel

private theorem box11434_0_gram14_run : box11434_0_gram13_left.bind (run row11434Orientation.signs 7 0x76b997b6324140312130432076b9) = box11434_0_gram14_run0 :=
  box11434_0_gram14_run0_eq

private def box11434_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram14_run0 0 0 5 6 (85065168438236) false).map Grid.toRows)
private def box11434_0_gram14_left : Option (Grid 12) := box11434_0_gram14_leftRows.map Grid.ofRows
private theorem box11434_0_gram14_left_eq : splitChild? row11434Orientation.signs box11434_0_gram14_run0 0 0 5 6 (85065168438236) false = box11434_0_gram14_left := by decide +kernel

private def box11434_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram14_run0 0 0 5 6 (85065168438236) true).map Grid.toRows)
private def box11434_0_gram14_right : Option (Grid 12) := box11434_0_gram14_rightRows.map Grid.ofRows
private theorem box11434_0_gram14_right_eq : splitChild? row11434Orientation.signs box11434_0_gram14_run0 0 0 5 6 (85065168438236) true = box11434_0_gram14_right := by decide +kernel

private def box11434_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram14_left.bind (run row11434Orientation.signs 30 0x3182813282312130321082bab276218332412130432082ba76b997b6b2768172324140312130432082ba76b997b69765a26542653241403121304320))).map Grid.toRows)
private def box11434_0_gram15_run0 : Option (Grid 12) := box11434_0_gram15_run0Rows.map Grid.ofRows
private theorem box11434_0_gram15_run0_eq : (box11434_0_gram14_left.bind (run row11434Orientation.signs 30 0x3182813282312130321082bab276218332412130432082ba76b997b6b2768172324140312130432082ba76b997b69765a26542653241403121304320)) = box11434_0_gram15_run0 := by decide +kernel

private theorem box11434_0_gram15_run : box11434_0_gram14_left.bind (run row11434Orientation.signs 30 0x3182813282312130321082bab276218332412130432082ba76b997b6b2768172324140312130432082ba76b997b69765a26542653241403121304320) = box11434_0_gram15_run0 :=
  box11434_0_gram15_run0_eq

def box11434_0_gram15 : Tree 12 := .close 30 0x3182813282312130321082bab276218332412130432082ba76b997b6b2768172324140312130432082ba76b997b69765a26542653241403121304320
private theorem box11434_0_gram15_checked : box11434_0_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box11434_0_gram15_run (by decide +kernel)

private def box11434_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram14_right.bind (run row11434Orientation.signs 9 0x82312130321021838172324182baa2654265))).map Grid.toRows)
private def box11434_0_gram16_run0 : Option (Grid 12) := box11434_0_gram16_run0Rows.map Grid.ofRows
private theorem box11434_0_gram16_run0_eq : (box11434_0_gram14_right.bind (run row11434Orientation.signs 9 0x82312130321021838172324182baa2654265)) = box11434_0_gram16_run0 := by decide +kernel

private theorem box11434_0_gram16_run : box11434_0_gram14_right.bind (run row11434Orientation.signs 9 0x82312130321021838172324182baa2654265) = box11434_0_gram16_run0 :=
  box11434_0_gram16_run0_eq

def box11434_0_gram16 : Tree 12 := .close 9 0x82312130321021838172324182baa2654265
private theorem box11434_0_gram16_checked : box11434_0_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box11434_0_gram16_run (by decide +kernel)

def box11434_0_gram14 : Tree 12 := .split 7 0x76b997b6324140312130432076b9 5 6 (85065168438236) box11434_0_gram15 box11434_0_gram16
private theorem box11434_0_gram14_checked : box11434_0_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box11434_0_gram14_run box11434_0_gram14_left_eq box11434_0_gram14_right_eq box11434_0_gram15_checked box11434_0_gram16_checked

private def box11434_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram13_right.bind (run row11434Orientation.signs 11 0x91755194915451838592539295829172817297522130))).map Grid.toRows)
private def box11434_0_gram17_run0 : Option (Grid 12) := box11434_0_gram17_run0Rows.map Grid.ofRows
private theorem box11434_0_gram17_run0_eq : (box11434_0_gram13_right.bind (run row11434Orientation.signs 11 0x91755194915451838592539295829172817297522130)) = box11434_0_gram17_run0 := by decide +kernel

private theorem box11434_0_gram17_run : box11434_0_gram13_right.bind (run row11434Orientation.signs 11 0x91755194915451838592539295829172817297522130) = box11434_0_gram17_run0 :=
  box11434_0_gram17_run0_eq

def box11434_0_gram17 : Tree 12 := .close 11 0x91755194915451838592539295829172817297522130
private theorem box11434_0_gram17_checked : box11434_0_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box11434_0_gram17_run (by decide +kernel)

def box11434_0_gram13 : Tree 12 := .split 12 0x82ba97b676b997b6b2765194879276b982a6869582959765 5 9 (140547456604610) box11434_0_gram14 box11434_0_gram17
private theorem box11434_0_gram13_checked : box11434_0_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box11434_0_gram13_run box11434_0_gram13_left_eq box11434_0_gram13_right_eq box11434_0_gram14_checked box11434_0_gram17_checked

def box11434_0_gram11 : Tree 12 := .split 12 0x403143203241403121304320324140314320403143204031 5 6 (61246738316794) box11434_0_gram12 box11434_0_gram13
private theorem box11434_0_gram11_checked : box11434_0_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_0_gram11_run box11434_0_gram11_left_eq box11434_0_gram11_right_eq box11434_0_gram12_checked box11434_0_gram13_checked

def box11434_0_gram1 : Tree 12 := .split 3 0x82a642a6a265 5 9 (103351711889691) box11434_0_gram2 box11434_0_gram11
private theorem box11434_0_gram1_checked : box11434_0_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_0_gram1_run box11434_0_gram1_left_eq box11434_0_gram1_right_eq box11434_0_gram2_checked box11434_0_gram11_checked

private def box11434_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram0_right.bind (run row11434Orientation.signs 3 0xb27695647654))).map Grid.toRows)
private def box11434_0_gram18_run0 : Option (Grid 12) := box11434_0_gram18_run0Rows.map Grid.ofRows
private theorem box11434_0_gram18_run0_eq : (box11434_0_gram0_right.bind (run row11434Orientation.signs 3 0xb27695647654)) = box11434_0_gram18_run0 := by decide +kernel

private theorem box11434_0_gram18_run : box11434_0_gram0_right.bind (run row11434Orientation.signs 3 0xb27695647654) = box11434_0_gram18_run0 :=
  box11434_0_gram18_run0_eq

private def box11434_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram18_run0 0 0 5 9 (77580387341304) false).map Grid.toRows)
private def box11434_0_gram18_left : Option (Grid 12) := box11434_0_gram18_leftRows.map Grid.ofRows
private theorem box11434_0_gram18_left_eq : splitChild? row11434Orientation.signs box11434_0_gram18_run0 0 0 5 9 (77580387341304) false = box11434_0_gram18_left := by decide +kernel

private def box11434_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram18_run0 0 0 5 9 (77580387341304) true).map Grid.toRows)
private def box11434_0_gram18_right : Option (Grid 12) := box11434_0_gram18_rightRows.map Grid.ofRows
private theorem box11434_0_gram18_right_eq : splitChild? row11434Orientation.signs box11434_0_gram18_run0 0 0 5 9 (77580387341304) true = box11434_0_gram18_right := by decide +kernel

private def box11434_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram18_left.bind (run row11434Orientation.signs 2 0x65b98295))).map Grid.toRows)
private def box11434_0_gram19_run0 : Option (Grid 12) := box11434_0_gram19_run0Rows.map Grid.ofRows
private theorem box11434_0_gram19_run0_eq : (box11434_0_gram18_left.bind (run row11434Orientation.signs 2 0x65b98295)) = box11434_0_gram19_run0 := by decide +kernel

private theorem box11434_0_gram19_run : box11434_0_gram18_left.bind (run row11434Orientation.signs 2 0x65b98295) = box11434_0_gram19_run0 :=
  box11434_0_gram19_run0_eq

private def box11434_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram19_run0 0 0 5 6 (147102096241197) false).map Grid.toRows)
private def box11434_0_gram19_left : Option (Grid 12) := box11434_0_gram19_leftRows.map Grid.ofRows
private theorem box11434_0_gram19_left_eq : splitChild? row11434Orientation.signs box11434_0_gram19_run0 0 0 5 6 (147102096241197) false = box11434_0_gram19_left := by decide +kernel

private def box11434_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram19_run0 0 0 5 6 (147102096241197) true).map Grid.toRows)
private def box11434_0_gram19_right : Option (Grid 12) := box11434_0_gram19_rightRows.map Grid.ofRows
private theorem box11434_0_gram19_right_eq : splitChild? row11434Orientation.signs box11434_0_gram19_run0 0 0 5 6 (147102096241197) true = box11434_0_gram19_right := by decide +kernel

private def box11434_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram19_left.bind (run row11434Orientation.signs 5 0x4031437182a67465a265))).map Grid.toRows)
private def box11434_0_gram20_run0 : Option (Grid 12) := box11434_0_gram20_run0Rows.map Grid.ofRows
private theorem box11434_0_gram20_run0_eq : (box11434_0_gram19_left.bind (run row11434Orientation.signs 5 0x4031437182a67465a265)) = box11434_0_gram20_run0 := by decide +kernel

private theorem box11434_0_gram20_run : box11434_0_gram19_left.bind (run row11434Orientation.signs 5 0x4031437182a67465a265) = box11434_0_gram20_run0 :=
  box11434_0_gram20_run0_eq

private def box11434_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram20_run0 0 0 5 9 (45595132707607) false).map Grid.toRows)
private def box11434_0_gram20_left : Option (Grid 12) := box11434_0_gram20_leftRows.map Grid.ofRows
private theorem box11434_0_gram20_left_eq : splitChild? row11434Orientation.signs box11434_0_gram20_run0 0 0 5 9 (45595132707607) false = box11434_0_gram20_left := by decide +kernel

private def box11434_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram20_run0 0 0 5 9 (45595132707607) true).map Grid.toRows)
private def box11434_0_gram20_right : Option (Grid 12) := box11434_0_gram20_rightRows.map Grid.ofRows
private theorem box11434_0_gram20_right_eq : splitChild? row11434Orientation.signs box11434_0_gram20_run0 0 0 5 9 (45595132707607) true = box11434_0_gram20_right := by decide +kernel

private def box11434_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram20_left.bind (run row11434Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11434_0_gram21_run0 : Option (Grid 12) := box11434_0_gram21_run0Rows.map Grid.ofRows
private theorem box11434_0_gram21_run0_eq : (box11434_0_gram20_left.bind (run row11434Orientation.signs 1 0x8295)) = box11434_0_gram21_run0 := by decide +kernel

private theorem box11434_0_gram21_run : box11434_0_gram20_left.bind (run row11434Orientation.signs 1 0x8295) = box11434_0_gram21_run0 :=
  box11434_0_gram21_run0_eq

private def box11434_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram21_run0 0 0 5 6 (127992847400437) false).map Grid.toRows)
private def box11434_0_gram21_left : Option (Grid 12) := box11434_0_gram21_leftRows.map Grid.ofRows
private theorem box11434_0_gram21_left_eq : splitChild? row11434Orientation.signs box11434_0_gram21_run0 0 0 5 6 (127992847400437) false = box11434_0_gram21_left := by decide +kernel

private def box11434_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram21_run0 0 0 5 6 (127992847400437) true).map Grid.toRows)
private def box11434_0_gram21_right : Option (Grid 12) := box11434_0_gram21_rightRows.map Grid.ofRows
private theorem box11434_0_gram21_right_eq : splitChild? row11434Orientation.signs box11434_0_gram21_run0 0 0 5 6 (127992847400437) true = box11434_0_gram21_right := by decide +kernel

private def box11434_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram21_left.bind (run row11434Orientation.signs 13 0x873232418721213043204265879232413280432082ba42a6a265))).map Grid.toRows)
private def box11434_0_gram22_run0 : Option (Grid 12) := box11434_0_gram22_run0Rows.map Grid.ofRows
private theorem box11434_0_gram22_run0_eq : (box11434_0_gram21_left.bind (run row11434Orientation.signs 13 0x873232418721213043204265879232413280432082ba42a6a265)) = box11434_0_gram22_run0 := by decide +kernel

private theorem box11434_0_gram22_run : box11434_0_gram21_left.bind (run row11434Orientation.signs 13 0x873232418721213043204265879232413280432082ba42a6a265) = box11434_0_gram22_run0 :=
  box11434_0_gram22_run0_eq

def box11434_0_gram22 : Tree 12 := .close 13 0x873232418721213043204265879232413280432082ba42a6a265
private theorem box11434_0_gram22_checked : box11434_0_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box11434_0_gram22_run (by decide +kernel)

private def box11434_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram21_right.bind (run row11434Orientation.signs 9 0x87323241872121304320328082ba42a6a265))).map Grid.toRows)
private def box11434_0_gram23_run0 : Option (Grid 12) := box11434_0_gram23_run0Rows.map Grid.ofRows
private theorem box11434_0_gram23_run0_eq : (box11434_0_gram21_right.bind (run row11434Orientation.signs 9 0x87323241872121304320328082ba42a6a265)) = box11434_0_gram23_run0 := by decide +kernel

private theorem box11434_0_gram23_run : box11434_0_gram21_right.bind (run row11434Orientation.signs 9 0x87323241872121304320328082ba42a6a265) = box11434_0_gram23_run0 :=
  box11434_0_gram23_run0_eq

def box11434_0_gram23 : Tree 12 := .close 9 0x87323241872121304320328082ba42a6a265
private theorem box11434_0_gram23_checked : box11434_0_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box11434_0_gram23_run (by decide +kernel)

def box11434_0_gram21 : Tree 12 := .split 1 0x8295 5 6 (127992847400437) box11434_0_gram22 box11434_0_gram23
private theorem box11434_0_gram21_checked : box11434_0_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_0_gram21_run box11434_0_gram21_left_eq box11434_0_gram21_right_eq box11434_0_gram22_checked box11434_0_gram23_checked

private def box11434_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram20_right.bind (run row11434Orientation.signs 3 0x82ba82959765))).map Grid.toRows)
private def box11434_0_gram24_run0 : Option (Grid 12) := box11434_0_gram24_run0Rows.map Grid.ofRows
private theorem box11434_0_gram24_run0_eq : (box11434_0_gram20_right.bind (run row11434Orientation.signs 3 0x82ba82959765)) = box11434_0_gram24_run0 := by decide +kernel

private theorem box11434_0_gram24_run : box11434_0_gram20_right.bind (run row11434Orientation.signs 3 0x82ba82959765) = box11434_0_gram24_run0 :=
  box11434_0_gram24_run0_eq

private def box11434_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram24_run0 0 0 5 6 (127992847400437) false).map Grid.toRows)
private def box11434_0_gram24_left : Option (Grid 12) := box11434_0_gram24_leftRows.map Grid.ofRows
private theorem box11434_0_gram24_left_eq : splitChild? row11434Orientation.signs box11434_0_gram24_run0 0 0 5 6 (127992847400437) false = box11434_0_gram24_left := by decide +kernel

private def box11434_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_0_gram24_run0 0 0 5 6 (127992847400437) true).map Grid.toRows)
private def box11434_0_gram24_right : Option (Grid 12) := box11434_0_gram24_rightRows.map Grid.ofRows
private theorem box11434_0_gram24_right_eq : splitChild? row11434Orientation.signs box11434_0_gram24_run0 0 0 5 6 (127992847400437) true = box11434_0_gram24_right := by decide +kernel

private def box11434_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram24_left.bind (run row11434Orientation.signs 10 0x31202183817232413280432082ba42a6a2658792))).map Grid.toRows)
private def box11434_0_gram25_run0 : Option (Grid 12) := box11434_0_gram25_run0Rows.map Grid.ofRows
private theorem box11434_0_gram25_run0_eq : (box11434_0_gram24_left.bind (run row11434Orientation.signs 10 0x31202183817232413280432082ba42a6a2658792)) = box11434_0_gram25_run0 := by decide +kernel

private theorem box11434_0_gram25_run : box11434_0_gram24_left.bind (run row11434Orientation.signs 10 0x31202183817232413280432082ba42a6a2658792) = box11434_0_gram25_run0 :=
  box11434_0_gram25_run0_eq

def box11434_0_gram25 : Tree 12 := .close 10 0x31202183817232413280432082ba42a6a2658792
private theorem box11434_0_gram25_checked : box11434_0_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box11434_0_gram25_run (by decide +kernel)

private def box11434_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram24_right.bind (run row11434Orientation.signs 16 0x8065508286726052872185ba82ba50b885a6b596b2768695a265817250627652))).map Grid.toRows)
private def box11434_0_gram26_run0 : Option (Grid 12) := box11434_0_gram26_run0Rows.map Grid.ofRows
private theorem box11434_0_gram26_run0_eq : (box11434_0_gram24_right.bind (run row11434Orientation.signs 16 0x8065508286726052872185ba82ba50b885a6b596b2768695a265817250627652)) = box11434_0_gram26_run0 := by decide +kernel

private theorem box11434_0_gram26_run : box11434_0_gram24_right.bind (run row11434Orientation.signs 16 0x8065508286726052872185ba82ba50b885a6b596b2768695a265817250627652) = box11434_0_gram26_run0 :=
  box11434_0_gram26_run0_eq

def box11434_0_gram26 : Tree 12 := .close 16 0x8065508286726052872185ba82ba50b885a6b596b2768695a265817250627652
private theorem box11434_0_gram26_checked : box11434_0_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box11434_0_gram26_run (by decide +kernel)

def box11434_0_gram24 : Tree 12 := .split 3 0x82ba82959765 5 6 (127992847400437) box11434_0_gram25 box11434_0_gram26
private theorem box11434_0_gram24_checked : box11434_0_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box11434_0_gram24_run box11434_0_gram24_left_eq box11434_0_gram24_right_eq box11434_0_gram25_checked box11434_0_gram26_checked

def box11434_0_gram20 : Tree 12 := .split 5 0x4031437182a67465a265 5 9 (45595132707607) box11434_0_gram21 box11434_0_gram24
private theorem box11434_0_gram20_checked : box11434_0_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box11434_0_gram20_run box11434_0_gram20_left_eq box11434_0_gram20_right_eq box11434_0_gram21_checked box11434_0_gram24_checked

private def box11434_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram19_right.bind (run row11434Orientation.signs 9 0x3120218787928721328082ba82a69765a265))).map Grid.toRows)
private def box11434_0_gram27_run0 : Option (Grid 12) := box11434_0_gram27_run0Rows.map Grid.ofRows
private theorem box11434_0_gram27_run0_eq : (box11434_0_gram19_right.bind (run row11434Orientation.signs 9 0x3120218787928721328082ba82a69765a265)) = box11434_0_gram27_run0 := by decide +kernel

private theorem box11434_0_gram27_run : box11434_0_gram19_right.bind (run row11434Orientation.signs 9 0x3120218787928721328082ba82a69765a265) = box11434_0_gram27_run0 :=
  box11434_0_gram27_run0_eq

def box11434_0_gram27 : Tree 12 := .close 9 0x3120218787928721328082ba82a69765a265
private theorem box11434_0_gram27_checked : box11434_0_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box11434_0_gram27_run (by decide +kernel)

def box11434_0_gram19 : Tree 12 := .split 2 0x65b98295 5 6 (147102096241197) box11434_0_gram20 box11434_0_gram27
private theorem box11434_0_gram19_checked : box11434_0_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box11434_0_gram19_run box11434_0_gram19_left_eq box11434_0_gram19_right_eq box11434_0_gram20_checked box11434_0_gram27_checked

private def box11434_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_0_gram18_right.bind (run row11434Orientation.signs 20 0x82312130321082ba2187b276a2658792817282ba87b976b965b9a2b882a6869582959765a2656592))).map Grid.toRows)
private def box11434_0_gram28_run0 : Option (Grid 12) := box11434_0_gram28_run0Rows.map Grid.ofRows
private theorem box11434_0_gram28_run0_eq : (box11434_0_gram18_right.bind (run row11434Orientation.signs 20 0x82312130321082ba2187b276a2658792817282ba87b976b965b9a2b882a6869582959765a2656592)) = box11434_0_gram28_run0 := by decide +kernel

private theorem box11434_0_gram28_run : box11434_0_gram18_right.bind (run row11434Orientation.signs 20 0x82312130321082ba2187b276a2658792817282ba87b976b965b9a2b882a6869582959765a2656592) = box11434_0_gram28_run0 :=
  box11434_0_gram28_run0_eq

def box11434_0_gram28 : Tree 12 := .close 20 0x82312130321082ba2187b276a2658792817282ba87b976b965b9a2b882a6869582959765a2656592
private theorem box11434_0_gram28_checked : box11434_0_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box11434_0_gram28_run (by decide +kernel)

def box11434_0_gram18 : Tree 12 := .split 3 0xb27695647654 5 9 (77580387341304) box11434_0_gram19 box11434_0_gram28
private theorem box11434_0_gram18_checked : box11434_0_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_0_gram18_run box11434_0_gram18_left_eq box11434_0_gram18_right_eq box11434_0_gram19_checked box11434_0_gram28_checked

def box11434_0_gram0 : Tree 12 := .split 3 0x213086ba3270 5 6 (108883598559678) box11434_0_gram1 box11434_0_gram18
private theorem box11434_0_gram0_checked : box11434_0_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_0_start = true :=
  Tree.checkToFrom_split_eq box11434_0_gram0_run box11434_0_gram0_left_eq box11434_0_gram0_right_eq box11434_0_gram1_checked box11434_0_gram18_checked

def box11434_0 : CoherenceTree 12 := .box box11434_0_gram0

theorem box11434_0_checked : box11434_0.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11434_0_gram0)
    box11434_0_start_eq box11434_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
