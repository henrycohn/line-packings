module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.Bounds

/-! # Gram checks for row 21932 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21932_9_gram1_run0 : Option (Grid 12) := box21932_9_gram1_run0Rows.map Grid.ofRows
private theorem box21932_9_gram1_run0_eq : (box21932_9_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210215321303210215321303210)) = box21932_9_gram1_run0 := by decide +kernel

private theorem box21932_9_gram1_run : box21932_9_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210215321303210215321303210) = box21932_9_gram1_run0 :=
  box21932_9_gram1_run0_eq

private def box21932_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram1_run0 0 0 2 4 (-143941658476668) false).map Grid.toRows)
private def box21932_9_gram1_left : Option (Grid 12) := box21932_9_gram1_leftRows.map Grid.ofRows
private theorem box21932_9_gram1_left_eq : splitChild? row21932Orientation.signs box21932_9_gram1_run0 0 0 2 4 (-143941658476668) false = box21932_9_gram1_left := by decide +kernel

private def box21932_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram1_run0 0 0 2 4 (-143941658476668) true).map Grid.toRows)
private def box21932_9_gram1_right : Option (Grid 12) := box21932_9_gram1_rightRows.map Grid.ofRows
private theorem box21932_9_gram1_right_eq : splitChild? row21932Orientation.signs box21932_9_gram1_run0 0 0 2 4 (-143941658476668) true = box21932_9_gram1_right := by decide +kernel

private def box21932_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram1_left.bind (run row21932Orientation.signs 14 0x5042543143a253103210a274a743a243504243514231432121405420))).map Grid.toRows)
private def box21932_9_gram2_run0 : Option (Grid 12) := box21932_9_gram2_run0Rows.map Grid.ofRows
private theorem box21932_9_gram2_run0_eq : (box21932_9_gram1_left.bind (run row21932Orientation.signs 14 0x5042543143a253103210a274a743a243504243514231432121405420)) = box21932_9_gram2_run0 := by decide +kernel

private theorem box21932_9_gram2_run : box21932_9_gram1_left.bind (run row21932Orientation.signs 14 0x5042543143a253103210a274a743a243504243514231432121405420) = box21932_9_gram2_run0 :=
  box21932_9_gram2_run0_eq

def box21932_9_gram2 : Tree 12 := .close 14 0x5042543143a253103210a274a743a243504243514231432121405420
private theorem box21932_9_gram2_checked : box21932_9_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram2_run (by decide +kernel)

private theorem box21932_9_gram3_run : box21932_9_gram1_right.bind (run row21932Orientation.signs 0 0x0) = box21932_9_gram1_right :=
  run_from_zero row21932Orientation.signs 0 box21932_9_gram1_right

private def box21932_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram1_right 0 0 1 2 (83628593936031) false).map Grid.toRows)
private def box21932_9_gram3_left : Option (Grid 12) := box21932_9_gram3_leftRows.map Grid.ofRows
private theorem box21932_9_gram3_left_eq : splitChild? row21932Orientation.signs box21932_9_gram1_right 0 0 1 2 (83628593936031) false = box21932_9_gram3_left := by decide +kernel

private def box21932_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram1_right 0 0 1 2 (83628593936031) true).map Grid.toRows)
private def box21932_9_gram3_right : Option (Grid 12) := box21932_9_gram3_rightRows.map Grid.ofRows
private theorem box21932_9_gram3_right_eq : splitChild? row21932Orientation.signs box21932_9_gram1_right 0 0 1 2 (83628593936031) true = box21932_9_gram3_right := by decide +kernel

private def box21932_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram3_left.bind (run row21932Orientation.signs 16 0x3210a2742153951032102153a743435154215321502132102153532132102153))).map Grid.toRows)
private def box21932_9_gram4_run0 : Option (Grid 12) := box21932_9_gram4_run0Rows.map Grid.ofRows
private theorem box21932_9_gram4_run0_eq : (box21932_9_gram3_left.bind (run row21932Orientation.signs 16 0x3210a2742153951032102153a743435154215321502132102153532132102153)) = box21932_9_gram4_run0 := by decide +kernel

private theorem box21932_9_gram4_run : box21932_9_gram3_left.bind (run row21932Orientation.signs 16 0x3210a2742153951032102153a743435154215321502132102153532132102153) = box21932_9_gram4_run0 :=
  box21932_9_gram4_run0_eq

private def box21932_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram4_run0 0 0 2 4 (-125269622460801) false).map Grid.toRows)
private def box21932_9_gram4_left : Option (Grid 12) := box21932_9_gram4_leftRows.map Grid.ofRows
private theorem box21932_9_gram4_left_eq : splitChild? row21932Orientation.signs box21932_9_gram4_run0 0 0 2 4 (-125269622460801) false = box21932_9_gram4_left := by decide +kernel

private def box21932_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram4_run0 0 0 2 4 (-125269622460801) true).map Grid.toRows)
private def box21932_9_gram4_right : Option (Grid 12) := box21932_9_gram4_rightRows.map Grid.ofRows
private theorem box21932_9_gram4_right_eq : splitChild? row21932Orientation.signs box21932_9_gram4_run0 0 0 2 4 (-125269622460801) true = box21932_9_gram4_right := by decide +kernel

private def box21932_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram4_left.bind (run row21932Orientation.signs 32 0xa674a732a1324031a2436072a3424351542040317351435154207562403143515420657440314351542050425431403143a2a142705171a4a274a24343a2a142a7327532a1327351a2747164a743a24343a261727642a3424351a2415421))).map Grid.toRows)
private def box21932_9_gram5_run0 : Option (Grid 12) := box21932_9_gram5_run0Rows.map Grid.ofRows
private theorem box21932_9_gram5_run0_eq : (box21932_9_gram4_left.bind (run row21932Orientation.signs 32 0xa674a732a1324031a2436072a3424351542040317351435154207562403143515420657440314351542050425431403143a2a142705171a4a274a24343a2a142a7327532a1327351a2747164a743a24343a261727642a3424351a2415421)) = box21932_9_gram5_run0 := by decide +kernel

private def box21932_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram5_run0.bind (run row21932Orientation.signs 15 0xa674a732a1324031a2436072a34243515420403173514351542075624031))).map Grid.toRows)
private def box21932_9_gram5_run32 : Option (Grid 12) := box21932_9_gram5_run32Rows.map Grid.ofRows
private theorem box21932_9_gram5_run32_eq : (box21932_9_gram5_run0.bind (run row21932Orientation.signs 15 0xa674a732a1324031a2436072a34243515420403173514351542075624031)) = box21932_9_gram5_run32 := by decide +kernel

private theorem box21932_9_gram5_run : box21932_9_gram4_left.bind (run row21932Orientation.signs 47 0xa674a732a1324031a2436072a3424351542040317351435154207562403143515420657440314351542050425431403143a2a142705171a4a274a24343a2a142a7327532a1327351a2747164a743a24343a261727642a3424351a2415421) = box21932_9_gram5_run32 :=
  run_from_eq row21932Orientation.signs 32 15 0xa674a732a1324031a2436072a3424351542040317351435154207562403143515420657440314351542050425431403143a2a142705171a4a274a24343a2a142a7327532a1327351a2747164a743a24343a261727642a3424351a2415421 box21932_9_gram5_run0_eq (box21932_9_gram5_run32_eq)

private def box21932_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram5_run32 0 0 1 2 (68291037184777) false).map Grid.toRows)
private def box21932_9_gram5_left : Option (Grid 12) := box21932_9_gram5_leftRows.map Grid.ofRows
private theorem box21932_9_gram5_left_eq : splitChild? row21932Orientation.signs box21932_9_gram5_run32 0 0 1 2 (68291037184777) false = box21932_9_gram5_left := by decide +kernel

private def box21932_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram5_run32 0 0 1 2 (68291037184777) true).map Grid.toRows)
private def box21932_9_gram5_right : Option (Grid 12) := box21932_9_gram5_rightRows.map Grid.ofRows
private theorem box21932_9_gram5_right_eq : splitChild? row21932Orientation.signs box21932_9_gram5_run32 0 0 1 2 (68291037184777) true = box21932_9_gram5_right := by decide +kernel

private def box21932_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram5_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_9_gram6_run0 : Option (Grid 12) := box21932_9_gram6_run0Rows.map Grid.ofRows
private theorem box21932_9_gram6_run0_eq : (box21932_9_gram5_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_9_gram6_run0 := by decide +kernel

private theorem box21932_9_gram6_run : box21932_9_gram5_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_9_gram6_run0 :=
  box21932_9_gram6_run0_eq

def box21932_9_gram6 : Tree 12 := .close 2 0x31203251
private theorem box21932_9_gram6_checked : box21932_9_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram6_run (by decide +kernel)

private def box21932_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram5_right.bind (run row21932Orientation.signs 32 0xa9b5954343a2a532a34153415431a960946095baa5b9a9b5a674a274a9639543a243a04363a243a2637260727642a3427342a142a0427042a732a532a341a24142314031542173215321432194603210))).map Grid.toRows)
private def box21932_9_gram7_run0 : Option (Grid 12) := box21932_9_gram7_run0Rows.map Grid.ofRows
private theorem box21932_9_gram7_run0_eq : (box21932_9_gram5_right.bind (run row21932Orientation.signs 32 0xa9b5954343a2a532a34153415431a960946095baa5b9a9b5a674a274a9639543a243a04363a243a2637260727642a3427342a142a0427042a732a532a341a24142314031542173215321432194603210)) = box21932_9_gram7_run0 := by decide +kernel

private def box21932_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram7_run0.bind (run row21932Orientation.signs 8 0xa9b5954343a2a532a34153415431a960))).map Grid.toRows)
private def box21932_9_gram7_run32 : Option (Grid 12) := box21932_9_gram7_run32Rows.map Grid.ofRows
private theorem box21932_9_gram7_run32_eq : (box21932_9_gram7_run0.bind (run row21932Orientation.signs 8 0xa9b5954343a2a532a34153415431a960)) = box21932_9_gram7_run32 := by decide +kernel

private theorem box21932_9_gram7_run : box21932_9_gram5_right.bind (run row21932Orientation.signs 40 0xa9b5954343a2a532a34153415431a960946095baa5b9a9b5a674a274a9639543a243a04363a243a2637260727642a3427342a142a0427042a732a532a341a24142314031542173215321432194603210) = box21932_9_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0xa9b5954343a2a532a34153415431a960946095baa5b9a9b5a674a274a9639543a243a04363a243a2637260727642a3427342a142a0427042a732a532a341a24142314031542173215321432194603210 box21932_9_gram7_run0_eq (box21932_9_gram7_run32_eq)

def box21932_9_gram7 : Tree 12 := .close 40 0xa9b5954343a2a532a34153415431a960946095baa5b9a9b5a674a274a9639543a243a04363a243a2637260727642a3427342a142a0427042a732a532a341a24142314031542173215321432194603210
private theorem box21932_9_gram7_checked : box21932_9_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram7_run (by decide +kernel)

def box21932_9_gram5 : Tree 12 := .split 47 0xa674a732a1324031a2436072a3424351542040317351435154207562403143515420657440314351542050425431403143a2a142705171a4a274a24343a2a142a7327532a1327351a2747164a743a24343a261727642a3424351a2415421 1 2 (68291037184777) box21932_9_gram6 box21932_9_gram7
private theorem box21932_9_gram5_checked : box21932_9_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram5_run box21932_9_gram5_left_eq box21932_9_gram5_right_eq box21932_9_gram6_checked box21932_9_gram7_checked

private theorem box21932_9_gram8_run : box21932_9_gram4_right.bind (run row21932Orientation.signs 0 0x0) = box21932_9_gram4_right :=
  run_from_zero row21932Orientation.signs 0 box21932_9_gram4_right

private def box21932_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram4_right 0 0 1 2 (68291037184777) false).map Grid.toRows)
private def box21932_9_gram8_left : Option (Grid 12) := box21932_9_gram8_leftRows.map Grid.ofRows
private theorem box21932_9_gram8_left_eq : splitChild? row21932Orientation.signs box21932_9_gram4_right 0 0 1 2 (68291037184777) false = box21932_9_gram8_left := by decide +kernel

private def box21932_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram4_right 0 0 1 2 (68291037184777) true).map Grid.toRows)
private def box21932_9_gram8_right : Option (Grid 12) := box21932_9_gram8_rightRows.map Grid.ofRows
private theorem box21932_9_gram8_right_eq : splitChild? row21932Orientation.signs box21932_9_gram4_right 0 0 1 2 (68291037184777) true = box21932_9_gram8_right := by decide +kernel

private def box21932_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram8_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_9_gram9_run0 : Option (Grid 12) := box21932_9_gram9_run0Rows.map Grid.ofRows
private theorem box21932_9_gram9_run0_eq : (box21932_9_gram8_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_9_gram9_run0 := by decide +kernel

private theorem box21932_9_gram9_run : box21932_9_gram8_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_9_gram9_run0 :=
  box21932_9_gram9_run0_eq

def box21932_9_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21932_9_gram9_checked : box21932_9_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram9_run (by decide +kernel)

private def box21932_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram8_right.bind (run row21932Orientation.signs 25 0xa732a132a274a24343a2a732a274a24343a2a732a24343a2a342a274a743a24343a2753270328271a2417321532143213210))).map Grid.toRows)
private def box21932_9_gram10_run0 : Option (Grid 12) := box21932_9_gram10_run0Rows.map Grid.ofRows
private theorem box21932_9_gram10_run0_eq : (box21932_9_gram8_right.bind (run row21932Orientation.signs 25 0xa732a132a274a24343a2a732a274a24343a2a732a24343a2a342a274a743a24343a2753270328271a2417321532143213210)) = box21932_9_gram10_run0 := by decide +kernel

private theorem box21932_9_gram10_run : box21932_9_gram8_right.bind (run row21932Orientation.signs 25 0xa732a132a274a24343a2a732a274a24343a2a732a24343a2a342a274a743a24343a2753270328271a2417321532143213210) = box21932_9_gram10_run0 :=
  box21932_9_gram10_run0_eq

private def box21932_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram10_run0 0 0 2 4 (-115933604452867) false).map Grid.toRows)
private def box21932_9_gram10_left : Option (Grid 12) := box21932_9_gram10_leftRows.map Grid.ofRows
private theorem box21932_9_gram10_left_eq : splitChild? row21932Orientation.signs box21932_9_gram10_run0 0 0 2 4 (-115933604452867) false = box21932_9_gram10_left := by decide +kernel

private def box21932_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram10_run0 0 0 2 4 (-115933604452867) true).map Grid.toRows)
private def box21932_9_gram10_right : Option (Grid 12) := box21932_9_gram10_rightRows.map Grid.ofRows
private theorem box21932_9_gram10_right_eq : splitChild? row21932Orientation.signs box21932_9_gram10_run0 0 0 2 4 (-115933604452867) true = box21932_9_gram10_right := by decide +kernel

private def box21932_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram10_left.bind (run row21932Orientation.signs 32 0x94535431946095baa5b9a9b5957343a2a532978198719571a9609760916071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042a732a132a2414031542143219460))).map Grid.toRows)
private def box21932_9_gram11_run0 : Option (Grid 12) := box21932_9_gram11_run0Rows.map Grid.ofRows
private theorem box21932_9_gram11_run0_eq : (box21932_9_gram10_left.bind (run row21932Orientation.signs 32 0x94535431946095baa5b9a9b5957343a2a532978198719571a9609760916071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042a732a132a2414031542143219460)) = box21932_9_gram11_run0 := by decide +kernel

private def box21932_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram11_run0.bind (run row21932Orientation.signs 7 0x94535431946095baa5b9a9b59573))).map Grid.toRows)
private def box21932_9_gram11_run32 : Option (Grid 12) := box21932_9_gram11_run32Rows.map Grid.ofRows
private theorem box21932_9_gram11_run32_eq : (box21932_9_gram11_run0.bind (run row21932Orientation.signs 7 0x94535431946095baa5b9a9b59573)) = box21932_9_gram11_run32 := by decide +kernel

private theorem box21932_9_gram11_run : box21932_9_gram10_left.bind (run row21932Orientation.signs 39 0x94535431946095baa5b9a9b5957343a2a532978198719571a9609760916071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042a732a132a2414031542143219460) = box21932_9_gram11_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0x94535431946095baa5b9a9b5957343a2a532978198719571a9609760916071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042a732a132a2414031542143219460 box21932_9_gram11_run0_eq (box21932_9_gram11_run32_eq)

def box21932_9_gram11 : Tree 12 := .close 39 0x94535431946095baa5b9a9b5957343a2a532978198719571a9609760916071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042a732a132a2414031542143219460
private theorem box21932_9_gram11_checked : box21932_9_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram11_run (by decide +kernel)

private def box21932_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram10_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b595baa5b9a9b5a96095baa5b9a086a9b59573a53280329781867195718271a9609760a08671a486936072a762a342a142a042a1328032987186719760a674a274976470649163a2438672637261726072764271427042403143219460))).map Grid.toRows)
private def box21932_9_gram12_run0 : Option (Grid 12) := box21932_9_gram12_run0Rows.map Grid.ofRows
private theorem box21932_9_gram12_run0_eq : (box21932_9_gram10_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b595baa5b9a9b5a96095baa5b9a086a9b59573a53280329781867195718271a9609760a08671a486936072a762a342a142a042a1328032987186719760a674a274976470649163a2438672637261726072764271427042403143219460)) = box21932_9_gram12_run0 := by decide +kernel

private def box21932_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram12_run0.bind (run row21932Orientation.signs 19 0x53baa5b9b3a9a396a9b595baa5b9a9b5a96095baa5b9a086a9b59573a5328032978186719571))).map Grid.toRows)
private def box21932_9_gram12_run32 : Option (Grid 12) := box21932_9_gram12_run32Rows.map Grid.ofRows
private theorem box21932_9_gram12_run32_eq : (box21932_9_gram12_run0.bind (run row21932Orientation.signs 19 0x53baa5b9b3a9a396a9b595baa5b9a9b5a96095baa5b9a086a9b59573a5328032978186719571)) = box21932_9_gram12_run32 := by decide +kernel

private theorem box21932_9_gram12_run : box21932_9_gram10_right.bind (run row21932Orientation.signs 51 0x53baa5b9b3a9a396a9b595baa5b9a9b5a96095baa5b9a086a9b59573a53280329781867195718271a9609760a08671a486936072a762a342a142a042a1328032987186719760a674a274976470649163a2438672637261726072764271427042403143219460) = box21932_9_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 19 0x53baa5b9b3a9a396a9b595baa5b9a9b5a96095baa5b9a086a9b59573a53280329781867195718271a9609760a08671a486936072a762a342a142a042a1328032987186719760a674a274976470649163a2438672637261726072764271427042403143219460 box21932_9_gram12_run0_eq (box21932_9_gram12_run32_eq)

def box21932_9_gram12 : Tree 12 := .close 51 0x53baa5b9b3a9a396a9b595baa5b9a9b5a96095baa5b9a086a9b59573a53280329781867195718271a9609760a08671a486936072a762a342a142a042a1328032987186719760a674a274976470649163a2438672637261726072764271427042403143219460
private theorem box21932_9_gram12_checked : box21932_9_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram12_run (by decide +kernel)

def box21932_9_gram10 : Tree 12 := .split 25 0xa732a132a274a24343a2a732a274a24343a2a732a24343a2a342a274a743a24343a2753270328271a2417321532143213210 2 4 (-115933604452867) box21932_9_gram11 box21932_9_gram12
private theorem box21932_9_gram10_checked : box21932_9_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram10_run box21932_9_gram10_left_eq box21932_9_gram10_right_eq box21932_9_gram11_checked box21932_9_gram12_checked

def box21932_9_gram8 : Tree 12 := .split 0 0x0 1 2 (68291037184777) box21932_9_gram9 box21932_9_gram10
private theorem box21932_9_gram8_checked : box21932_9_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram8_run box21932_9_gram8_left_eq box21932_9_gram8_right_eq box21932_9_gram9_checked box21932_9_gram10_checked

def box21932_9_gram4 : Tree 12 := .split 16 0x3210a2742153951032102153a743435154215321502132102153532132102153 2 4 (-125269622460801) box21932_9_gram5 box21932_9_gram8
private theorem box21932_9_gram4_checked : box21932_9_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram4_run box21932_9_gram4_left_eq box21932_9_gram4_right_eq box21932_9_gram5_checked box21932_9_gram8_checked

private def box21932_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram3_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a53275329781987195715371976197217321a9609160614021309210321071a4a674a2749764a2439143a04343a2617260727642a342a142a04270427532a13281328271423140317321432194602130321071a4a274a24343a260727642a142a132813270328231423140317321432121303210a274a743a24343728271432121303210))).map Grid.toRows)
private def box21932_9_gram13_run0 : Option (Grid 12) := box21932_9_gram13_run0Rows.map Grid.ofRows
private theorem box21932_9_gram13_run0_eq : (box21932_9_gram3_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a53275329781987195715371976197217321a9609160614021309210321071a4a674a2749764a2439143a04343a2617260727642a342a142a04270427532a13281328271423140317321432194602130321071a4a274a24343a260727642a142a132813270328231423140317321432121303210a274a743a24343728271432121303210)) = box21932_9_gram13_run0 := by decide +kernel

private def box21932_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram13_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a53275329781987195715371976197217321a9609160614021309210321071a4a674a2749764a2439143a04343a2617260727642a342a142a04270427532a13281328271))).map Grid.toRows)
private def box21932_9_gram13_run32 : Option (Grid 12) := box21932_9_gram13_run32Rows.map Grid.ofRows
private theorem box21932_9_gram13_run32_eq : (box21932_9_gram13_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a53275329781987195715371976197217321a9609160614021309210321071a4a674a2749764a2439143a04343a2617260727642a342a142a04270427532a13281328271)) = box21932_9_gram13_run32 := by decide +kernel

private def box21932_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram13_run32.bind (run row21932Orientation.signs 6 0x95baa5b9a9b59573a5327532))).map Grid.toRows)
private def box21932_9_gram13_run64 : Option (Grid 12) := box21932_9_gram13_run64Rows.map Grid.ofRows
private theorem box21932_9_gram13_run64_eq : (box21932_9_gram13_run32.bind (run row21932Orientation.signs 6 0x95baa5b9a9b59573a5327532)) = box21932_9_gram13_run64 := by decide +kernel

private theorem box21932_9_gram13_run : box21932_9_gram3_right.bind (run row21932Orientation.signs 70 0x95baa5b9a9b59573a53275329781987195715371976197217321a9609160614021309210321071a4a674a2749764a2439143a04343a2617260727642a342a142a04270427532a13281328271423140317321432194602130321071a4a274a24343a260727642a142a132813270328231423140317321432121303210a274a743a24343728271432121303210) = box21932_9_gram13_run64 :=
  run_from_eq row21932Orientation.signs 32 38 0x95baa5b9a9b59573a53275329781987195715371976197217321a9609160614021309210321071a4a674a2749764a2439143a04343a2617260727642a342a142a04270427532a13281328271423140317321432194602130321071a4a274a24343a260727642a142a132813270328231423140317321432121303210a274a743a24343728271432121303210 box21932_9_gram13_run0_eq (run_from_eq row21932Orientation.signs 32 6 0x95baa5b9a9b59573a53275329781987195715371976197217321a9609160614021309210321071a4a674a2749764a2439143a04343a2617260727642a342a142a04270427532a13281328271 box21932_9_gram13_run32_eq (box21932_9_gram13_run64_eq))

def box21932_9_gram13 : Tree 12 := .close 70 0x95baa5b9a9b59573a53275329781987195715371976197217321a9609160614021309210321071a4a674a2749764a2439143a04343a2617260727642a342a142a04270427532a13281328271423140317321432194602130321071a4a274a24343a260727642a142a132813270328231423140317321432121303210a274a743a24343728271432121303210
private theorem box21932_9_gram13_checked : box21932_9_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram13_run (by decide +kernel)

def box21932_9_gram3 : Tree 12 := .split 0 0x0 1 2 (83628593936031) box21932_9_gram4 box21932_9_gram13
private theorem box21932_9_gram3_checked : box21932_9_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram3_run box21932_9_gram3_left_eq box21932_9_gram3_right_eq box21932_9_gram4_checked box21932_9_gram13_checked

def box21932_9_gram1 : Tree 12 := .split 11 0x21303210215321303210215321303210215321303210 2 4 (-143941658476668) box21932_9_gram2 box21932_9_gram3
theorem box21932_9_gram1_checked : box21932_9_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram1_run box21932_9_gram1_left_eq box21932_9_gram1_right_eq box21932_9_gram2_checked box21932_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
