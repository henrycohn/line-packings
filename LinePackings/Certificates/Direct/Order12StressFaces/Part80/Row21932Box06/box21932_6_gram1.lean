module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box06.Bounds

/-! # Gram checks for row 21932 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram0_left.bind (run row21932Orientation.signs 15 0x423121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21932_6_gram1_run0 : Option (Grid 12) := box21932_6_gram1_run0Rows.map Grid.ofRows
private theorem box21932_6_gram1_run0_eq : (box21932_6_gram0_left.bind (run row21932Orientation.signs 15 0x423121303210215321303210215321303210215321303210215321303210)) = box21932_6_gram1_run0 := by decide +kernel

private theorem box21932_6_gram1_run : box21932_6_gram0_left.bind (run row21932Orientation.signs 15 0x423121303210215321303210215321303210215321303210215321303210) = box21932_6_gram1_run0 :=
  box21932_6_gram1_run0_eq

private def box21932_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram1_run0 0 0 2 4 (-145705765836372) false).map Grid.toRows)
private def box21932_6_gram1_left : Option (Grid 12) := box21932_6_gram1_leftRows.map Grid.ofRows
private theorem box21932_6_gram1_left_eq : splitChild? row21932Orientation.signs box21932_6_gram1_run0 0 0 2 4 (-145705765836372) false = box21932_6_gram1_left := by decide +kernel

private def box21932_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram1_run0 0 0 2 4 (-145705765836372) true).map Grid.toRows)
private def box21932_6_gram1_right : Option (Grid 12) := box21932_6_gram1_rightRows.map Grid.ofRows
private theorem box21932_6_gram1_right_eq : splitChild? row21932Orientation.signs box21932_6_gram1_run0 0 0 2 4 (-145705765836372) true = box21932_6_gram1_right := by decide +kernel

private def box21932_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram1_left.bind (run row21932Orientation.signs 15 0x5042543143a253103210a2742174a743a243504243514231432121405420))).map Grid.toRows)
private def box21932_6_gram2_run0 : Option (Grid 12) := box21932_6_gram2_run0Rows.map Grid.ofRows
private theorem box21932_6_gram2_run0_eq : (box21932_6_gram1_left.bind (run row21932Orientation.signs 15 0x5042543143a253103210a2742174a743a243504243514231432121405420)) = box21932_6_gram2_run0 := by decide +kernel

private theorem box21932_6_gram2_run : box21932_6_gram1_left.bind (run row21932Orientation.signs 15 0x5042543143a253103210a2742174a743a243504243514231432121405420) = box21932_6_gram2_run0 :=
  box21932_6_gram2_run0_eq

def box21932_6_gram2 : Tree 12 := .close 15 0x5042543143a253103210a2742174a743a243504243514231432121405420
private theorem box21932_6_gram2_checked : box21932_6_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram2_run (by decide +kernel)

private theorem box21932_6_gram3_run : box21932_6_gram1_right.bind (run row21932Orientation.signs 0 0x0) = box21932_6_gram1_right :=
  run_from_zero row21932Orientation.signs 0 box21932_6_gram1_right

private def box21932_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram1_right 0 0 1 2 (81234017000083) false).map Grid.toRows)
private def box21932_6_gram3_left : Option (Grid 12) := box21932_6_gram3_leftRows.map Grid.ofRows
private theorem box21932_6_gram3_left_eq : splitChild? row21932Orientation.signs box21932_6_gram1_right 0 0 1 2 (81234017000083) false = box21932_6_gram3_left := by decide +kernel

private def box21932_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram1_right 0 0 1 2 (81234017000083) true).map Grid.toRows)
private def box21932_6_gram3_right : Option (Grid 12) := box21932_6_gram3_rightRows.map Grid.ofRows
private theorem box21932_6_gram3_right_eq : splitChild? row21932Orientation.signs box21932_6_gram1_right 0 0 1 2 (81234017000083) true = box21932_6_gram3_right := by decide +kernel

private def box21932_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram3_left.bind (run row21932Orientation.signs 6 0x321021537051532150213210))).map Grid.toRows)
private def box21932_6_gram4_run0 : Option (Grid 12) := box21932_6_gram4_run0Rows.map Grid.ofRows
private theorem box21932_6_gram4_run0_eq : (box21932_6_gram3_left.bind (run row21932Orientation.signs 6 0x321021537051532150213210)) = box21932_6_gram4_run0 := by decide +kernel

private theorem box21932_6_gram4_run : box21932_6_gram3_left.bind (run row21932Orientation.signs 6 0x321021537051532150213210) = box21932_6_gram4_run0 :=
  box21932_6_gram4_run0_eq

private def box21932_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram4_run0 0 0 2 4 (-125969481063106) false).map Grid.toRows)
private def box21932_6_gram4_left : Option (Grid 12) := box21932_6_gram4_leftRows.map Grid.ofRows
private theorem box21932_6_gram4_left_eq : splitChild? row21932Orientation.signs box21932_6_gram4_run0 0 0 2 4 (-125969481063106) false = box21932_6_gram4_left := by decide +kernel

private def box21932_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram4_run0 0 0 2 4 (-125969481063106) true).map Grid.toRows)
private def box21932_6_gram4_right : Option (Grid 12) := box21932_6_gram4_rightRows.map Grid.ofRows
private theorem box21932_6_gram4_right_eq : splitChild? row21932Orientation.signs box21932_6_gram4_run0 0 0 2 4 (-125969481063106) true = box21932_6_gram4_right := by decide +kernel

private def box21932_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram4_left.bind (run row21932Orientation.signs 20 0x43a2a132a274a24343a2a732a274a24343a2a732a24343a2a342a2749764a743a243764243515421))).map Grid.toRows)
private def box21932_6_gram5_run0 : Option (Grid 12) := box21932_6_gram5_run0Rows.map Grid.ofRows
private theorem box21932_6_gram5_run0_eq : (box21932_6_gram4_left.bind (run row21932Orientation.signs 20 0x43a2a132a274a24343a2a732a274a24343a2a732a24343a2a342a2749764a743a243764243515421)) = box21932_6_gram5_run0 := by decide +kernel

private theorem box21932_6_gram5_run : box21932_6_gram4_left.bind (run row21932Orientation.signs 20 0x43a2a132a274a24343a2a732a274a24343a2a732a24343a2a342a2749764a743a243764243515421) = box21932_6_gram5_run0 :=
  box21932_6_gram5_run0_eq

private def box21932_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram5_run0 0 0 1 2 (65765476617126) false).map Grid.toRows)
private def box21932_6_gram5_left : Option (Grid 12) := box21932_6_gram5_leftRows.map Grid.ofRows
private theorem box21932_6_gram5_left_eq : splitChild? row21932Orientation.signs box21932_6_gram5_run0 0 0 1 2 (65765476617126) false = box21932_6_gram5_left := by decide +kernel

private def box21932_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram5_run0 0 0 1 2 (65765476617126) true).map Grid.toRows)
private def box21932_6_gram5_right : Option (Grid 12) := box21932_6_gram5_rightRows.map Grid.ofRows
private theorem box21932_6_gram5_right_eq : splitChild? row21932Orientation.signs box21932_6_gram5_run0 0 0 1 2 (65765476617126) true = box21932_6_gram5_right := by decide +kernel

private def box21932_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram5_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_6_gram6_run0 : Option (Grid 12) := box21932_6_gram6_run0Rows.map Grid.ofRows
private theorem box21932_6_gram6_run0_eq : (box21932_6_gram5_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_6_gram6_run0 := by decide +kernel

private theorem box21932_6_gram6_run : box21932_6_gram5_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_6_gram6_run0 :=
  box21932_6_gram6_run0_eq

def box21932_6_gram6 : Tree 12 := .close 2 0x31203251
private theorem box21932_6_gram6_checked : box21932_6_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram6_run (by decide +kernel)

private def box21932_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674957363a2637276427342a732a5327532978198719571a34142319721732197609160921071a4a274617471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210))).map Grid.toRows)
private def box21932_6_gram7_run0 : Option (Grid 12) := box21932_6_gram7_run0Rows.map Grid.ofRows
private theorem box21932_6_gram7_run0_eq : (box21932_6_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674957363a2637276427342a732a5327532978198719571a34142319721732197609160921071a4a274617471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210)) = box21932_6_gram7_run0 := by decide +kernel

private def box21932_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram7_run0.bind (run row21932Orientation.signs 10 0xa396a9b5a674957363a2637276427342a732a532))).map Grid.toRows)
private def box21932_6_gram7_run32 : Option (Grid 12) := box21932_6_gram7_run32Rows.map Grid.ofRows
private theorem box21932_6_gram7_run32_eq : (box21932_6_gram7_run0.bind (run row21932Orientation.signs 10 0xa396a9b5a674957363a2637276427342a732a532)) = box21932_6_gram7_run32 := by decide +kernel

private theorem box21932_6_gram7_run : box21932_6_gram5_right.bind (run row21932Orientation.signs 42 0xa396a9b5a674957363a2637276427342a732a5327532978198719571a34142319721732197609160921071a4a274617471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210) = box21932_6_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 10 0xa396a9b5a674957363a2637276427342a732a5327532978198719571a34142319721732197609160921071a4a274617471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210 box21932_6_gram7_run0_eq (box21932_6_gram7_run32_eq)

def box21932_6_gram7 : Tree 12 := .close 42 0xa396a9b5a674957363a2637276427342a732a5327532978198719571a34142319721732197609160921071a4a274617471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210
private theorem box21932_6_gram7_checked : box21932_6_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram7_run (by decide +kernel)

def box21932_6_gram5 : Tree 12 := .split 20 0x43a2a132a274a24343a2a732a274a24343a2a732a24343a2a342a2749764a743a243764243515421 1 2 (65765476617126) box21932_6_gram6 box21932_6_gram7
private theorem box21932_6_gram5_checked : box21932_6_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram5_run box21932_6_gram5_left_eq box21932_6_gram5_right_eq box21932_6_gram6_checked box21932_6_gram7_checked

private theorem box21932_6_gram8_run : box21932_6_gram4_right.bind (run row21932Orientation.signs 0 0x0) = box21932_6_gram4_right :=
  run_from_zero row21932Orientation.signs 0 box21932_6_gram4_right

private def box21932_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram4_right 0 0 1 2 (65765476617126) false).map Grid.toRows)
private def box21932_6_gram8_left : Option (Grid 12) := box21932_6_gram8_leftRows.map Grid.ofRows
private theorem box21932_6_gram8_left_eq : splitChild? row21932Orientation.signs box21932_6_gram4_right 0 0 1 2 (65765476617126) false = box21932_6_gram8_left := by decide +kernel

private def box21932_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram4_right 0 0 1 2 (65765476617126) true).map Grid.toRows)
private def box21932_6_gram8_right : Option (Grid 12) := box21932_6_gram8_rightRows.map Grid.ofRows
private theorem box21932_6_gram8_right_eq : splitChild? row21932Orientation.signs box21932_6_gram4_right 0 0 1 2 (65765476617126) true = box21932_6_gram8_right := by decide +kernel

private def box21932_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram8_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_6_gram9_run0 : Option (Grid 12) := box21932_6_gram9_run0Rows.map Grid.ofRows
private theorem box21932_6_gram9_run0_eq : (box21932_6_gram8_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_6_gram9_run0 := by decide +kernel

private theorem box21932_6_gram9_run : box21932_6_gram8_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_6_gram9_run0 :=
  box21932_6_gram9_run0_eq

def box21932_6_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21932_6_gram9_checked : box21932_6_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram9_run (by decide +kernel)

private def box21932_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram8_right.bind (run row21932Orientation.signs 8 0xa274a743437275327321432170213210))).map Grid.toRows)
private def box21932_6_gram10_run0 : Option (Grid 12) := box21932_6_gram10_run0Rows.map Grid.ofRows
private theorem box21932_6_gram10_run0_eq : (box21932_6_gram8_right.bind (run row21932Orientation.signs 8 0xa274a743437275327321432170213210)) = box21932_6_gram10_run0 := by decide +kernel

private theorem box21932_6_gram10_run : box21932_6_gram8_right.bind (run row21932Orientation.signs 8 0xa274a743437275327321432170213210) = box21932_6_gram10_run0 :=
  box21932_6_gram10_run0_eq

private def box21932_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram10_run0 0 0 2 4 (-116101338676473) false).map Grid.toRows)
private def box21932_6_gram10_left : Option (Grid 12) := box21932_6_gram10_leftRows.map Grid.ofRows
private theorem box21932_6_gram10_left_eq : splitChild? row21932Orientation.signs box21932_6_gram10_run0 0 0 2 4 (-116101338676473) false = box21932_6_gram10_left := by decide +kernel

private def box21932_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram10_run0 0 0 2 4 (-116101338676473) true).map Grid.toRows)
private def box21932_6_gram10_right : Option (Grid 12) := box21932_6_gram10_rightRows.map Grid.ofRows
private theorem box21932_6_gram10_right_eq : splitChild? row21932Orientation.signs box21932_6_gram10_run0 0 0 2 4 (-116101338676473) true = box21932_6_gram10_right := by decide +kernel

private def box21932_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram10_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674957363a2a732a532a960976095baa5b9a9b5a674a27495736072a3427042a732a5327532a032978198719571983140317321a96097609160a674a2749764716470649163a743a24343a26372617260727642a342a0427042a032a2414321))).map Grid.toRows)
private def box21932_6_gram11_run0 : Option (Grid 12) := box21932_6_gram11_run0Rows.map Grid.ofRows
private theorem box21932_6_gram11_run0_eq : (box21932_6_gram10_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674957363a2a732a532a960976095baa5b9a9b5a674a27495736072a3427042a732a5327532a032978198719571983140317321a96097609160a674a2749764716470649163a743a24343a26372617260727642a342a0427042a032a2414321)) = box21932_6_gram11_run0 := by decide +kernel

private def box21932_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram11_run0.bind (run row21932Orientation.signs 21 0x53baa5b9b3a9a396a9b5a674957363a2a732a532a960976095baa5b9a9b5a674a27495736072a3427042))).map Grid.toRows)
private def box21932_6_gram11_run32 : Option (Grid 12) := box21932_6_gram11_run32Rows.map Grid.ofRows
private theorem box21932_6_gram11_run32_eq : (box21932_6_gram11_run0.bind (run row21932Orientation.signs 21 0x53baa5b9b3a9a396a9b5a674957363a2a732a532a960976095baa5b9a9b5a674a27495736072a3427042)) = box21932_6_gram11_run32 := by decide +kernel

private theorem box21932_6_gram11_run : box21932_6_gram10_left.bind (run row21932Orientation.signs 53 0x53baa5b9b3a9a396a9b5a674957363a2a732a532a960976095baa5b9a9b5a674a27495736072a3427042a732a5327532a032978198719571983140317321a96097609160a674a2749764716470649163a743a24343a26372617260727642a342a0427042a032a2414321) = box21932_6_gram11_run32 :=
  run_from_eq row21932Orientation.signs 32 21 0x53baa5b9b3a9a396a9b5a674957363a2a732a532a960976095baa5b9a9b5a674a27495736072a3427042a732a5327532a032978198719571983140317321a96097609160a674a2749764716470649163a743a24343a26372617260727642a342a0427042a032a2414321 box21932_6_gram11_run0_eq (box21932_6_gram11_run32_eq)

def box21932_6_gram11 : Tree 12 := .close 53 0x53baa5b9b3a9a396a9b5a674957363a2a732a532a960976095baa5b9a9b5a674a27495736072a3427042a732a5327532a032978198719571983140317321a96097609160a674a2749764716470649163a743a24343a26372617260727642a342a0427042a032a2414321
private theorem box21932_6_gram11_checked : box21932_6_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram11_run (by decide +kernel)

private def box21932_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram10_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a75395baa5b9a9b595736072a5329781987195717321a9609760a086a674a2747164706486939163867261726072a3426142a042a732803297819871827154219760a2749764716470649163a743a2436372617260727642a342734271427042543140314321))).map Grid.toRows)
private def box21932_6_gram12_run0 : Option (Grid 12) := box21932_6_gram12_run0Rows.map Grid.ofRows
private theorem box21932_6_gram12_run0_eq : (box21932_6_gram10_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a75395baa5b9a9b595736072a5329781987195717321a9609760a086a674a2747164706486939163867261726072a3426142a042a732803297819871827154219760a2749764716470649163a743a2436372617260727642a342734271427042543140314321)) = box21932_6_gram12_run0 := by decide +kernel

private def box21932_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram12_run0.bind (run row21932Orientation.signs 23 0xa096a9b5a674a054a75395baa5b9a9b595736072a5329781987195717321a9609760a086a674a274716470648693))).map Grid.toRows)
private def box21932_6_gram12_run32 : Option (Grid 12) := box21932_6_gram12_run32Rows.map Grid.ofRows
private theorem box21932_6_gram12_run32_eq : (box21932_6_gram12_run0.bind (run row21932Orientation.signs 23 0xa096a9b5a674a054a75395baa5b9a9b595736072a5329781987195717321a9609760a086a674a274716470648693)) = box21932_6_gram12_run32 := by decide +kernel

private theorem box21932_6_gram12_run : box21932_6_gram10_right.bind (run row21932Orientation.signs 55 0xa096a9b5a674a054a75395baa5b9a9b595736072a5329781987195717321a9609760a086a674a2747164706486939163867261726072a3426142a042a732803297819871827154219760a2749764716470649163a743a2436372617260727642a342734271427042543140314321) = box21932_6_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 23 0xa096a9b5a674a054a75395baa5b9a9b595736072a5329781987195717321a9609760a086a674a2747164706486939163867261726072a3426142a042a732803297819871827154219760a2749764716470649163a743a2436372617260727642a342734271427042543140314321 box21932_6_gram12_run0_eq (box21932_6_gram12_run32_eq)

def box21932_6_gram12 : Tree 12 := .close 55 0xa096a9b5a674a054a75395baa5b9a9b595736072a5329781987195717321a9609760a086a674a2747164706486939163867261726072a3426142a042a732803297819871827154219760a2749764716470649163a743a2436372617260727642a342734271427042543140314321
private theorem box21932_6_gram12_checked : box21932_6_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram12_run (by decide +kernel)

def box21932_6_gram10 : Tree 12 := .split 8 0xa274a743437275327321432170213210 2 4 (-116101338676473) box21932_6_gram11 box21932_6_gram12
private theorem box21932_6_gram10_checked : box21932_6_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram10_run box21932_6_gram10_left_eq box21932_6_gram10_right_eq box21932_6_gram11_checked box21932_6_gram12_checked

def box21932_6_gram8 : Tree 12 := .split 0 0x0 1 2 (65765476617126) box21932_6_gram9 box21932_6_gram10
private theorem box21932_6_gram8_checked : box21932_6_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram8_run box21932_6_gram8_left_eq box21932_6_gram8_right_eq box21932_6_gram9_checked box21932_6_gram10_checked

def box21932_6_gram4 : Tree 12 := .split 6 0x321021537051532150213210 2 4 (-125969481063106) box21932_6_gram5 box21932_6_gram8
private theorem box21932_6_gram4_checked : box21932_6_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram4_run box21932_6_gram4_left_eq box21932_6_gram4_right_eq box21932_6_gram5_checked box21932_6_gram8_checked

private def box21932_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram3_right.bind (run row21932Orientation.signs 32 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274a243a04343a260727642a3427042a5329571537142314031a9609760946095402130321071a4a674a27497647064a243a04343a260727642a342a142a042a7327532a132703242314031542143215021946021303210a2747064a24343a260727642a3427032423140317321432121303210a274a743a2434372432121303210))).map Grid.toRows)
private def box21932_6_gram13_run0 : Option (Grid 12) := box21932_6_gram13_run0Rows.map Grid.ofRows
private theorem box21932_6_gram13_run0_eq : (box21932_6_gram3_right.bind (run row21932Orientation.signs 32 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274a243a04343a260727642a3427042a5329571537142314031a9609760946095402130321071a4a674a27497647064a243a04343a260727642a342a142a042a7327532a132703242314031542143215021946021303210a2747064a24343a260727642a3427032423140317321432121303210a274a743a2434372432121303210)) = box21932_6_gram13_run0 := by decide +kernel

private def box21932_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram13_run0.bind (run row21932Orientation.signs 32 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274a243a04343a260727642a3427042a5329571537142314031a9609760946095402130321071a4a674a27497647064a243a04343a260727642a342a142a042a732))).map Grid.toRows)
private def box21932_6_gram13_run32 : Option (Grid 12) := box21932_6_gram13_run32Rows.map Grid.ofRows
private theorem box21932_6_gram13_run32_eq : (box21932_6_gram13_run0.bind (run row21932Orientation.signs 32 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274a243a04343a260727642a3427042a5329571537142314031a9609760946095402130321071a4a674a27497647064a243a04343a260727642a342a142a042a732)) = box21932_6_gram13_run32 := by decide +kernel

private def box21932_6_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram13_run32.bind (run row21932Orientation.signs 18 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274))).map Grid.toRows)
private def box21932_6_gram13_run64 : Option (Grid 12) := box21932_6_gram13_run64Rows.map Grid.ofRows
private theorem box21932_6_gram13_run64_eq : (box21932_6_gram13_run32.bind (run row21932Orientation.signs 18 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274)) = box21932_6_gram13_run64 := by decide +kernel

private theorem box21932_6_gram13_run : box21932_6_gram3_right.bind (run row21932Orientation.signs 82 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274a243a04343a260727642a3427042a5329571537142314031a9609760946095402130321071a4a674a27497647064a243a04343a260727642a342a142a042a7327532a132703242314031542143215021946021303210a2747064a24343a260727642a3427032423140317321432121303210a274a743a2434372432121303210) = box21932_6_gram13_run64 :=
  run_from_eq row21932Orientation.signs 32 50 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274a243a04343a260727642a3427042a5329571537142314031a9609760946095402130321071a4a674a27497647064a243a04343a260727642a342a142a042a7327532a132703242314031542143215021946021303210a2747064a24343a260727642a3427032423140317321432121303210a274a743a2434372432121303210 box21932_6_gram13_run0_eq (run_from_eq row21932Orientation.signs 32 18 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274a243a04343a260727642a3427042a5329571537142314031a9609760946095402130321071a4a674a27497647064a243a04343a260727642a342a142a042a732 box21932_6_gram13_run32_eq (box21932_6_gram13_run64_eq))

def box21932_6_gram13 : Tree 12 := .close 82 0x945343a2542154909450954095baa5b9a9b5a5325021a9609460954095baa9b5a674a274a243a04343a260727642a3427042a5329571537142314031a9609760946095402130321071a4a674a27497647064a243a04343a260727642a342a142a042a7327532a132703242314031542143215021946021303210a2747064a24343a260727642a3427032423140317321432121303210a274a743a2434372432121303210
private theorem box21932_6_gram13_checked : box21932_6_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram13_run (by decide +kernel)

def box21932_6_gram3 : Tree 12 := .split 0 0x0 1 2 (81234017000083) box21932_6_gram4 box21932_6_gram13
private theorem box21932_6_gram3_checked : box21932_6_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram3_run box21932_6_gram3_left_eq box21932_6_gram3_right_eq box21932_6_gram4_checked box21932_6_gram13_checked

def box21932_6_gram1 : Tree 12 := .split 15 0x423121303210215321303210215321303210215321303210215321303210 2 4 (-145705765836372) box21932_6_gram2 box21932_6_gram3
theorem box21932_6_gram1_checked : box21932_6_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram1_run box21932_6_gram1_left_eq box21932_6_gram1_right_eq box21932_6_gram2_checked box21932_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
