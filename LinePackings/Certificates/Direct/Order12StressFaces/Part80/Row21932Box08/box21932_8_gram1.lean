module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.Bounds

/-! # Gram checks for row 21932 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram0_left.bind (run row21932Orientation.signs 13 0x3210423121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21932_8_gram1_run0 : Option (Grid 12) := box21932_8_gram1_run0Rows.map Grid.ofRows
private theorem box21932_8_gram1_run0_eq : (box21932_8_gram0_left.bind (run row21932Orientation.signs 13 0x3210423121303210215321303210215321303210215321303210)) = box21932_8_gram1_run0 := by decide +kernel

private theorem box21932_8_gram1_run : box21932_8_gram0_left.bind (run row21932Orientation.signs 13 0x3210423121303210215321303210215321303210215321303210) = box21932_8_gram1_run0 :=
  box21932_8_gram1_run0_eq

private def box21932_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram1_run0 0 0 2 4 (-144548579531477) false).map Grid.toRows)
private def box21932_8_gram1_left : Option (Grid 12) := box21932_8_gram1_leftRows.map Grid.ofRows
private theorem box21932_8_gram1_left_eq : splitChild? row21932Orientation.signs box21932_8_gram1_run0 0 0 2 4 (-144548579531477) false = box21932_8_gram1_left := by decide +kernel

private def box21932_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram1_run0 0 0 2 4 (-144548579531477) true).map Grid.toRows)
private def box21932_8_gram1_right : Option (Grid 12) := box21932_8_gram1_rightRows.map Grid.ofRows
private theorem box21932_8_gram1_right_eq : splitChild? row21932Orientation.signs box21932_8_gram1_run0 0 0 2 4 (-144548579531477) true = box21932_8_gram1_right := by decide +kernel

private def box21932_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram1_left.bind (run row21932Orientation.signs 16 0x5042543143a2423153103210a2742174a743a243504243514231432121405420))).map Grid.toRows)
private def box21932_8_gram2_run0 : Option (Grid 12) := box21932_8_gram2_run0Rows.map Grid.ofRows
private theorem box21932_8_gram2_run0_eq : (box21932_8_gram1_left.bind (run row21932Orientation.signs 16 0x5042543143a2423153103210a2742174a743a243504243514231432121405420)) = box21932_8_gram2_run0 := by decide +kernel

private theorem box21932_8_gram2_run : box21932_8_gram1_left.bind (run row21932Orientation.signs 16 0x5042543143a2423153103210a2742174a743a243504243514231432121405420) = box21932_8_gram2_run0 :=
  box21932_8_gram2_run0_eq

def box21932_8_gram2 : Tree 12 := .close 16 0x5042543143a2423153103210a2742174a743a243504243514231432121405420
private theorem box21932_8_gram2_checked : box21932_8_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram2_run (by decide +kernel)

private theorem box21932_8_gram3_run : box21932_8_gram1_right.bind (run row21932Orientation.signs 0 0x0) = box21932_8_gram1_right :=
  run_from_zero row21932Orientation.signs 0 box21932_8_gram1_right

private def box21932_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram1_right 0 0 1 2 (82823728028914) false).map Grid.toRows)
private def box21932_8_gram3_left : Option (Grid 12) := box21932_8_gram3_leftRows.map Grid.ofRows
private theorem box21932_8_gram3_left_eq : splitChild? row21932Orientation.signs box21932_8_gram1_right 0 0 1 2 (82823728028914) false = box21932_8_gram3_left := by decide +kernel

private def box21932_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram1_right 0 0 1 2 (82823728028914) true).map Grid.toRows)
private def box21932_8_gram3_right : Option (Grid 12) := box21932_8_gram3_rightRows.map Grid.ofRows
private theorem box21932_8_gram3_right_eq : splitChild? row21932Orientation.signs box21932_8_gram1_right 0 0 1 2 (82823728028914) true = box21932_8_gram3_right := by decide +kernel

private def box21932_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram3_left.bind (run row21932Orientation.signs 11 0x3210a274215332102153a74343515421532150213210))).map Grid.toRows)
private def box21932_8_gram4_run0 : Option (Grid 12) := box21932_8_gram4_run0Rows.map Grid.ofRows
private theorem box21932_8_gram4_run0_eq : (box21932_8_gram3_left.bind (run row21932Orientation.signs 11 0x3210a274215332102153a74343515421532150213210)) = box21932_8_gram4_run0 := by decide +kernel

private theorem box21932_8_gram4_run : box21932_8_gram3_left.bind (run row21932Orientation.signs 11 0x3210a274215332102153a74343515421532150213210) = box21932_8_gram4_run0 :=
  box21932_8_gram4_run0_eq

private def box21932_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram4_run0 0 0 2 4 (-125534701095175) false).map Grid.toRows)
private def box21932_8_gram4_left : Option (Grid 12) := box21932_8_gram4_leftRows.map Grid.ofRows
private theorem box21932_8_gram4_left_eq : splitChild? row21932Orientation.signs box21932_8_gram4_run0 0 0 2 4 (-125534701095175) false = box21932_8_gram4_left := by decide +kernel

private def box21932_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram4_run0 0 0 2 4 (-125534701095175) true).map Grid.toRows)
private def box21932_8_gram4_right : Option (Grid 12) := box21932_8_gram4_rightRows.map Grid.ofRows
private theorem box21932_8_gram4_right_eq : splitChild? row21932Orientation.signs box21932_8_gram4_run0 0 0 2 4 (-125534701095175) true = box21932_8_gram4_right := by decide +kernel

private def box21932_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram4_left.bind (run row21932Orientation.signs 18 0x43a2a132a274a24343a2a73273517051a2749764a743a24343a27642a3424351a2415421))).map Grid.toRows)
private def box21932_8_gram5_run0 : Option (Grid 12) := box21932_8_gram5_run0Rows.map Grid.ofRows
private theorem box21932_8_gram5_run0_eq : (box21932_8_gram4_left.bind (run row21932Orientation.signs 18 0x43a2a132a274a24343a2a73273517051a2749764a743a24343a27642a3424351a2415421)) = box21932_8_gram5_run0 := by decide +kernel

private theorem box21932_8_gram5_run : box21932_8_gram4_left.bind (run row21932Orientation.signs 18 0x43a2a132a274a24343a2a73273517051a2749764a743a24343a27642a3424351a2415421) = box21932_8_gram5_run0 :=
  box21932_8_gram5_run0_eq

private def box21932_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram5_run0 0 0 1 2 (67445619664259) false).map Grid.toRows)
private def box21932_8_gram5_left : Option (Grid 12) := box21932_8_gram5_leftRows.map Grid.ofRows
private theorem box21932_8_gram5_left_eq : splitChild? row21932Orientation.signs box21932_8_gram5_run0 0 0 1 2 (67445619664259) false = box21932_8_gram5_left := by decide +kernel

private def box21932_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram5_run0 0 0 1 2 (67445619664259) true).map Grid.toRows)
private def box21932_8_gram5_right : Option (Grid 12) := box21932_8_gram5_rightRows.map Grid.ofRows
private theorem box21932_8_gram5_right_eq : splitChild? row21932Orientation.signs box21932_8_gram5_run0 0 0 1 2 (67445619664259) true = box21932_8_gram5_right := by decide +kernel

private def box21932_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram5_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_8_gram6_run0 : Option (Grid 12) := box21932_8_gram6_run0Rows.map Grid.ofRows
private theorem box21932_8_gram6_run0_eq : (box21932_8_gram5_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_8_gram6_run0 := by decide +kernel

private theorem box21932_8_gram6_run : box21932_8_gram5_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_8_gram6_run0 :=
  box21932_8_gram6_run0_eq

def box21932_8_gram6 : Tree 12 := .close 2 0x31203251
private theorem box21932_8_gram6_checked : box21932_8_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram6_run (by decide +kernel)

private def box21932_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram5_right.bind (run row21932Orientation.signs 32 0xa096a9b5a6749573a04343a2607276427342a0427042a732a5327532978198719571a3414231403173219760916071a4a27471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210))).map Grid.toRows)
private def box21932_8_gram7_run0 : Option (Grid 12) := box21932_8_gram7_run0Rows.map Grid.ofRows
private theorem box21932_8_gram7_run0_eq : (box21932_8_gram5_right.bind (run row21932Orientation.signs 32 0xa096a9b5a6749573a04343a2607276427342a0427042a732a5327532978198719571a3414231403173219760916071a4a27471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210)) = box21932_8_gram7_run0 := by decide +kernel

private def box21932_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram7_run0.bind (run row21932Orientation.signs 11 0xa096a9b5a6749573a04343a2607276427342a0427042))).map Grid.toRows)
private def box21932_8_gram7_run32 : Option (Grid 12) := box21932_8_gram7_run32Rows.map Grid.ofRows
private theorem box21932_8_gram7_run32_eq : (box21932_8_gram7_run0.bind (run row21932Orientation.signs 11 0xa096a9b5a6749573a04343a2607276427342a0427042)) = box21932_8_gram7_run32 := by decide +kernel

private theorem box21932_8_gram7_run : box21932_8_gram5_right.bind (run row21932Orientation.signs 43 0xa096a9b5a6749573a04343a2607276427342a0427042a732a5327532978198719571a3414231403173219760916071a4a27471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210) = box21932_8_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 11 0xa096a9b5a6749573a04343a2607276427342a0427042a732a5327532978198719571a3414231403173219760916071a4a27471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210 box21932_8_gram7_run0_eq (box21932_8_gram7_run32_eq)

def box21932_8_gram7 : Tree 12 := .close 43 0xa096a9b5a6749573a04343a2607276427342a0427042a732a5327532978198719571a3414231403173219760916071a4a27471647064a243914343a2617260727642a1427042a732a132a24142314031532143213210
private theorem box21932_8_gram7_checked : box21932_8_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram7_run (by decide +kernel)

def box21932_8_gram5 : Tree 12 := .split 18 0x43a2a132a274a24343a2a73273517051a2749764a743a24343a27642a3424351a2415421 1 2 (67445619664259) box21932_8_gram6 box21932_8_gram7
private theorem box21932_8_gram5_checked : box21932_8_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram5_run box21932_8_gram5_left_eq box21932_8_gram5_right_eq box21932_8_gram6_checked box21932_8_gram7_checked

private def box21932_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram4_right.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_8_gram8_run0 : Option (Grid 12) := box21932_8_gram8_run0Rows.map Grid.ofRows
private theorem box21932_8_gram8_run0_eq : (box21932_8_gram4_right.bind (run row21932Orientation.signs 1 0x7642)) = box21932_8_gram8_run0 := by decide +kernel

private theorem box21932_8_gram8_run : box21932_8_gram4_right.bind (run row21932Orientation.signs 1 0x7642) = box21932_8_gram8_run0 :=
  box21932_8_gram8_run0_eq

private def box21932_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram8_run0 0 0 1 2 (67445619664259) false).map Grid.toRows)
private def box21932_8_gram8_left : Option (Grid 12) := box21932_8_gram8_leftRows.map Grid.ofRows
private theorem box21932_8_gram8_left_eq : splitChild? row21932Orientation.signs box21932_8_gram8_run0 0 0 1 2 (67445619664259) false = box21932_8_gram8_left := by decide +kernel

private def box21932_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram8_run0 0 0 1 2 (67445619664259) true).map Grid.toRows)
private def box21932_8_gram8_right : Option (Grid 12) := box21932_8_gram8_rightRows.map Grid.ofRows
private theorem box21932_8_gram8_right_eq : splitChild? row21932Orientation.signs box21932_8_gram8_run0 0 0 1 2 (67445619664259) true = box21932_8_gram8_right := by decide +kernel

private def box21932_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram8_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_8_gram9_run0 : Option (Grid 12) := box21932_8_gram9_run0Rows.map Grid.ofRows
private theorem box21932_8_gram9_run0_eq : (box21932_8_gram8_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_8_gram9_run0 := by decide +kernel

private theorem box21932_8_gram9_run : box21932_8_gram8_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_8_gram9_run0 :=
  box21932_8_gram9_run0_eq

def box21932_8_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21932_8_gram9_checked : box21932_8_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram9_run (by decide +kernel)

private def box21932_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram8_right.bind (run row21932Orientation.signs 20 0x43a2a132a274a732a24343a2a3427064a24343a2a274a743a2434372753282717321532143213210))).map Grid.toRows)
private def box21932_8_gram10_run0 : Option (Grid 12) := box21932_8_gram10_run0Rows.map Grid.ofRows
private theorem box21932_8_gram10_run0_eq : (box21932_8_gram8_right.bind (run row21932Orientation.signs 20 0x43a2a132a274a732a24343a2a3427064a24343a2a274a743a2434372753282717321532143213210)) = box21932_8_gram10_run0 := by decide +kernel

private theorem box21932_8_gram10_run : box21932_8_gram8_right.bind (run row21932Orientation.signs 20 0x43a2a132a274a732a24343a2a3427064a24343a2a274a743a2434372753282717321532143213210) = box21932_8_gram10_run0 :=
  box21932_8_gram10_run0_eq

private def box21932_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram10_run0 0 0 2 4 (-116027761877024) false).map Grid.toRows)
private def box21932_8_gram10_left : Option (Grid 12) := box21932_8_gram10_leftRows.map Grid.ofRows
private theorem box21932_8_gram10_left_eq : splitChild? row21932Orientation.signs box21932_8_gram10_run0 0 0 2 4 (-116027761877024) false = box21932_8_gram10_left := by decide +kernel

private def box21932_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram10_run0 0 0 2 4 (-116027761877024) true).map Grid.toRows)
private def box21932_8_gram10_right : Option (Grid 12) := box21932_8_gram10_rightRows.map Grid.ofRows
private theorem box21932_8_gram10_right_eq : splitChild? row21932Orientation.signs box21932_8_gram10_run0 0 0 2 4 (-116027761877024) true = box21932_8_gram10_right := by decide +kernel

private def box21932_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram10_left.bind (run row21932Orientation.signs 32 0xa9b59573a5329781a960976095baa5b9a9b571a4a67473649573a24363a243a26072a762a3427042a532a132a0329781987195714031a9609760916071a4a674a274976470649163a24343a26372617260727642a342a142a0427042a732a132a032a24140314321))).map Grid.toRows)
private def box21932_8_gram11_run0 : Option (Grid 12) := box21932_8_gram11_run0Rows.map Grid.ofRows
private theorem box21932_8_gram11_run0_eq : (box21932_8_gram10_left.bind (run row21932Orientation.signs 32 0xa9b59573a5329781a960976095baa5b9a9b571a4a67473649573a24363a243a26072a762a3427042a532a132a0329781987195714031a9609760916071a4a674a274976470649163a24343a26372617260727642a342a142a0427042a732a132a032a24140314321)) = box21932_8_gram11_run0 := by decide +kernel

private def box21932_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram11_run0.bind (run row21932Orientation.signs 20 0xa9b59573a5329781a960976095baa5b9a9b571a4a67473649573a24363a243a26072a762a3427042))).map Grid.toRows)
private def box21932_8_gram11_run32 : Option (Grid 12) := box21932_8_gram11_run32Rows.map Grid.ofRows
private theorem box21932_8_gram11_run32_eq : (box21932_8_gram11_run0.bind (run row21932Orientation.signs 20 0xa9b59573a5329781a960976095baa5b9a9b571a4a67473649573a24363a243a26072a762a3427042)) = box21932_8_gram11_run32 := by decide +kernel

private theorem box21932_8_gram11_run : box21932_8_gram10_left.bind (run row21932Orientation.signs 52 0xa9b59573a5329781a960976095baa5b9a9b571a4a67473649573a24363a243a26072a762a3427042a532a132a0329781987195714031a9609760916071a4a674a274976470649163a24343a26372617260727642a342a142a0427042a732a132a032a24140314321) = box21932_8_gram11_run32 :=
  run_from_eq row21932Orientation.signs 32 20 0xa9b59573a5329781a960976095baa5b9a9b571a4a67473649573a24363a243a26072a762a3427042a532a132a0329781987195714031a9609760916071a4a674a274976470649163a24343a26372617260727642a342a142a0427042a732a132a032a24140314321 box21932_8_gram11_run0_eq (box21932_8_gram11_run32_eq)

def box21932_8_gram11 : Tree 12 := .close 52 0xa9b59573a5329781a960976095baa5b9a9b571a4a67473649573a24363a243a26072a762a3427042a532a132a0329781987195714031a9609760916071a4a674a274976470649163a24343a26372617260727642a342a142a0427042a732a132a032a24140314321
private theorem box21932_8_gram11_checked : box21932_8_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram11_run (by decide +kernel)

private def box21932_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram10_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a53295baa5b9a9b59573a342a5329781987195717321a9609760a086a674a27471647064869391636072a762a3426142a03280329871867182719760a674a274976470649163a243867263726172607276427142704240314321))).map Grid.toRows)
private def box21932_8_gram12_run0 : Option (Grid 12) := box21932_8_gram12_run0Rows.map Grid.ofRows
private theorem box21932_8_gram12_run0_eq : (box21932_8_gram10_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a53295baa5b9a9b59573a342a5329781987195717321a9609760a086a674a27471647064869391636072a762a3426142a03280329871867182719760a674a274976470649163a243867263726172607276427142704240314321)) = box21932_8_gram12_run0 := by decide +kernel

private def box21932_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram12_run0.bind (run row21932Orientation.signs 18 0x53baa5b9b3a9a396a9b5a53295baa5b9a9b59573a342a5329781987195717321a9609760))).map Grid.toRows)
private def box21932_8_gram12_run32 : Option (Grid 12) := box21932_8_gram12_run32Rows.map Grid.ofRows
private theorem box21932_8_gram12_run32_eq : (box21932_8_gram12_run0.bind (run row21932Orientation.signs 18 0x53baa5b9b3a9a396a9b5a53295baa5b9a9b59573a342a5329781987195717321a9609760)) = box21932_8_gram12_run32 := by decide +kernel

private theorem box21932_8_gram12_run : box21932_8_gram10_right.bind (run row21932Orientation.signs 50 0x53baa5b9b3a9a396a9b5a53295baa5b9a9b59573a342a5329781987195717321a9609760a086a674a27471647064869391636072a762a3426142a03280329871867182719760a674a274976470649163a243867263726172607276427142704240314321) = box21932_8_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 18 0x53baa5b9b3a9a396a9b5a53295baa5b9a9b59573a342a5329781987195717321a9609760a086a674a27471647064869391636072a762a3426142a03280329871867182719760a674a274976470649163a243867263726172607276427142704240314321 box21932_8_gram12_run0_eq (box21932_8_gram12_run32_eq)

def box21932_8_gram12 : Tree 12 := .close 50 0x53baa5b9b3a9a396a9b5a53295baa5b9a9b59573a342a5329781987195717321a9609760a086a674a27471647064869391636072a762a3426142a03280329871867182719760a674a274976470649163a243867263726172607276427142704240314321
private theorem box21932_8_gram12_checked : box21932_8_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram12_run (by decide +kernel)

def box21932_8_gram10 : Tree 12 := .split 20 0x43a2a132a274a732a24343a2a3427064a24343a2a274a743a2434372753282717321532143213210 2 4 (-116027761877024) box21932_8_gram11 box21932_8_gram12
private theorem box21932_8_gram10_checked : box21932_8_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram10_run box21932_8_gram10_left_eq box21932_8_gram10_right_eq box21932_8_gram11_checked box21932_8_gram12_checked

def box21932_8_gram8 : Tree 12 := .split 1 0x7642 1 2 (67445619664259) box21932_8_gram9 box21932_8_gram10
private theorem box21932_8_gram8_checked : box21932_8_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram8_run box21932_8_gram8_left_eq box21932_8_gram8_right_eq box21932_8_gram9_checked box21932_8_gram10_checked

def box21932_8_gram4 : Tree 12 := .split 11 0x3210a274215332102153a74343515421532150213210 2 4 (-125534701095175) box21932_8_gram5 box21932_8_gram8
private theorem box21932_8_gram4_checked : box21932_8_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram4_run box21932_8_gram4_left_eq box21932_8_gram4_right_eq box21932_8_gram5_checked box21932_8_gram8_checked

private def box21932_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram3_right.bind (run row21932Orientation.signs 32 0x945343a254909460954095baa5b9a9b5a27495736072a532753297819871957153714231972154217321a96097609460916061402130921071a4a674a27497647064a2439143a04343a2617260727642a342a142a04270427532a13242314031432150213210a27443a27032423121303210a274a743a24343727321432121303210))).map Grid.toRows)
private def box21932_8_gram13_run0 : Option (Grid 12) := box21932_8_gram13_run0Rows.map Grid.ofRows
private theorem box21932_8_gram13_run0_eq : (box21932_8_gram3_right.bind (run row21932Orientation.signs 32 0x945343a254909460954095baa5b9a9b5a27495736072a532753297819871957153714231972154217321a96097609460916061402130921071a4a674a27497647064a2439143a04343a2617260727642a342a142a04270427532a13242314031432150213210a27443a27032423121303210a274a743a24343727321432121303210)) = box21932_8_gram13_run0 := by decide +kernel

private def box21932_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram13_run0.bind (run row21932Orientation.signs 32 0x945343a254909460954095baa5b9a9b5a27495736072a532753297819871957153714231972154217321a96097609460916061402130921071a4a674a27497647064))).map Grid.toRows)
private def box21932_8_gram13_run32 : Option (Grid 12) := box21932_8_gram13_run32Rows.map Grid.ofRows
private theorem box21932_8_gram13_run32_eq : (box21932_8_gram13_run0.bind (run row21932Orientation.signs 32 0x945343a254909460954095baa5b9a9b5a27495736072a532753297819871957153714231972154217321a96097609460916061402130921071a4a674a27497647064)) = box21932_8_gram13_run32 := by decide +kernel

private def box21932_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram13_run32.bind (run row21932Orientation.signs 1 0x9453))).map Grid.toRows)
private def box21932_8_gram13_run64 : Option (Grid 12) := box21932_8_gram13_run64Rows.map Grid.ofRows
private theorem box21932_8_gram13_run64_eq : (box21932_8_gram13_run32.bind (run row21932Orientation.signs 1 0x9453)) = box21932_8_gram13_run64 := by decide +kernel

private theorem box21932_8_gram13_run : box21932_8_gram3_right.bind (run row21932Orientation.signs 65 0x945343a254909460954095baa5b9a9b5a27495736072a532753297819871957153714231972154217321a96097609460916061402130921071a4a674a27497647064a2439143a04343a2617260727642a342a142a04270427532a13242314031432150213210a27443a27032423121303210a274a743a24343727321432121303210) = box21932_8_gram13_run64 :=
  run_from_eq row21932Orientation.signs 32 33 0x945343a254909460954095baa5b9a9b5a27495736072a532753297819871957153714231972154217321a96097609460916061402130921071a4a674a27497647064a2439143a04343a2617260727642a342a142a04270427532a13242314031432150213210a27443a27032423121303210a274a743a24343727321432121303210 box21932_8_gram13_run0_eq (run_from_eq row21932Orientation.signs 32 1 0x945343a254909460954095baa5b9a9b5a27495736072a532753297819871957153714231972154217321a96097609460916061402130921071a4a674a27497647064 box21932_8_gram13_run32_eq (box21932_8_gram13_run64_eq))

def box21932_8_gram13 : Tree 12 := .close 65 0x945343a254909460954095baa5b9a9b5a27495736072a532753297819871957153714231972154217321a96097609460916061402130921071a4a674a27497647064a2439143a04343a2617260727642a342a142a04270427532a13242314031432150213210a27443a27032423121303210a274a743a24343727321432121303210
private theorem box21932_8_gram13_checked : box21932_8_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram13_run (by decide +kernel)

def box21932_8_gram3 : Tree 12 := .split 0 0x0 1 2 (82823728028914) box21932_8_gram4 box21932_8_gram13
private theorem box21932_8_gram3_checked : box21932_8_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram3_run box21932_8_gram3_left_eq box21932_8_gram3_right_eq box21932_8_gram4_checked box21932_8_gram13_checked

def box21932_8_gram1 : Tree 12 := .split 13 0x3210423121303210215321303210215321303210215321303210 2 4 (-144548579531477) box21932_8_gram2 box21932_8_gram3
theorem box21932_8_gram1_checked : box21932_8_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram1_run box21932_8_gram1_left_eq box21932_8_gram1_right_eq box21932_8_gram2_checked box21932_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
