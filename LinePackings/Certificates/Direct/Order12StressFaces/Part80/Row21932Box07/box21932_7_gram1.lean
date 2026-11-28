module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box07.Bounds

/-! # Gram checks for row 21932 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram0_left.bind (run row21932Orientation.signs 12 0x321021532130321021532130321021532130321021532130))).map Grid.toRows)
private def box21932_7_gram1_run0 : Option (Grid 12) := box21932_7_gram1_run0Rows.map Grid.ofRows
private theorem box21932_7_gram1_run0_eq : (box21932_7_gram0_left.bind (run row21932Orientation.signs 12 0x321021532130321021532130321021532130321021532130)) = box21932_7_gram1_run0 := by decide +kernel

private theorem box21932_7_gram1_run : box21932_7_gram0_left.bind (run row21932Orientation.signs 12 0x321021532130321021532130321021532130321021532130) = box21932_7_gram1_run0 :=
  box21932_7_gram1_run0_eq

private def box21932_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram1_run0 0 0 2 4 (-145138316111022) false).map Grid.toRows)
private def box21932_7_gram1_left : Option (Grid 12) := box21932_7_gram1_leftRows.map Grid.ofRows
private theorem box21932_7_gram1_left_eq : splitChild? row21932Orientation.signs box21932_7_gram1_run0 0 0 2 4 (-145138316111022) false = box21932_7_gram1_left := by decide +kernel

private def box21932_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram1_run0 0 0 2 4 (-145138316111022) true).map Grid.toRows)
private def box21932_7_gram1_right : Option (Grid 12) := box21932_7_gram1_rightRows.map Grid.ofRows
private theorem box21932_7_gram1_right_eq : splitChild? row21932Orientation.signs box21932_7_gram1_run0 0 0 2 4 (-145138316111022) true = box21932_7_gram1_right := by decide +kernel

private def box21932_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram1_left.bind (run row21932Orientation.signs 15 0x5042543143a2423153103210a2742174a743504243514231432121405420))).map Grid.toRows)
private def box21932_7_gram2_run0 : Option (Grid 12) := box21932_7_gram2_run0Rows.map Grid.ofRows
private theorem box21932_7_gram2_run0_eq : (box21932_7_gram1_left.bind (run row21932Orientation.signs 15 0x5042543143a2423153103210a2742174a743504243514231432121405420)) = box21932_7_gram2_run0 := by decide +kernel

private theorem box21932_7_gram2_run : box21932_7_gram1_left.bind (run row21932Orientation.signs 15 0x5042543143a2423153103210a2742174a743504243514231432121405420) = box21932_7_gram2_run0 :=
  box21932_7_gram2_run0_eq

def box21932_7_gram2 : Tree 12 := .close 15 0x5042543143a2423153103210a2742174a743504243514231432121405420
private theorem box21932_7_gram2_checked : box21932_7_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram2_run (by decide +kernel)

private theorem box21932_7_gram3_run : box21932_7_gram1_right.bind (run row21932Orientation.signs 0 0x0) = box21932_7_gram1_right :=
  run_from_zero row21932Orientation.signs 0 box21932_7_gram1_right

private def box21932_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram1_right 0 0 1 2 (82025656999830) false).map Grid.toRows)
private def box21932_7_gram3_left : Option (Grid 12) := box21932_7_gram3_leftRows.map Grid.ofRows
private theorem box21932_7_gram3_left_eq : splitChild? row21932Orientation.signs box21932_7_gram1_right 0 0 1 2 (82025656999830) false = box21932_7_gram3_left := by decide +kernel

private def box21932_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram1_right 0 0 1 2 (82025656999830) true).map Grid.toRows)
private def box21932_7_gram3_right : Option (Grid 12) := box21932_7_gram3_rightRows.map Grid.ofRows
private theorem box21932_7_gram3_right_eq : splitChild? row21932Orientation.signs box21932_7_gram1_right 0 0 1 2 (82025656999830) true = box21932_7_gram3_right := by decide +kernel

private def box21932_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram3_left.bind (run row21932Orientation.signs 2 0x32105021))).map Grid.toRows)
private def box21932_7_gram4_run0 : Option (Grid 12) := box21932_7_gram4_run0Rows.map Grid.ofRows
private theorem box21932_7_gram4_run0_eq : (box21932_7_gram3_left.bind (run row21932Orientation.signs 2 0x32105021)) = box21932_7_gram4_run0 := by decide +kernel

private theorem box21932_7_gram4_run : box21932_7_gram3_left.bind (run row21932Orientation.signs 2 0x32105021) = box21932_7_gram4_run0 :=
  box21932_7_gram4_run0_eq

private def box21932_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram4_run0 0 0 2 4 (-125768078818334) false).map Grid.toRows)
private def box21932_7_gram4_left : Option (Grid 12) := box21932_7_gram4_leftRows.map Grid.ofRows
private theorem box21932_7_gram4_left_eq : splitChild? row21932Orientation.signs box21932_7_gram4_run0 0 0 2 4 (-125768078818334) false = box21932_7_gram4_left := by decide +kernel

private def box21932_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram4_run0 0 0 2 4 (-125768078818334) true).map Grid.toRows)
private def box21932_7_gram4_right : Option (Grid 12) := box21932_7_gram4_rightRows.map Grid.ofRows
private theorem box21932_7_gram4_right_eq : splitChild? row21932Orientation.signs box21932_7_gram4_run0 0 0 2 4 (-125768078818334) true = box21932_7_gram4_right := by decide +kernel

private def box21932_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram4_left.bind (run row21932Orientation.signs 26 0x43a2a243a1324351705140315420a24343a24031a274a24343a2a7327351a24343a2a342a2749764a743a2434372764243515421))).map Grid.toRows)
private def box21932_7_gram5_run0 : Option (Grid 12) := box21932_7_gram5_run0Rows.map Grid.ofRows
private theorem box21932_7_gram5_run0_eq : (box21932_7_gram4_left.bind (run row21932Orientation.signs 26 0x43a2a243a1324351705140315420a24343a24031a274a24343a2a7327351a24343a2a342a2749764a743a2434372764243515421)) = box21932_7_gram5_run0 := by decide +kernel

private theorem box21932_7_gram5_run : box21932_7_gram4_left.bind (run row21932Orientation.signs 26 0x43a2a243a1324351705140315420a24343a24031a274a24343a2a7327351a24343a2a342a2749764a743a2434372764243515421) = box21932_7_gram5_run0 :=
  box21932_7_gram5_run0_eq

private def box21932_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram5_run0 0 0 1 2 (66603767591565) false).map Grid.toRows)
private def box21932_7_gram5_left : Option (Grid 12) := box21932_7_gram5_leftRows.map Grid.ofRows
private theorem box21932_7_gram5_left_eq : splitChild? row21932Orientation.signs box21932_7_gram5_run0 0 0 1 2 (66603767591565) false = box21932_7_gram5_left := by decide +kernel

private def box21932_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram5_run0 0 0 1 2 (66603767591565) true).map Grid.toRows)
private def box21932_7_gram5_right : Option (Grid 12) := box21932_7_gram5_rightRows.map Grid.ofRows
private theorem box21932_7_gram5_right_eq : splitChild? row21932Orientation.signs box21932_7_gram5_run0 0 0 1 2 (66603767591565) true = box21932_7_gram5_right := by decide +kernel

private def box21932_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram5_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_7_gram6_run0 : Option (Grid 12) := box21932_7_gram6_run0Rows.map Grid.ofRows
private theorem box21932_7_gram6_run0_eq : (box21932_7_gram5_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_7_gram6_run0 := by decide +kernel

private theorem box21932_7_gram6_run : box21932_7_gram5_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_7_gram6_run0 :=
  box21932_7_gram6_run0_eq

def box21932_7_gram6 : Tree 12 := .close 2 0x31203251
private theorem box21932_7_gram6_checked : box21932_7_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram6_run (by decide +kernel)

private def box21932_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674957363a263727642a732a5327532978198719571a34142319721732197609160921071a4a27471647064a243914343a2617260727642a1427042a732a132a241423140315321432194603210))).map Grid.toRows)
private def box21932_7_gram7_run0 : Option (Grid 12) := box21932_7_gram7_run0Rows.map Grid.ofRows
private theorem box21932_7_gram7_run0_eq : (box21932_7_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674957363a263727642a732a5327532978198719571a34142319721732197609160921071a4a27471647064a243914343a2617260727642a1427042a732a132a241423140315321432194603210)) = box21932_7_gram7_run0 := by decide +kernel

private def box21932_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram7_run0.bind (run row21932Orientation.signs 9 0xa396a9b5a674957363a263727642a732a532))).map Grid.toRows)
private def box21932_7_gram7_run32 : Option (Grid 12) := box21932_7_gram7_run32Rows.map Grid.ofRows
private theorem box21932_7_gram7_run32_eq : (box21932_7_gram7_run0.bind (run row21932Orientation.signs 9 0xa396a9b5a674957363a263727642a732a532)) = box21932_7_gram7_run32 := by decide +kernel

private theorem box21932_7_gram7_run : box21932_7_gram5_right.bind (run row21932Orientation.signs 41 0xa396a9b5a674957363a263727642a732a5327532978198719571a34142319721732197609160921071a4a27471647064a243914343a2617260727642a1427042a732a132a241423140315321432194603210) = box21932_7_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0xa396a9b5a674957363a263727642a732a5327532978198719571a34142319721732197609160921071a4a27471647064a243914343a2617260727642a1427042a732a132a241423140315321432194603210 box21932_7_gram7_run0_eq (box21932_7_gram7_run32_eq)

def box21932_7_gram7 : Tree 12 := .close 41 0xa396a9b5a674957363a263727642a732a5327532978198719571a34142319721732197609160921071a4a27471647064a243914343a2617260727642a1427042a732a132a241423140315321432194603210
private theorem box21932_7_gram7_checked : box21932_7_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram7_run (by decide +kernel)

def box21932_7_gram5 : Tree 12 := .split 26 0x43a2a243a1324351705140315420a24343a24031a274a24343a2a7327351a24343a2a342a2749764a743a2434372764243515421 1 2 (66603767591565) box21932_7_gram6 box21932_7_gram7
private theorem box21932_7_gram5_checked : box21932_7_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram5_run box21932_7_gram5_left_eq box21932_7_gram5_right_eq box21932_7_gram6_checked box21932_7_gram7_checked

private def box21932_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram4_right.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_7_gram8_run0 : Option (Grid 12) := box21932_7_gram8_run0Rows.map Grid.ofRows
private theorem box21932_7_gram8_run0_eq : (box21932_7_gram4_right.bind (run row21932Orientation.signs 1 0x7642)) = box21932_7_gram8_run0 := by decide +kernel

private theorem box21932_7_gram8_run : box21932_7_gram4_right.bind (run row21932Orientation.signs 1 0x7642) = box21932_7_gram8_run0 :=
  box21932_7_gram8_run0_eq

private def box21932_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram8_run0 0 0 1 2 (66603767591565) false).map Grid.toRows)
private def box21932_7_gram8_left : Option (Grid 12) := box21932_7_gram8_leftRows.map Grid.ofRows
private theorem box21932_7_gram8_left_eq : splitChild? row21932Orientation.signs box21932_7_gram8_run0 0 0 1 2 (66603767591565) false = box21932_7_gram8_left := by decide +kernel

private def box21932_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram8_run0 0 0 1 2 (66603767591565) true).map Grid.toRows)
private def box21932_7_gram8_right : Option (Grid 12) := box21932_7_gram8_rightRows.map Grid.ofRows
private theorem box21932_7_gram8_right_eq : splitChild? row21932Orientation.signs box21932_7_gram8_run0 0 0 1 2 (66603767591565) true = box21932_7_gram8_right := by decide +kernel

private def box21932_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram8_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_7_gram9_run0 : Option (Grid 12) := box21932_7_gram9_run0Rows.map Grid.ofRows
private theorem box21932_7_gram9_run0_eq : (box21932_7_gram8_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_7_gram9_run0 := by decide +kernel

private theorem box21932_7_gram9_run : box21932_7_gram8_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_7_gram9_run0 :=
  box21932_7_gram9_run0_eq

def box21932_7_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21932_7_gram9_checked : box21932_7_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram9_run (by decide +kernel)

private def box21932_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram8_right.bind (run row21932Orientation.signs 11 0x43a2a2747064a743a243437275327321532143213210))).map Grid.toRows)
private def box21932_7_gram10_run0 : Option (Grid 12) := box21932_7_gram10_run0Rows.map Grid.ofRows
private theorem box21932_7_gram10_run0_eq : (box21932_7_gram8_right.bind (run row21932Orientation.signs 11 0x43a2a2747064a743a243437275327321532143213210)) = box21932_7_gram10_run0 := by decide +kernel

private theorem box21932_7_gram10_run : box21932_7_gram8_right.bind (run row21932Orientation.signs 11 0x43a2a2747064a743a243437275327321532143213210) = box21932_7_gram10_run0 :=
  box21932_7_gram10_run0_eq

private def box21932_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram10_run0 0 0 2 4 (-116082960171990) false).map Grid.toRows)
private def box21932_7_gram10_left : Option (Grid 12) := box21932_7_gram10_leftRows.map Grid.ofRows
private theorem box21932_7_gram10_left_eq : splitChild? row21932Orientation.signs box21932_7_gram10_run0 0 0 2 4 (-116082960171990) false = box21932_7_gram10_left := by decide +kernel

private def box21932_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram10_run0 0 0 2 4 (-116082960171990) true).map Grid.toRows)
private def box21932_7_gram10_right : Option (Grid 12) := box21932_7_gram10_rightRows.map Grid.ofRows
private theorem box21932_7_gram10_right_eq : splitChild? row21932Orientation.signs box21932_7_gram10_run0 0 0 2 4 (-116082960171990) true = box21932_7_gram10_right := by decide +kernel

private def box21932_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram10_left.bind (run row21932Orientation.signs 32 0xa396a9b5a674957363a26372a7627342a532978198719760916095baa5b9a9b571a4a674a2749573a24343a26072a342a1427042a732a5327532a132978198719571983140317321a9609760916071a4a674a2749764716470649163a743a24343a26372617260727642a342a142a0427042a132a032a24140314321))).map Grid.toRows)
private def box21932_7_gram11_run0 : Option (Grid 12) := box21932_7_gram11_run0Rows.map Grid.ofRows
private theorem box21932_7_gram11_run0_eq : (box21932_7_gram10_left.bind (run row21932Orientation.signs 32 0xa396a9b5a674957363a26372a7627342a532978198719760916095baa5b9a9b571a4a674a2749573a24343a26072a342a1427042a732a5327532a132978198719571983140317321a9609760916071a4a674a2749764716470649163a743a24343a26372617260727642a342a142a0427042a132a032a24140314321)) = box21932_7_gram11_run0 := by decide +kernel

private def box21932_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram11_run0.bind (run row21932Orientation.signs 30 0xa396a9b5a674957363a26372a7627342a532978198719760916095baa5b9a9b571a4a674a2749573a24343a26072a342a1427042a732a5327532a132))).map Grid.toRows)
private def box21932_7_gram11_run32 : Option (Grid 12) := box21932_7_gram11_run32Rows.map Grid.ofRows
private theorem box21932_7_gram11_run32_eq : (box21932_7_gram11_run0.bind (run row21932Orientation.signs 30 0xa396a9b5a674957363a26372a7627342a532978198719760916095baa5b9a9b571a4a674a2749573a24343a26072a342a1427042a732a5327532a132)) = box21932_7_gram11_run32 := by decide +kernel

private theorem box21932_7_gram11_run : box21932_7_gram10_left.bind (run row21932Orientation.signs 62 0xa396a9b5a674957363a26372a7627342a532978198719760916095baa5b9a9b571a4a674a2749573a24343a26072a342a1427042a732a5327532a132978198719571983140317321a9609760916071a4a674a2749764716470649163a743a24343a26372617260727642a342a142a0427042a132a032a24140314321) = box21932_7_gram11_run32 :=
  run_from_eq row21932Orientation.signs 32 30 0xa396a9b5a674957363a26372a7627342a532978198719760916095baa5b9a9b571a4a674a2749573a24343a26072a342a1427042a732a5327532a132978198719571983140317321a9609760916071a4a674a2749764716470649163a743a24343a26372617260727642a342a142a0427042a132a032a24140314321 box21932_7_gram11_run0_eq (box21932_7_gram11_run32_eq)

def box21932_7_gram11 : Tree 12 := .close 62 0xa396a9b5a674957363a26372a7627342a532978198719760916095baa5b9a9b571a4a674a2749573a24343a26072a342a1427042a732a5327532a132978198719571983140317321a9609760916071a4a674a2749764716470649163a743a24343a26372617260727642a342a142a0427042a132a032a24140314321
private theorem box21932_7_gram11_checked : box21932_7_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram11_run (by decide +kernel)

private def box21932_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram10_right.bind (run row21932Orientation.signs 32 0xa396a9b59573a53297819871916095baa5b9a9b5a674a27495736172a762a342a5329781987195717321a9609760a674a2747164706491636072a3426142a042a732a032a27497647064a743a2436372617260727642a34273427142704240314321))).map Grid.toRows)
private def box21932_7_gram12_run0 : Option (Grid 12) := box21932_7_gram12_run0Rows.map Grid.ofRows
private theorem box21932_7_gram12_run0_eq : (box21932_7_gram10_right.bind (run row21932Orientation.signs 32 0xa396a9b59573a53297819871916095baa5b9a9b5a674a27495736172a762a342a5329781987195717321a9609760a674a2747164706491636072a3426142a042a732a032a27497647064a743a2436372617260727642a34273427142704240314321)) = box21932_7_gram12_run0 := by decide +kernel

private def box21932_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram12_run0.bind (run row21932Orientation.signs 17 0xa396a9b59573a53297819871916095baa5b9a9b5a674a27495736172a762a342a532))).map Grid.toRows)
private def box21932_7_gram12_run32 : Option (Grid 12) := box21932_7_gram12_run32Rows.map Grid.ofRows
private theorem box21932_7_gram12_run32_eq : (box21932_7_gram12_run0.bind (run row21932Orientation.signs 17 0xa396a9b59573a53297819871916095baa5b9a9b5a674a27495736172a762a342a532)) = box21932_7_gram12_run32 := by decide +kernel

private theorem box21932_7_gram12_run : box21932_7_gram10_right.bind (run row21932Orientation.signs 49 0xa396a9b59573a53297819871916095baa5b9a9b5a674a27495736172a762a342a5329781987195717321a9609760a674a2747164706491636072a3426142a042a732a032a27497647064a743a2436372617260727642a34273427142704240314321) = box21932_7_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 17 0xa396a9b59573a53297819871916095baa5b9a9b5a674a27495736172a762a342a5329781987195717321a9609760a674a2747164706491636072a3426142a042a732a032a27497647064a743a2436372617260727642a34273427142704240314321 box21932_7_gram12_run0_eq (box21932_7_gram12_run32_eq)

def box21932_7_gram12 : Tree 12 := .close 49 0xa396a9b59573a53297819871916095baa5b9a9b5a674a27495736172a762a342a5329781987195717321a9609760a674a2747164706491636072a3426142a042a732a032a27497647064a743a2436372617260727642a34273427142704240314321
private theorem box21932_7_gram12_checked : box21932_7_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram12_run (by decide +kernel)

def box21932_7_gram10 : Tree 12 := .split 11 0x43a2a2747064a743a243437275327321532143213210 2 4 (-116082960171990) box21932_7_gram11 box21932_7_gram12
private theorem box21932_7_gram10_checked : box21932_7_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram10_run box21932_7_gram10_left_eq box21932_7_gram10_right_eq box21932_7_gram11_checked box21932_7_gram12_checked

def box21932_7_gram8 : Tree 12 := .split 1 0x7642 1 2 (66603767591565) box21932_7_gram9 box21932_7_gram10
private theorem box21932_7_gram8_checked : box21932_7_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram8_run box21932_7_gram8_left_eq box21932_7_gram8_right_eq box21932_7_gram9_checked box21932_7_gram10_checked

def box21932_7_gram4 : Tree 12 := .split 2 0x32105021 2 4 (-125768078818334) box21932_7_gram5 box21932_7_gram8
private theorem box21932_7_gram4_checked : box21932_7_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram4_run box21932_7_gram4_left_eq box21932_7_gram4_right_eq box21932_7_gram5_checked box21932_7_gram8_checked

private def box21932_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram3_right.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a263727642954095baa5b9a9b59573a53297819871957142314031972154217321a960976094609210321071a4a674a27497647064a2439143a04343a260727642a342a142a0427042a7327532a132423140317321532143215021946021303210a274a24343a260727642a34270324231403121303210a274a743a24343727321432121303210))).map Grid.toRows)
private def box21932_7_gram13_run0 : Option (Grid 12) := box21932_7_gram13_run0Rows.map Grid.ofRows
private theorem box21932_7_gram13_run0_eq : (box21932_7_gram3_right.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a263727642954095baa5b9a9b59573a53297819871957142314031972154217321a960976094609210321071a4a674a27497647064a2439143a04343a260727642a342a142a0427042a7327532a132423140317321532143215021946021303210a274a24343a260727642a34270324231403121303210a274a743a24343727321432121303210)) = box21932_7_gram13_run0 := by decide +kernel

private def box21932_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram13_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a263727642954095baa5b9a9b59573a53297819871957142314031972154217321a960976094609210321071a4a674a27497647064a2439143a04343a260727642a342a142a042))).map Grid.toRows)
private def box21932_7_gram13_run32 : Option (Grid 12) := box21932_7_gram13_run32Rows.map Grid.ofRows
private theorem box21932_7_gram13_run32_eq : (box21932_7_gram13_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a263727642954095baa5b9a9b59573a53297819871957142314031972154217321a960976094609210321071a4a674a27497647064a2439143a04343a260727642a342a142a042)) = box21932_7_gram13_run32 := by decide +kernel

private def box21932_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram13_run32.bind (run row21932Orientation.signs 7 0xa396a9b5a67463a2637276429540))).map Grid.toRows)
private def box21932_7_gram13_run64 : Option (Grid 12) := box21932_7_gram13_run64Rows.map Grid.ofRows
private theorem box21932_7_gram13_run64_eq : (box21932_7_gram13_run32.bind (run row21932Orientation.signs 7 0xa396a9b5a67463a2637276429540)) = box21932_7_gram13_run64 := by decide +kernel

private theorem box21932_7_gram13_run : box21932_7_gram3_right.bind (run row21932Orientation.signs 71 0xa396a9b5a67463a263727642954095baa5b9a9b59573a53297819871957142314031972154217321a960976094609210321071a4a674a27497647064a2439143a04343a260727642a342a142a0427042a7327532a132423140317321532143215021946021303210a274a24343a260727642a34270324231403121303210a274a743a24343727321432121303210) = box21932_7_gram13_run64 :=
  run_from_eq row21932Orientation.signs 32 39 0xa396a9b5a67463a263727642954095baa5b9a9b59573a53297819871957142314031972154217321a960976094609210321071a4a674a27497647064a2439143a04343a260727642a342a142a0427042a7327532a132423140317321532143215021946021303210a274a24343a260727642a34270324231403121303210a274a743a24343727321432121303210 box21932_7_gram13_run0_eq (run_from_eq row21932Orientation.signs 32 7 0xa396a9b5a67463a263727642954095baa5b9a9b59573a53297819871957142314031972154217321a960976094609210321071a4a674a27497647064a2439143a04343a260727642a342a142a042 box21932_7_gram13_run32_eq (box21932_7_gram13_run64_eq))

def box21932_7_gram13 : Tree 12 := .close 71 0xa396a9b5a67463a263727642954095baa5b9a9b59573a53297819871957142314031972154217321a960976094609210321071a4a674a27497647064a2439143a04343a260727642a342a142a0427042a7327532a132423140317321532143215021946021303210a274a24343a260727642a34270324231403121303210a274a743a24343727321432121303210
private theorem box21932_7_gram13_checked : box21932_7_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram13_run (by decide +kernel)

def box21932_7_gram3 : Tree 12 := .split 0 0x0 1 2 (82025656999830) box21932_7_gram4 box21932_7_gram13
private theorem box21932_7_gram3_checked : box21932_7_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram3_run box21932_7_gram3_left_eq box21932_7_gram3_right_eq box21932_7_gram4_checked box21932_7_gram13_checked

def box21932_7_gram1 : Tree 12 := .split 12 0x321021532130321021532130321021532130321021532130 2 4 (-145138316111022) box21932_7_gram2 box21932_7_gram3
theorem box21932_7_gram1_checked : box21932_7_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram1_run box21932_7_gram1_left_eq box21932_7_gram1_right_eq box21932_7_gram2_checked box21932_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
