module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds

/-! # Gram checks for row 21932 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram0_left.bind (run row21932Orientation.signs 16 0x4231321021532130321021532130321021532130321021534351213054203210))).map Grid.toRows)
private def box21932_5_gram1_run0 : Option (Grid 12) := box21932_5_gram1_run0Rows.map Grid.ofRows
private theorem box21932_5_gram1_run0_eq : (box21932_5_gram0_left.bind (run row21932Orientation.signs 16 0x4231321021532130321021532130321021532130321021534351213054203210)) = box21932_5_gram1_run0 := by decide +kernel

private theorem box21932_5_gram1_run : box21932_5_gram0_left.bind (run row21932Orientation.signs 16 0x4231321021532130321021532130321021532130321021534351213054203210) = box21932_5_gram1_run0 :=
  box21932_5_gram1_run0_eq

private def box21932_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram1_run0 0 0 2 4 (-146239471378870) false).map Grid.toRows)
private def box21932_5_gram1_left : Option (Grid 12) := box21932_5_gram1_leftRows.map Grid.ofRows
private theorem box21932_5_gram1_left_eq : splitChild? row21932Orientation.signs box21932_5_gram1_run0 0 0 2 4 (-146239471378870) false = box21932_5_gram1_left := by decide +kernel

private def box21932_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram1_run0 0 0 2 4 (-146239471378870) true).map Grid.toRows)
private def box21932_5_gram1_right : Option (Grid 12) := box21932_5_gram1_rightRows.map Grid.ofRows
private theorem box21932_5_gram1_right_eq : splitChild? row21932Orientation.signs box21932_5_gram1_run0 0 0 2 4 (-146239471378870) true = box21932_5_gram1_right := by decide +kernel

private def box21932_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram1_left.bind (run row21932Orientation.signs 17 0x402121505042543143a253103210a2742174a743a243504243514231432121405420))).map Grid.toRows)
private def box21932_5_gram2_run0 : Option (Grid 12) := box21932_5_gram2_run0Rows.map Grid.ofRows
private theorem box21932_5_gram2_run0_eq : (box21932_5_gram1_left.bind (run row21932Orientation.signs 17 0x402121505042543143a253103210a2742174a743a243504243514231432121405420)) = box21932_5_gram2_run0 := by decide +kernel

private theorem box21932_5_gram2_run : box21932_5_gram1_left.bind (run row21932Orientation.signs 17 0x402121505042543143a253103210a2742174a743a243504243514231432121405420) = box21932_5_gram2_run0 :=
  box21932_5_gram2_run0_eq

def box21932_5_gram2 : Tree 12 := .close 17 0x402121505042543143a253103210a2742174a743a243504243514231432121405420
private theorem box21932_5_gram2_checked : box21932_5_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram2_run (by decide +kernel)

private theorem box21932_5_gram3_run : box21932_5_gram1_right.bind (run row21932Orientation.signs 0 0x0) = box21932_5_gram1_right :=
  run_from_zero row21932Orientation.signs 0 box21932_5_gram1_right

private def box21932_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram1_right 0 0 1 2 (80448472648799) false).map Grid.toRows)
private def box21932_5_gram3_left : Option (Grid 12) := box21932_5_gram3_leftRows.map Grid.ofRows
private theorem box21932_5_gram3_left_eq : splitChild? row21932Orientation.signs box21932_5_gram1_right 0 0 1 2 (80448472648799) false = box21932_5_gram3_left := by decide +kernel

private def box21932_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram1_right 0 0 1 2 (80448472648799) true).map Grid.toRows)
private def box21932_5_gram3_right : Option (Grid 12) := box21932_5_gram3_rightRows.map Grid.ofRows
private theorem box21932_5_gram3_right_eq : splitChild? row21932Orientation.signs box21932_5_gram1_right 0 0 1 2 (80448472648799) true = box21932_5_gram3_right := by decide +kernel

private def box21932_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram3_left.bind (run row21932Orientation.signs 9 0x827170515321502132102153321021535321))).map Grid.toRows)
private def box21932_5_gram4_run0 : Option (Grid 12) := box21932_5_gram4_run0Rows.map Grid.ofRows
private theorem box21932_5_gram4_run0_eq : (box21932_5_gram3_left.bind (run row21932Orientation.signs 9 0x827170515321502132102153321021535321)) = box21932_5_gram4_run0 := by decide +kernel

private theorem box21932_5_gram4_run : box21932_5_gram3_left.bind (run row21932Orientation.signs 9 0x827170515321502132102153321021535321) = box21932_5_gram4_run0 :=
  box21932_5_gram4_run0_eq

private def box21932_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram4_run0 0 0 2 4 (-126135316689244) false).map Grid.toRows)
private def box21932_5_gram4_left : Option (Grid 12) := box21932_5_gram4_leftRows.map Grid.ofRows
private theorem box21932_5_gram4_left_eq : splitChild? row21932Orientation.signs box21932_5_gram4_run0 0 0 2 4 (-126135316689244) false = box21932_5_gram4_left := by decide +kernel

private def box21932_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram4_run0 0 0 2 4 (-126135316689244) true).map Grid.toRows)
private def box21932_5_gram4_right : Option (Grid 12) := box21932_5_gram4_rightRows.map Grid.ofRows
private theorem box21932_5_gram4_right_eq : splitChild? row21932Orientation.signs box21932_5_gram4_run0 0 0 2 4 (-126135316689244) true = box21932_5_gram4_right := by decide +kernel

private def box21932_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram4_left.bind (run row21932Orientation.signs 32 0xa274a732a13240319853a24343a2a3429540a274a73240319460a24343a2a3424031a27443a2a732a24343a2a342a27497647064a743a24386724372764243515421))).map Grid.toRows)
private def box21932_5_gram5_run0 : Option (Grid 12) := box21932_5_gram5_run0Rows.map Grid.ofRows
private theorem box21932_5_gram5_run0_eq : (box21932_5_gram4_left.bind (run row21932Orientation.signs 32 0xa274a732a13240319853a24343a2a3429540a274a73240319460a24343a2a3424031a27443a2a732a24343a2a342a27497647064a743a24386724372764243515421)) = box21932_5_gram5_run0 := by decide +kernel

private def box21932_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram5_run0.bind (run row21932Orientation.signs 1 0xa274))).map Grid.toRows)
private def box21932_5_gram5_run32 : Option (Grid 12) := box21932_5_gram5_run32Rows.map Grid.ofRows
private theorem box21932_5_gram5_run32_eq : (box21932_5_gram5_run0.bind (run row21932Orientation.signs 1 0xa274)) = box21932_5_gram5_run32 := by decide +kernel

private theorem box21932_5_gram5_run : box21932_5_gram4_left.bind (run row21932Orientation.signs 33 0xa274a732a13240319853a24343a2a3429540a274a73240319460a24343a2a3424031a27443a2a732a24343a2a342a27497647064a743a24386724372764243515421) = box21932_5_gram5_run32 :=
  run_from_eq row21932Orientation.signs 32 1 0xa274a732a13240319853a24343a2a3429540a274a73240319460a24343a2a3424031a27443a2a732a24343a2a342a27497647064a743a24386724372764243515421 box21932_5_gram5_run0_eq (box21932_5_gram5_run32_eq)

private def box21932_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram5_run32 0 0 1 2 (64930738573618) false).map Grid.toRows)
private def box21932_5_gram5_left : Option (Grid 12) := box21932_5_gram5_leftRows.map Grid.ofRows
private theorem box21932_5_gram5_left_eq : splitChild? row21932Orientation.signs box21932_5_gram5_run32 0 0 1 2 (64930738573618) false = box21932_5_gram5_left := by decide +kernel

private def box21932_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram5_run32 0 0 1 2 (64930738573618) true).map Grid.toRows)
private def box21932_5_gram5_right : Option (Grid 12) := box21932_5_gram5_rightRows.map Grid.ofRows
private theorem box21932_5_gram5_right_eq : splitChild? row21932Orientation.signs box21932_5_gram5_run32 0 0 1 2 (64930738573618) true = box21932_5_gram5_right := by decide +kernel

private def box21932_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram5_left.bind (run row21932Orientation.signs 32 0xa396a9b5a674957363727642a342a732a532753297819871a341a241423197217321532197609230213073204320321071a42153914363a243a26072a142a732a1327032435132515421732153219460))).map Grid.toRows)
private def box21932_5_gram6_run0 : Option (Grid 12) := box21932_5_gram6_run0Rows.map Grid.ofRows
private theorem box21932_5_gram6_run0_eq : (box21932_5_gram5_left.bind (run row21932Orientation.signs 32 0xa396a9b5a674957363727642a342a732a532753297819871a341a241423197217321532197609230213073204320321071a42153914363a243a26072a142a732a1327032435132515421732153219460)) = box21932_5_gram6_run0 := by decide +kernel

private def box21932_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram6_run0.bind (run row21932Orientation.signs 8 0xa396a9b5a674957363727642a342a732))).map Grid.toRows)
private def box21932_5_gram6_run32 : Option (Grid 12) := box21932_5_gram6_run32Rows.map Grid.ofRows
private theorem box21932_5_gram6_run32_eq : (box21932_5_gram6_run0.bind (run row21932Orientation.signs 8 0xa396a9b5a674957363727642a342a732)) = box21932_5_gram6_run32 := by decide +kernel

private theorem box21932_5_gram6_run : box21932_5_gram5_left.bind (run row21932Orientation.signs 40 0xa396a9b5a674957363727642a342a732a532753297819871a341a241423197217321532197609230213073204320321071a42153914363a243a26072a142a732a1327032435132515421732153219460) = box21932_5_gram6_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0xa396a9b5a674957363727642a342a732a532753297819871a341a241423197217321532197609230213073204320321071a42153914363a243a26072a142a732a1327032435132515421732153219460 box21932_5_gram6_run0_eq (box21932_5_gram6_run32_eq)

def box21932_5_gram6 : Tree 12 := .close 40 0xa396a9b5a674957363727642a342a732a532753297819871a341a241423197217321532197609230213073204320321071a42153914363a243a26072a142a732a1327032435132515421732153219460
private theorem box21932_5_gram6_checked : box21932_5_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram6_run (by decide +kernel)

private def box21932_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram5_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674957363a2637276427342a732a53275329781987195719861a341423197217321a96097609160921071a4a674a274617471648693a2439143a04363a243a26372617260727642a142a0427042a732a132a241423140317321532143213210))).map Grid.toRows)
private def box21932_5_gram7_run0 : Option (Grid 12) := box21932_5_gram7_run0Rows.map Grid.ofRows
private theorem box21932_5_gram7_run0_eq : (box21932_5_gram5_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674957363a2637276427342a732a53275329781987195719861a341423197217321a96097609160921071a4a674a274617471648693a2439143a04363a243a26372617260727642a142a0427042a732a132a241423140317321532143213210)) = box21932_5_gram7_run0 := by decide +kernel

private def box21932_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram7_run0.bind (run row21932Orientation.signs 21 0x53baa5b9b3a9a396a9b5a674957363a2637276427342a732a53275329781987195719861a34142319721))).map Grid.toRows)
private def box21932_5_gram7_run32 : Option (Grid 12) := box21932_5_gram7_run32Rows.map Grid.ofRows
private theorem box21932_5_gram7_run32_eq : (box21932_5_gram7_run0.bind (run row21932Orientation.signs 21 0x53baa5b9b3a9a396a9b5a674957363a2637276427342a732a53275329781987195719861a34142319721)) = box21932_5_gram7_run32 := by decide +kernel

private theorem box21932_5_gram7_run : box21932_5_gram5_right.bind (run row21932Orientation.signs 53 0x53baa5b9b3a9a396a9b5a674957363a2637276427342a732a53275329781987195719861a341423197217321a96097609160921071a4a674a274617471648693a2439143a04363a243a26372617260727642a142a0427042a732a132a241423140317321532143213210) = box21932_5_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 21 0x53baa5b9b3a9a396a9b5a674957363a2637276427342a732a53275329781987195719861a341423197217321a96097609160921071a4a674a274617471648693a2439143a04363a243a26372617260727642a142a0427042a732a132a241423140317321532143213210 box21932_5_gram7_run0_eq (box21932_5_gram7_run32_eq)

def box21932_5_gram7 : Tree 12 := .close 53 0x53baa5b9b3a9a396a9b5a674957363a2637276427342a732a53275329781987195719861a341423197217321a96097609160921071a4a674a274617471648693a2439143a04363a243a26372617260727642a142a0427042a732a132a241423140317321532143213210
private theorem box21932_5_gram7_checked : box21932_5_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram7_run (by decide +kernel)

def box21932_5_gram5 : Tree 12 := .split 33 0xa274a732a13240319853a24343a2a3429540a274a73240319460a24343a2a3424031a27443a2a732a24343a2a342a27497647064a743a24386724372764243515421 1 2 (64930738573618) box21932_5_gram6 box21932_5_gram7
private theorem box21932_5_gram5_checked : box21932_5_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram5_run box21932_5_gram5_left_eq box21932_5_gram5_right_eq box21932_5_gram6_checked box21932_5_gram7_checked

private theorem box21932_5_gram8_run : box21932_5_gram4_right.bind (run row21932Orientation.signs 0 0x0) = box21932_5_gram4_right :=
  run_from_zero row21932Orientation.signs 0 box21932_5_gram4_right

private def box21932_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram4_right 0 0 1 2 (64930738573618) false).map Grid.toRows)
private def box21932_5_gram8_left : Option (Grid 12) := box21932_5_gram8_leftRows.map Grid.ofRows
private theorem box21932_5_gram8_left_eq : splitChild? row21932Orientation.signs box21932_5_gram4_right 0 0 1 2 (64930738573618) false = box21932_5_gram8_left := by decide +kernel

private def box21932_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram4_right 0 0 1 2 (64930738573618) true).map Grid.toRows)
private def box21932_5_gram8_right : Option (Grid 12) := box21932_5_gram8_rightRows.map Grid.ofRows
private theorem box21932_5_gram8_right_eq : splitChild? row21932Orientation.signs box21932_5_gram4_right 0 0 1 2 (64930738573618) true = box21932_5_gram8_right := by decide +kernel

private def box21932_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram8_left.bind (run row21932Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box21932_5_gram9_run0 : Option (Grid 12) := box21932_5_gram9_run0Rows.map Grid.ofRows
private theorem box21932_5_gram9_run0_eq : (box21932_5_gram8_left.bind (run row21932Orientation.signs 5 0x50212150502121303251)) = box21932_5_gram9_run0 := by decide +kernel

private theorem box21932_5_gram9_run : box21932_5_gram8_left.bind (run row21932Orientation.signs 5 0x50212150502121303251) = box21932_5_gram9_run0 :=
  box21932_5_gram9_run0_eq

def box21932_5_gram9 : Tree 12 := .close 5 0x50212150502121303251
private theorem box21932_5_gram9_checked : box21932_5_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram9_run (by decide +kernel)

private def box21932_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram8_right.bind (run row21932Orientation.signs 7 0xa274a74343727321432170213210))).map Grid.toRows)
private def box21932_5_gram10_run0 : Option (Grid 12) := box21932_5_gram10_run0Rows.map Grid.ofRows
private theorem box21932_5_gram10_run0_eq : (box21932_5_gram8_right.bind (run row21932Orientation.signs 7 0xa274a74343727321432170213210)) = box21932_5_gram10_run0 := by decide +kernel

private theorem box21932_5_gram10_run : box21932_5_gram8_right.bind (run row21932Orientation.signs 7 0xa274a74343727321432170213210) = box21932_5_gram10_run0 :=
  box21932_5_gram10_run0_eq

private def box21932_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram10_run0 0 0 2 4 (-116083239344431) false).map Grid.toRows)
private def box21932_5_gram10_left : Option (Grid 12) := box21932_5_gram10_leftRows.map Grid.ofRows
private theorem box21932_5_gram10_left_eq : splitChild? row21932Orientation.signs box21932_5_gram10_run0 0 0 2 4 (-116083239344431) false = box21932_5_gram10_left := by decide +kernel

private def box21932_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram10_run0 0 0 2 4 (-116083239344431) true).map Grid.toRows)
private def box21932_5_gram10_right : Option (Grid 12) := box21932_5_gram10_rightRows.map Grid.ofRows
private theorem box21932_5_gram10_right_eq : splitChild? row21932Orientation.signs box21932_5_gram10_run0 0 0 2 4 (-116083239344431) true = box21932_5_gram10_right := by decide +kernel

private def box21932_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram10_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674957363a26372a732a53297819871a96095baa5b9a9b5a674a27495736072a342a732a5327532a032978198719571986173217021a96097609160a674a2749764716470649163a743a24343a286726372617260727642a342a0427042a032a24140314321))).map Grid.toRows)
private def box21932_5_gram11_run0 : Option (Grid 12) := box21932_5_gram11_run0Rows.map Grid.ofRows
private theorem box21932_5_gram11_run0_eq : (box21932_5_gram10_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674957363a26372a732a53297819871a96095baa5b9a9b5a674a27495736072a342a732a5327532a032978198719571986173217021a96097609160a674a2749764716470649163a743a24343a286726372617260727642a342a0427042a032a24140314321)) = box21932_5_gram11_run0 := by decide +kernel

private def box21932_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram11_run0.bind (run row21932Orientation.signs 24 0x53baa5b9b3a9a396a9b5a674957363a26372a732a53297819871a96095baa5b9a9b5a674a27495736072a342a732a532))).map Grid.toRows)
private def box21932_5_gram11_run32 : Option (Grid 12) := box21932_5_gram11_run32Rows.map Grid.ofRows
private theorem box21932_5_gram11_run32_eq : (box21932_5_gram11_run0.bind (run row21932Orientation.signs 24 0x53baa5b9b3a9a396a9b5a674957363a26372a732a53297819871a96095baa5b9a9b5a674a27495736072a342a732a532)) = box21932_5_gram11_run32 := by decide +kernel

private theorem box21932_5_gram11_run : box21932_5_gram10_left.bind (run row21932Orientation.signs 56 0x53baa5b9b3a9a396a9b5a674957363a26372a732a53297819871a96095baa5b9a9b5a674a27495736072a342a732a5327532a032978198719571986173217021a96097609160a674a2749764716470649163a743a24343a286726372617260727642a342a0427042a032a24140314321) = box21932_5_gram11_run32 :=
  run_from_eq row21932Orientation.signs 32 24 0x53baa5b9b3a9a396a9b5a674957363a26372a732a53297819871a96095baa5b9a9b5a674a27495736072a342a732a5327532a032978198719571986173217021a96097609160a674a2749764716470649163a743a24343a286726372617260727642a342a0427042a032a24140314321 box21932_5_gram11_run0_eq (box21932_5_gram11_run32_eq)

def box21932_5_gram11 : Tree 12 := .close 56 0x53baa5b9b3a9a396a9b5a674957363a26372a732a53297819871a96095baa5b9a9b5a674a27495736072a342a732a5327532a032978198719571986173217021a96097609160a674a2749764716470649163a743a24343a286726372617260727642a342a0427042a032a24140314321
private theorem box21932_5_gram11_checked : box21932_5_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram11_run (by decide +kernel)

private def box21932_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram10_right.bind (run row21932Orientation.signs 32 0x9453946095baa5b9a9b59573a532978195717321a960a5b9a086a9b5a674a2747164869395736072a3426142a732a53275328032978198718671957182715421a96097609160a674a274976471647064a743a2439143a04386726372617260727642a34273427142a0427042543140314321))).map Grid.toRows)
private def box21932_5_gram12_run0 : Option (Grid 12) := box21932_5_gram12_run0Rows.map Grid.ofRows
private theorem box21932_5_gram12_run0_eq : (box21932_5_gram10_right.bind (run row21932Orientation.signs 32 0x9453946095baa5b9a9b59573a532978195717321a960a5b9a086a9b5a674a2747164869395736072a3426142a732a53275328032978198718671957182715421a96097609160a674a274976471647064a743a2439143a04386726372617260727642a34273427142a0427042543140314321)) = box21932_5_gram12_run0 := by decide +kernel

private def box21932_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram12_run0.bind (run row21932Orientation.signs 25 0x9453946095baa5b9a9b59573a532978195717321a960a5b9a086a9b5a674a2747164869395736072a3426142a732a5327532))).map Grid.toRows)
private def box21932_5_gram12_run32 : Option (Grid 12) := box21932_5_gram12_run32Rows.map Grid.ofRows
private theorem box21932_5_gram12_run32_eq : (box21932_5_gram12_run0.bind (run row21932Orientation.signs 25 0x9453946095baa5b9a9b59573a532978195717321a960a5b9a086a9b5a674a2747164869395736072a3426142a732a5327532)) = box21932_5_gram12_run32 := by decide +kernel

private theorem box21932_5_gram12_run : box21932_5_gram10_right.bind (run row21932Orientation.signs 57 0x9453946095baa5b9a9b59573a532978195717321a960a5b9a086a9b5a674a2747164869395736072a3426142a732a53275328032978198718671957182715421a96097609160a674a274976471647064a743a2439143a04386726372617260727642a34273427142a0427042543140314321) = box21932_5_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 25 0x9453946095baa5b9a9b59573a532978195717321a960a5b9a086a9b5a674a2747164869395736072a3426142a732a53275328032978198718671957182715421a96097609160a674a274976471647064a743a2439143a04386726372617260727642a34273427142a0427042543140314321 box21932_5_gram12_run0_eq (box21932_5_gram12_run32_eq)

def box21932_5_gram12 : Tree 12 := .close 57 0x9453946095baa5b9a9b59573a532978195717321a960a5b9a086a9b5a674a2747164869395736072a3426142a732a53275328032978198718671957182715421a96097609160a674a274976471647064a743a2439143a04386726372617260727642a34273427142a0427042543140314321
private theorem box21932_5_gram12_checked : box21932_5_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram12_run (by decide +kernel)

def box21932_5_gram10 : Tree 12 := .split 7 0xa274a74343727321432170213210 2 4 (-116083239344431) box21932_5_gram11 box21932_5_gram12
private theorem box21932_5_gram10_checked : box21932_5_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram10_run box21932_5_gram10_left_eq box21932_5_gram10_right_eq box21932_5_gram11_checked box21932_5_gram12_checked

def box21932_5_gram8 : Tree 12 := .split 0 0x0 1 2 (64930738573618) box21932_5_gram9 box21932_5_gram10
private theorem box21932_5_gram8_checked : box21932_5_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram8_run box21932_5_gram8_left_eq box21932_5_gram8_right_eq box21932_5_gram9_checked box21932_5_gram10_checked

def box21932_5_gram4 : Tree 12 := .split 9 0x827170515321502132102153321021535321 2 4 (-126135316689244) box21932_5_gram5 box21932_5_gram8
private theorem box21932_5_gram4_checked : box21932_5_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram4_run box21932_5_gram4_left_eq box21932_5_gram4_right_eq box21932_5_gram5_checked box21932_5_gram8_checked

private def box21932_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram3_right.bind (run row21932Orientation.signs 32 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a0329571423170215021a96097609460954071a4a674a27497647064a24343a260727642a342a142a042a7327532a132a0324231403154217321946021303210a2747064a24343a260727642a3427032423140314321502121303210a2747064a743a24343a2607276427032423140317321432121303210a274a743a2434372432121303210))).map Grid.toRows)
private def box21932_5_gram13_run0 : Option (Grid 12) := box21932_5_gram13_run0Rows.map Grid.ofRows
private theorem box21932_5_gram13_run0_eq : (box21932_5_gram3_right.bind (run row21932Orientation.signs 32 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a0329571423170215021a96097609460954071a4a674a27497647064a24343a260727642a342a142a042a7327532a132a0324231403154217321946021303210a2747064a24343a260727642a3427032423140314321502121303210a2747064a743a24343a2607276427032423140317321432121303210a274a743a2434372432121303210)) = box21932_5_gram13_run0 := by decide +kernel

private def box21932_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram13_run0.bind (run row21932Orientation.signs 32 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a0329571423170215021a96097609460954071a4a674a27497647064a24343a260727642a342a142a042a7327532a132a0324231403154217321946021303210a2747064a243))).map Grid.toRows)
private def box21932_5_gram13_run32 : Option (Grid 12) := box21932_5_gram13_run32Rows.map Grid.ofRows
private theorem box21932_5_gram13_run32_eq : (box21932_5_gram13_run0.bind (run row21932Orientation.signs 32 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a0329571423170215021a96097609460954071a4a674a27497647064a24343a260727642a342a142a042a7327532a132a0324231403154217321946021303210a2747064a243)) = box21932_5_gram13_run32 := by decide +kernel

private def box21932_5_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram13_run32.bind (run row21932Orientation.signs 27 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a03295714231))).map Grid.toRows)
private def box21932_5_gram13_run64 : Option (Grid 12) := box21932_5_gram13_run64Rows.map Grid.ofRows
private theorem box21932_5_gram13_run64_eq : (box21932_5_gram13_run32.bind (run row21932Orientation.signs 27 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a03295714231)) = box21932_5_gram13_run64 := by decide +kernel

private theorem box21932_5_gram13_run : box21932_5_gram3_right.bind (run row21932Orientation.signs 91 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a0329571423170215021a96097609460954071a4a674a27497647064a24343a260727642a342a142a042a7327532a132a0324231403154217321946021303210a2747064a24343a260727642a3427032423140314321502121303210a2747064a743a24343a2607276427032423140317321432121303210a274a743a2434372432121303210) = box21932_5_gram13_run64 :=
  run_from_eq row21932Orientation.signs 32 59 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a0329571423170215021a96097609460954071a4a674a27497647064a24343a260727642a342a142a042a7327532a132a0324231403154217321946021303210a2747064a24343a260727642a3427032423140314321502121303210a2747064a743a24343a2607276427032423140317321432121303210a274a743a2434372432121303210 box21932_5_gram13_run0_eq (run_from_eq row21932Orientation.signs 32 27 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a0329571423170215021a96097609460954071a4a674a27497647064a24343a260727642a342a142a042a7327532a132a0324231403154217321946021303210a2747064a243 box21932_5_gram13_run32_eq (box21932_5_gram13_run64_eq))

def box21932_5_gram13 : Tree 12 := .close 91 0x9453532154909460945095baa5b9a9b543a2a532a960954095baa5b9a9b5a674a274a24343a260727642a342a732a532a0329571423170215021a96097609460954071a4a674a27497647064a24343a260727642a342a142a042a7327532a132a0324231403154217321946021303210a2747064a24343a260727642a3427032423140314321502121303210a2747064a743a24343a2607276427032423140317321432121303210a274a743a2434372432121303210
private theorem box21932_5_gram13_checked : box21932_5_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram13_run (by decide +kernel)

def box21932_5_gram3 : Tree 12 := .split 0 0x0 1 2 (80448472648799) box21932_5_gram4 box21932_5_gram13
private theorem box21932_5_gram3_checked : box21932_5_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram3_run box21932_5_gram3_left_eq box21932_5_gram3_right_eq box21932_5_gram4_checked box21932_5_gram13_checked

def box21932_5_gram1 : Tree 12 := .split 16 0x4231321021532130321021532130321021532130321021534351213054203210 2 4 (-146239471378870) box21932_5_gram2 box21932_5_gram3
theorem box21932_5_gram1_checked : box21932_5_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram1_run box21932_5_gram1_left_eq box21932_5_gram1_right_eq box21932_5_gram2_checked box21932_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
