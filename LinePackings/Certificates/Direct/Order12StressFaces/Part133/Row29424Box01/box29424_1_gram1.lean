module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box01.Bounds

/-! # Gram checks for row 29424 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram0_left.bind (run row29424Orientation.signs 1 0x8720))).map Grid.toRows)
private def box29424_1_gram1_run0 : Option (Grid 12) := box29424_1_gram1_run0Rows.map Grid.ofRows
private theorem box29424_1_gram1_run0_eq : (box29424_1_gram0_left.bind (run row29424Orientation.signs 1 0x8720)) = box29424_1_gram1_run0 := by decide +kernel

private theorem box29424_1_gram1_run : box29424_1_gram0_left.bind (run row29424Orientation.signs 1 0x8720) = box29424_1_gram1_run0 :=
  box29424_1_gram1_run0_eq

private def box29424_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram1_run0 0 0 2 4 (-101355765683713) false).map Grid.toRows)
private def box29424_1_gram1_left : Option (Grid 12) := box29424_1_gram1_leftRows.map Grid.ofRows
private theorem box29424_1_gram1_left_eq : splitChild? row29424Orientation.signs box29424_1_gram1_run0 0 0 2 4 (-101355765683713) false = box29424_1_gram1_left := by decide +kernel

private def box29424_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram1_run0 0 0 2 4 (-101355765683713) true).map Grid.toRows)
private def box29424_1_gram1_right : Option (Grid 12) := box29424_1_gram1_rightRows.map Grid.ofRows
private theorem box29424_1_gram1_right_eq : splitChild? row29424Orientation.signs box29424_1_gram1_run0 0 0 2 4 (-101355765683713) true = box29424_1_gram1_right := by decide +kernel

private def box29424_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram1_left.bind (run row29424Orientation.signs 25 0x8470874080626021768060846174806286216021768084708140617480626021768084708740812021748472602121408420))).map Grid.toRows)
private def box29424_1_gram2_run0 : Option (Grid 12) := box29424_1_gram2_run0Rows.map Grid.ofRows
private theorem box29424_1_gram2_run0_eq : (box29424_1_gram1_left.bind (run row29424Orientation.signs 25 0x8470874080626021768060846174806286216021768084708140617480626021768084708740812021748472602121408420)) = box29424_1_gram2_run0 := by decide +kernel

private theorem box29424_1_gram2_run : box29424_1_gram1_left.bind (run row29424Orientation.signs 25 0x8470874080626021768060846174806286216021768084708140617480626021768084708740812021748472602121408420) = box29424_1_gram2_run0 :=
  box29424_1_gram2_run0_eq

private def box29424_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram2_run0 0 0 2 4 (-141512408708802) false).map Grid.toRows)
private def box29424_1_gram2_left : Option (Grid 12) := box29424_1_gram2_leftRows.map Grid.ofRows
private theorem box29424_1_gram2_left_eq : splitChild? row29424Orientation.signs box29424_1_gram2_run0 0 0 2 4 (-141512408708802) false = box29424_1_gram2_left := by decide +kernel

private def box29424_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram2_run0 0 0 2 4 (-141512408708802) true).map Grid.toRows)
private def box29424_1_gram2_right : Option (Grid 12) := box29424_1_gram2_rightRows.map Grid.ofRows
private theorem box29424_1_gram2_right_eq : splitChild? row29424Orientation.signs box29424_1_gram2_run0 0 0 2 4 (-141512408708802) true = box29424_1_gram2_right := by decide +kernel

private def box29424_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram2_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_1_gram3_run0 : Option (Grid 12) := box29424_1_gram3_run0Rows.map Grid.ofRows
private theorem box29424_1_gram3_run0_eq : (box29424_1_gram2_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_1_gram3_run0 := by decide +kernel

private theorem box29424_1_gram3_run : box29424_1_gram2_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_1_gram3_run0 :=
  box29424_1_gram3_run0_eq

def box29424_1_gram3 : Tree 12 := .close 1 0x8420
private theorem box29424_1_gram3_checked : box29424_1_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_1_gram3_run (by decide +kernel)

private def box29424_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram2_right.bind (run row29424Orientation.signs 32 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174217450738672806270628142a4715471a051754160217680a47084708740854073407140a087a186a6846084617421745073a68286727062a47154717541862160217680a470a1708740734081407140a287a0872184608461748764a08286727062814280428621602176408140a28760846174217487648672847276428042))).map Grid.toRows)
private def box29424_1_gram4_run0 : Option (Grid 12) := box29424_1_gram4_run0Rows.map Grid.ofRows
private theorem box29424_1_gram4_run0_eq : (box29424_1_gram2_right.bind (run row29424Orientation.signs 32 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174217450738672806270628142a4715471a051754160217680a47084708740854073407140a087a186a6846084617421745073a68286727062a47154717541862160217680a470a1708740734081407140a287a0872184608461748764a08286727062814280428621602176408140a28760846174217487648672847276428042)) = box29424_1_gram4_run0 := by decide +kernel

private def box29424_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram4_run0.bind (run row29424Orientation.signs 32 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174217450738672806270628142a4715471a051754160217680a47084708740854073407140a087a186a6846084617421745073a68286727062a471547175418621))).map Grid.toRows)
private def box29424_1_gram4_run32 : Option (Grid 12) := box29424_1_gram4_run32Rows.map Grid.ofRows
private theorem box29424_1_gram4_run32_eq : (box29424_1_gram4_run0.bind (run row29424Orientation.signs 32 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174217450738672806270628142a4715471a051754160217680a47084708740854073407140a087a186a6846084617421745073a68286727062a471547175418621)) = box29424_1_gram4_run32 := by decide +kernel

private def box29424_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram4_run32.bind (run row29424Orientation.signs 32 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174))).map Grid.toRows)
private def box29424_1_gram4_run64 : Option (Grid 12) := box29424_1_gram4_run64Rows.map Grid.ofRows
private theorem box29424_1_gram4_run64_eq : (box29424_1_gram4_run32.bind (run row29424Orientation.signs 32 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174)) = box29424_1_gram4_run64 := by decide +kernel

private def box29424_1_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram4_run64.bind (run row29424Orientation.signs 16 0x408787a585a4876476828672806270625471862160217680a470847085407540))).map Grid.toRows)
private def box29424_1_gram4_run96 : Option (Grid 12) := box29424_1_gram4_run96Rows.map Grid.ofRows
private theorem box29424_1_gram4_run96_eq : (box29424_1_gram4_run64.bind (run row29424Orientation.signs 16 0x408787a585a4876476828672806270625471862160217680a470847085407540)) = box29424_1_gram4_run96 := by decide +kernel

private theorem box29424_1_gram4_run : box29424_1_gram2_right.bind (run row29424Orientation.signs 112 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174217450738672806270628142a4715471a051754160217680a47084708740854073407140a087a186a6846084617421745073a68286727062a47154717541862160217680a470a1708740734081407140a287a0872184608461748764a08286727062814280428621602176408140a28760846174217487648672847276428042) = box29424_1_gram4_run96 :=
  run_from_eq row29424Orientation.signs 32 80 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174217450738672806270628142a4715471a051754160217680a47084708740854073407140a087a186a6846084617421745073a68286727062a47154717541862160217680a470a1708740734081407140a287a0872184608461748764a08286727062814280428621602176408140a28760846174217487648672847276428042 box29424_1_gram4_run0_eq (run_from_eq row29424Orientation.signs 32 48 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174217450738672806270628142a4715471a051754160217680a47084708740854073407140a087a186a6846084617421745073a68286727062a471547175418621 box29424_1_gram4_run32_eq (run_from_eq row29424Orientation.signs 32 16 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174 box29424_1_gram4_run64_eq (box29424_1_gram4_run96_eq)))

def box29424_1_gram4 : Tree 12 := .close 112 0x408787a585a4876476828672806270625471862160217680a47084708540754081407140541075a885a750a4a08460846174217487648672806270625471a051754160217680a470847087408540714075a885a7a087a186a6846084a6746174217450738672806270628142a4715471a051754160217680a47084708740854073407140a087a186a6846084617421745073a68286727062a47154717541862160217680a470a1708740734081407140a287a0872184608461748764a08286727062814280428621602176408140a28760846174217487648672847276428042
private theorem box29424_1_gram4_checked : box29424_1_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box29424_1_gram4_run (by decide +kernel)

def box29424_1_gram2 : Tree 12 := .split 25 0x8470874080626021768060846174806286216021768084708140617480626021768084708740812021748472602121408420 2 4 (-141512408708802) box29424_1_gram3 box29424_1_gram4
private theorem box29424_1_gram2_checked : box29424_1_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_1_gram2_run box29424_1_gram2_left_eq box29424_1_gram2_right_eq box29424_1_gram3_checked box29424_1_gram4_checked

private def box29424_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram1_right.bind (run row29424Orientation.signs 16 0x3120324042303210324142312140217071403210706260312170617460747642))).map Grid.toRows)
private def box29424_1_gram5_run0 : Option (Grid 12) := box29424_1_gram5_run0Rows.map Grid.ofRows
private theorem box29424_1_gram5_run0_eq : (box29424_1_gram1_right.bind (run row29424Orientation.signs 16 0x3120324042303210324142312140217071403210706260312170617460747642)) = box29424_1_gram5_run0 := by decide +kernel

private theorem box29424_1_gram5_run : box29424_1_gram1_right.bind (run row29424Orientation.signs 16 0x3120324042303210324142312140217071403210706260312170617460747642) = box29424_1_gram5_run0 :=
  box29424_1_gram5_run0_eq

def box29424_1_gram5 : Tree 12 := .close 16 0x3120324042303210324142312140217071403210706260312170617460747642
private theorem box29424_1_gram5_checked : box29424_1_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box29424_1_gram5_run (by decide +kernel)

def box29424_1_gram1 : Tree 12 := .split 1 0x8720 2 4 (-101355765683713) box29424_1_gram2 box29424_1_gram5
theorem box29424_1_gram1_checked : box29424_1_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_1_gram1_run box29424_1_gram1_left_eq box29424_1_gram1_right_eq box29424_1_gram2_checked box29424_1_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
