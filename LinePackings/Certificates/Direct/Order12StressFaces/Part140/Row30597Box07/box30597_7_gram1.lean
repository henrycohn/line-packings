module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box07.Bounds

/-! # Gram checks for row 30597 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
private def box30597_7_gram1_run0 : Option (Grid 12) := box30597_7_gram1_run0Rows.map Grid.ofRows
private theorem box30597_7_gram1_run0_eq : (box30597_7_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_7_gram1_run0 := by decide +kernel

private theorem box30597_7_gram1_run : box30597_7_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_7_gram1_run0 :=
  box30597_7_gram1_run0_eq

private def box30597_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram1_run0 0 0 1 2 (119426332630103) false).map Grid.toRows)
private def box30597_7_gram1_left : Option (Grid 12) := box30597_7_gram1_leftRows.map Grid.ofRows
private theorem box30597_7_gram1_left_eq : splitChild? row30597Orientation.signs box30597_7_gram1_run0 0 0 1 2 (119426332630103) false = box30597_7_gram1_left := by decide +kernel

private def box30597_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram1_run0 0 0 1 2 (119426332630103) true).map Grid.toRows)
private def box30597_7_gram1_right : Option (Grid 12) := box30597_7_gram1_rightRows.map Grid.ofRows
private theorem box30597_7_gram1_right_eq : splitChild? row30597Orientation.signs box30597_7_gram1_run0 0 0 1 2 (119426332630103) true = box30597_7_gram1_right := by decide +kernel

private def box30597_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram1_left.bind (run row30597Orientation.signs 32 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175b76597b4b094917497647154b5a2b4a2b1a2715270526052b1425471b7614051a42150214021b576b0764076647542752175b765a2657154b5a2b4a2b1a27152705260525471b761a621a4215021b5764275a17521757154b7a2b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a621a17521757152))).map Grid.toRows)
private def box30597_7_gram2_run0 : Option (Grid 12) := box30597_7_gram2_run0Rows.map Grid.ofRows
private theorem box30597_7_gram2_run0_eq : (box30597_7_gram1_left.bind (run row30597Orientation.signs 32 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175b76597b4b094917497647154b5a2b4a2b1a2715270526052b1425471b7614051a42150214021b576b0764076647542752175b765a2657154b5a2b4a2b1a27152705260525471b761a621a4215021b5764275a17521757154b7a2b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a621a17521757152)) = box30597_7_gram2_run0 := by decide +kernel

private def box30597_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram2_run0.bind (run row30597Orientation.signs 32 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175b76597b4b094917497647154b5a2b4a2b1a2715270526052b1425471b7614051a42150214021b576b0764076647542752175b765a2657154b5a2b4a2b1a27152))).map Grid.toRows)
private def box30597_7_gram2_run32 : Option (Grid 12) := box30597_7_gram2_run32Rows.map Grid.ofRows
private theorem box30597_7_gram2_run32_eq : (box30597_7_gram2_run0.bind (run row30597Orientation.signs 32 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175b76597b4b094917497647154b5a2b4a2b1a2715270526052b1425471b7614051a42150214021b576b0764076647542752175b765a2657154b5a2b4a2b1a27152)) = box30597_7_gram2_run32 := by decide +kernel

private def box30597_7_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram2_run32.bind (run row30597Orientation.signs 29 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175))).map Grid.toRows)
private def box30597_7_gram2_run64 : Option (Grid 12) := box30597_7_gram2_run64Rows.map Grid.ofRows
private theorem box30597_7_gram2_run64_eq : (box30597_7_gram2_run32.bind (run row30597Orientation.signs 29 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175)) = box30597_7_gram2_run64 := by decide +kernel

private theorem box30597_7_gram2_run : box30597_7_gram1_left.bind (run row30597Orientation.signs 93 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175b76597b4b094917497647154b5a2b4a2b1a2715270526052b1425471b7614051a42150214021b576b0764076647542752175b765a2657154b5a2b4a2b1a27152705260525471b761a621a4215021b5764275a17521757154b7a2b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a621a17521757152) = box30597_7_gram2_run64 :=
  run_from_eq row30597Orientation.signs 32 61 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175b76597b4b094917497647154b5a2b4a2b1a2715270526052b1425471b7614051a42150214021b576b0764076647542752175b765a2657154b5a2b4a2b1a27152705260525471b761a621a4215021b5764275a17521757154b7a2b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a621a17521757152 box30597_7_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 29 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175b76597b4b094917497647154b5a2b4a2b1a2715270526052b1425471b7614051a42150214021b576b0764076647542752175b765a2657154b5a2b4a2b1a27152 box30597_7_gram2_run32_eq (box30597_7_gram2_run64_eq))

def box30597_7_gram2 : Tree 12 := .close 93 0x97b1b761b160b140914040b991b7b07697b4b194b0947154b4a2b1a271526152705260525471b76140519041a42150214021b76091b742752175b76597b4b094917497647154b5a2b4a2b1a2715270526052b1425471b7614051a42150214021b576b0764076647542752175b765a2657154b5a2b4a2b1a27152705260525471b761a621a4215021b5764275a17521757154b7a2b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a621a17521757152
private theorem box30597_7_gram2_checked : box30597_7_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram2_run (by decide +kernel)

private def box30597_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_7_gram3_run0 : Option (Grid 12) := box30597_7_gram3_run0Rows.map Grid.ofRows
private theorem box30597_7_gram3_run0_eq : (box30597_7_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_7_gram3_run0 := by decide +kernel

private theorem box30597_7_gram3_run : box30597_7_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_7_gram3_run0 :=
  box30597_7_gram3_run0_eq

private def box30597_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram3_run0 0 0 1 10 (95781475969534) false).map Grid.toRows)
private def box30597_7_gram3_left : Option (Grid 12) := box30597_7_gram3_leftRows.map Grid.ofRows
private theorem box30597_7_gram3_left_eq : splitChild? row30597Orientation.signs box30597_7_gram3_run0 0 0 1 10 (95781475969534) false = box30597_7_gram3_left := by decide +kernel

private def box30597_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram3_run0 0 0 1 10 (95781475969534) true).map Grid.toRows)
private def box30597_7_gram3_right : Option (Grid 12) := box30597_7_gram3_rightRows.map Grid.ofRows
private theorem box30597_7_gram3_right_eq : splitChild? row30597Orientation.signs box30597_7_gram3_run0 0 0 1 10 (95781475969534) true = box30597_7_gram3_right := by decide +kernel

private def box30597_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_7_gram4_run0 : Option (Grid 12) := box30597_7_gram4_run0Rows.map Grid.ofRows
private theorem box30597_7_gram4_run0_eq : (box30597_7_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_7_gram4_run0 := by decide +kernel

private theorem box30597_7_gram4_run : box30597_7_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_7_gram4_run0 :=
  box30597_7_gram4_run0_eq

private def box30597_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram4_run0 0 0 1 2 (151081264972334) false).map Grid.toRows)
private def box30597_7_gram4_left : Option (Grid 12) := box30597_7_gram4_leftRows.map Grid.ofRows
private theorem box30597_7_gram4_left_eq : splitChild? row30597Orientation.signs box30597_7_gram4_run0 0 0 1 2 (151081264972334) false = box30597_7_gram4_left := by decide +kernel

private def box30597_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram4_run0 0 0 1 2 (151081264972334) true).map Grid.toRows)
private def box30597_7_gram4_right : Option (Grid 12) := box30597_7_gram4_rightRows.map Grid.ofRows
private theorem box30597_7_gram4_right_eq : splitChild? row30597Orientation.signs box30597_7_gram4_run0 0 0 1 2 (151081264972334) true = box30597_7_gram4_right := by decide +kernel

private def box30597_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram4_left.bind (run row30597Orientation.signs 32 0xa174a4b2b492921092ba91b79075975495b792769754b76196ba95bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021))).map Grid.toRows)
private def box30597_7_gram5_run0 : Option (Grid 12) := box30597_7_gram5_run0Rows.map Grid.ofRows
private theorem box30597_7_gram5_run0_eq : (box30597_7_gram4_left.bind (run row30597Orientation.signs 32 0xa174a4b2b492921092ba91b79075975495b792769754b76196ba95bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021)) = box30597_7_gram5_run0 := by decide +kernel

private def box30597_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram5_run0.bind (run row30597Orientation.signs 7 0xa174a4b2b492921092ba91b79075))).map Grid.toRows)
private def box30597_7_gram5_run32 : Option (Grid 12) := box30597_7_gram5_run32Rows.map Grid.ofRows
private theorem box30597_7_gram5_run32_eq : (box30597_7_gram5_run0.bind (run row30597Orientation.signs 7 0xa174a4b2b492921092ba91b79075)) = box30597_7_gram5_run32 := by decide +kernel

private theorem box30597_7_gram5_run : box30597_7_gram4_left.bind (run row30597Orientation.signs 39 0xa174a4b2b492921092ba91b79075975495b792769754b76196ba95bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021) = box30597_7_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0xa174a4b2b492921092ba91b79075975495b792769754b76196ba95bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021 box30597_7_gram5_run0_eq (box30597_7_gram5_run32_eq)

def box30597_7_gram5 : Tree 12 := .close 39 0xa174a4b2b492921092ba91b79075975495b792769754b76196ba95bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021
private theorem box30597_7_gram5_checked : box30597_7_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram5_run (by decide +kernel)

private def box30597_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram4_right.bind (run row30597Orientation.signs 10 0xa265a451a675a751312032107152615231203210))).map Grid.toRows)
private def box30597_7_gram6_run0 : Option (Grid 12) := box30597_7_gram6_run0Rows.map Grid.ofRows
private theorem box30597_7_gram6_run0_eq : (box30597_7_gram4_right.bind (run row30597Orientation.signs 10 0xa265a451a675a751312032107152615231203210)) = box30597_7_gram6_run0 := by decide +kernel

private theorem box30597_7_gram6_run : box30597_7_gram4_right.bind (run row30597Orientation.signs 10 0xa265a451a675a751312032107152615231203210) = box30597_7_gram6_run0 :=
  box30597_7_gram6_run0_eq

private def box30597_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram6_run0 0 0 1 10 (77287826898794) false).map Grid.toRows)
private def box30597_7_gram6_left : Option (Grid 12) := box30597_7_gram6_leftRows.map Grid.ofRows
private theorem box30597_7_gram6_left_eq : splitChild? row30597Orientation.signs box30597_7_gram6_run0 0 0 1 10 (77287826898794) false = box30597_7_gram6_left := by decide +kernel

private def box30597_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram6_run0 0 0 1 10 (77287826898794) true).map Grid.toRows)
private def box30597_7_gram6_right : Option (Grid 12) := box30597_7_gram6_rightRows.map Grid.ofRows
private theorem box30597_7_gram6_right_eq : splitChild? row30597Orientation.signs box30597_7_gram6_run0 0 0 1 10 (77287826898794) true = box30597_7_gram6_right := by decide +kernel

private def box30597_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram6_left.bind (run row30597Orientation.signs 8 0x806181a5a265a45185a7a675a75171a5))).map Grid.toRows)
private def box30597_7_gram7_run0 : Option (Grid 12) := box30597_7_gram7_run0Rows.map Grid.ofRows
private theorem box30597_7_gram7_run0_eq : (box30597_7_gram6_left.bind (run row30597Orientation.signs 8 0x806181a5a265a45185a7a675a75171a5)) = box30597_7_gram7_run0 := by decide +kernel

private theorem box30597_7_gram7_run : box30597_7_gram6_left.bind (run row30597Orientation.signs 8 0x806181a5a265a45185a7a675a75171a5) = box30597_7_gram7_run0 :=
  box30597_7_gram7_run0_eq

private def box30597_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram7_run0 0 0 1 2 (163402127672226) false).map Grid.toRows)
private def box30597_7_gram7_left : Option (Grid 12) := box30597_7_gram7_leftRows.map Grid.ofRows
private theorem box30597_7_gram7_left_eq : splitChild? row30597Orientation.signs box30597_7_gram7_run0 0 0 1 2 (163402127672226) false = box30597_7_gram7_left := by decide +kernel

private def box30597_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram7_run0 0 0 1 2 (163402127672226) true).map Grid.toRows)
private def box30597_7_gram7_right : Option (Grid 12) := box30597_7_gram7_rightRows.map Grid.ofRows
private theorem box30597_7_gram7_right_eq : splitChild? row30597Orientation.signs box30597_7_gram7_run0 0 0 1 2 (163402127672226) true = box30597_7_gram7_right := by decide +kernel

private def box30597_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram7_left.bind (run row30597Orientation.signs 29 0xa23132a0a3703170a7307320321031a881a7a265a083a0618061a751a651a3707320321031a8a1758175a0837152615270526052a321a0215021))).map Grid.toRows)
private def box30597_7_gram8_run0 : Option (Grid 12) := box30597_7_gram8_run0Rows.map Grid.ofRows
private theorem box30597_7_gram8_run0_eq : (box30597_7_gram7_left.bind (run row30597Orientation.signs 29 0xa23132a0a3703170a7307320321031a881a7a265a083a0618061a751a651a3707320321031a8a1758175a0837152615270526052a321a0215021)) = box30597_7_gram8_run0 := by decide +kernel

private theorem box30597_7_gram8_run : box30597_7_gram7_left.bind (run row30597Orientation.signs 29 0xa23132a0a3703170a7307320321031a881a7a265a083a0618061a751a651a3707320321031a8a1758175a0837152615270526052a321a0215021) = box30597_7_gram8_run0 :=
  box30597_7_gram8_run0_eq

def box30597_7_gram8 : Tree 12 := .close 29 0xa23132a0a3703170a7307320321031a881a7a265a083a0618061a751a651a3707320321031a8a1758175a0837152615270526052a321a0215021
private theorem box30597_7_gram8_checked : box30597_7_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram8_run (by decide +kernel)

private def box30597_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram7_right.bind (run row30597Orientation.signs 15 0x21a0a0838061a37081756175a083715270526052734242a1a321a0215021))).map Grid.toRows)
private def box30597_7_gram9_run0 : Option (Grid 12) := box30597_7_gram9_run0Rows.map Grid.ofRows
private theorem box30597_7_gram9_run0_eq : (box30597_7_gram7_right.bind (run row30597Orientation.signs 15 0x21a0a0838061a37081756175a083715270526052734242a1a321a0215021)) = box30597_7_gram9_run0 := by decide +kernel

private theorem box30597_7_gram9_run : box30597_7_gram7_right.bind (run row30597Orientation.signs 15 0x21a0a0838061a37081756175a083715270526052734242a1a321a0215021) = box30597_7_gram9_run0 :=
  box30597_7_gram9_run0_eq

def box30597_7_gram9 : Tree 12 := .close 15 0x21a0a0838061a37081756175a083715270526052734242a1a321a0215021
private theorem box30597_7_gram9_checked : box30597_7_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram9_run (by decide +kernel)

def box30597_7_gram7 : Tree 12 := .split 8 0x806181a5a265a45185a7a675a75171a5 1 2 (163402127672226) box30597_7_gram8 box30597_7_gram9
private theorem box30597_7_gram7_checked : box30597_7_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram7_run box30597_7_gram7_left_eq box30597_7_gram7_right_eq box30597_7_gram8_checked box30597_7_gram9_checked

private def box30597_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram6_right.bind (run row30597Orientation.signs 1 0xa061))).map Grid.toRows)
private def box30597_7_gram10_run0 : Option (Grid 12) := box30597_7_gram10_run0Rows.map Grid.ofRows
private theorem box30597_7_gram10_run0_eq : (box30597_7_gram6_right.bind (run row30597Orientation.signs 1 0xa061)) = box30597_7_gram10_run0 := by decide +kernel

private theorem box30597_7_gram10_run : box30597_7_gram6_right.bind (run row30597Orientation.signs 1 0xa061) = box30597_7_gram10_run0 :=
  box30597_7_gram10_run0_eq

private def box30597_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram10_run0 0 0 1 2 (163402127672226) false).map Grid.toRows)
private def box30597_7_gram10_left : Option (Grid 12) := box30597_7_gram10_leftRows.map Grid.ofRows
private theorem box30597_7_gram10_left_eq : splitChild? row30597Orientation.signs box30597_7_gram10_run0 0 0 1 2 (163402127672226) false = box30597_7_gram10_left := by decide +kernel

private def box30597_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram10_run0 0 0 1 2 (163402127672226) true).map Grid.toRows)
private def box30597_7_gram10_right : Option (Grid 12) := box30597_7_gram10_rightRows.map Grid.ofRows
private theorem box30597_7_gram10_right_eq : splitChild? row30597Orientation.signs box30597_7_gram10_run0 0 0 1 2 (163402127672226) true = box30597_7_gram10_right := by decide +kernel

private def box30597_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a1312063ba32a1312032bab371b761a37031708075a2657354b1a2537085a7a67573545471a75153707320632053107152615270526052a0215021))).map Grid.toRows)
private def box30597_7_gram11_run0 : Option (Grid 12) := box30597_7_gram11_run0Rows.map Grid.ofRows
private theorem box30597_7_gram11_run0_eq : (box30597_7_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a1312063ba32a1312032bab371b761a37031708075a2657354b1a2537085a7a67573545471a75153707320632053107152615270526052a0215021)) = box30597_7_gram11_run0 := by decide +kernel

private theorem box30597_7_gram11_run : box30597_7_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a1312063ba32a1312032bab371b761a37031708075a2657354b1a2537085a7a67573545471a75153707320632053107152615270526052a0215021) = box30597_7_gram11_run0 :=
  box30597_7_gram11_run0_eq

def box30597_7_gram11 : Tree 12 := .close 32 0xa083806363a1312063ba32a1312032bab371b761a37031708075a2657354b1a2537085a7a67573545471a75153707320632053107152615270526052a0215021
private theorem box30597_7_gram11_checked : box30597_7_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram11_run (by decide +kernel)

private def box30597_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram10_right.bind (run row30597Orientation.signs 28 0xa731a7303120321032ba73a8a265b371a370317073a8a6757052b761a0615061a751a3706175b1a2715261527052734242a1a321a0215021))).map Grid.toRows)
private def box30597_7_gram12_run0 : Option (Grid 12) := box30597_7_gram12_run0Rows.map Grid.ofRows
private theorem box30597_7_gram12_run0_eq : (box30597_7_gram10_right.bind (run row30597Orientation.signs 28 0xa731a7303120321032ba73a8a265b371a370317073a8a6757052b761a0615061a751a3706175b1a2715261527052734242a1a321a0215021)) = box30597_7_gram12_run0 := by decide +kernel

private theorem box30597_7_gram12_run : box30597_7_gram10_right.bind (run row30597Orientation.signs 28 0xa731a7303120321032ba73a8a265b371a370317073a8a6757052b761a0615061a751a3706175b1a2715261527052734242a1a321a0215021) = box30597_7_gram12_run0 :=
  box30597_7_gram12_run0_eq

def box30597_7_gram12 : Tree 12 := .close 28 0xa731a7303120321032ba73a8a265b371a370317073a8a6757052b761a0615061a751a3706175b1a2715261527052734242a1a321a0215021
private theorem box30597_7_gram12_checked : box30597_7_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram12_run (by decide +kernel)

def box30597_7_gram10 : Tree 12 := .split 1 0xa061 1 2 (163402127672226) box30597_7_gram11 box30597_7_gram12
private theorem box30597_7_gram10_checked : box30597_7_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram10_run box30597_7_gram10_left_eq box30597_7_gram10_right_eq box30597_7_gram11_checked box30597_7_gram12_checked

def box30597_7_gram6 : Tree 12 := .split 10 0xa265a451a675a751312032107152615231203210 1 10 (77287826898794) box30597_7_gram7 box30597_7_gram10
private theorem box30597_7_gram6_checked : box30597_7_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram6_run box30597_7_gram6_left_eq box30597_7_gram6_right_eq box30597_7_gram7_checked box30597_7_gram10_checked

def box30597_7_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (151081264972334) box30597_7_gram5 box30597_7_gram6
private theorem box30597_7_gram4_checked : box30597_7_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram4_run box30597_7_gram4_left_eq box30597_7_gram4_right_eq box30597_7_gram5_checked box30597_7_gram6_checked

private theorem box30597_7_gram13_run : box30597_7_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram3_right

private def box30597_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram3_right 0 0 1 2 (147574661501110) false).map Grid.toRows)
private def box30597_7_gram13_left : Option (Grid 12) := box30597_7_gram13_leftRows.map Grid.ofRows
private theorem box30597_7_gram13_left_eq : splitChild? row30597Orientation.signs box30597_7_gram3_right 0 0 1 2 (147574661501110) false = box30597_7_gram13_left := by decide +kernel

private def box30597_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram3_right 0 0 1 2 (147574661501110) true).map Grid.toRows)
private def box30597_7_gram13_right : Option (Grid 12) := box30597_7_gram13_rightRows.map Grid.ofRows
private theorem box30597_7_gram13_right_eq : splitChild? row30597Orientation.signs box30597_7_gram3_right 0 0 1 2 (147574661501110) true = box30597_7_gram13_right := by decide +kernel

private def box30597_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021))).map Grid.toRows)
private def box30597_7_gram14_run0 : Option (Grid 12) := box30597_7_gram14_run0Rows.map Grid.ofRows
private theorem box30597_7_gram14_run0_eq : (box30597_7_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021)) = box30597_7_gram14_run0 := by decide +kernel

private theorem box30597_7_gram14_run : box30597_7_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021) = box30597_7_gram14_run0 :=
  box30597_7_gram14_run0_eq

private def box30597_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram14_run0 0 0 1 10 (114275125040274) false).map Grid.toRows)
private def box30597_7_gram14_left : Option (Grid 12) := box30597_7_gram14_leftRows.map Grid.ofRows
private theorem box30597_7_gram14_left_eq : splitChild? row30597Orientation.signs box30597_7_gram14_run0 0 0 1 10 (114275125040274) false = box30597_7_gram14_left := by decide +kernel

private def box30597_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram14_run0 0 0 1 10 (114275125040274) true).map Grid.toRows)
private def box30597_7_gram14_right : Option (Grid 12) := box30597_7_gram14_rightRows.map Grid.ofRows
private theorem box30597_7_gram14_right_eq : splitChild? row30597Orientation.signs box30597_7_gram14_run0 0 0 1 10 (114275125040274) true = box30597_7_gram14_right := by decide +kernel

private def box30597_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621))).map Grid.toRows)
private def box30597_7_gram15_run0 : Option (Grid 12) := box30597_7_gram15_run0Rows.map Grid.ofRows
private theorem box30597_7_gram15_run0_eq : (box30597_7_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621)) = box30597_7_gram15_run0 := by decide +kernel

private theorem box30597_7_gram15_run : box30597_7_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621) = box30597_7_gram15_run0 :=
  box30597_7_gram15_run0_eq

private def box30597_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram15_run0 0 0 1 2 (133500497065606) false).map Grid.toRows)
private def box30597_7_gram15_left : Option (Grid 12) := box30597_7_gram15_leftRows.map Grid.ofRows
private theorem box30597_7_gram15_left_eq : splitChild? row30597Orientation.signs box30597_7_gram15_run0 0 0 1 2 (133500497065606) false = box30597_7_gram15_left := by decide +kernel

private def box30597_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram15_run0 0 0 1 2 (133500497065606) true).map Grid.toRows)
private def box30597_7_gram15_right : Option (Grid 12) := box30597_7_gram15_rightRows.map Grid.ofRows
private theorem box30597_7_gram15_right_eq : splitChild? row30597Orientation.signs box30597_7_gram15_run0 0 0 1 2 (133500497065606) true = box30597_7_gram15_right := by decide +kernel

private def box30597_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram15_left.bind (run row30597Orientation.signs 21 0xa0b6b094a061904191b74076a675647597b4b4a2a4715471b761b061a751b1a271526152705260525021))).map Grid.toRows)
private def box30597_7_gram16_run0 : Option (Grid 12) := box30597_7_gram16_run0Rows.map Grid.ofRows
private theorem box30597_7_gram16_run0_eq : (box30597_7_gram15_left.bind (run row30597Orientation.signs 21 0xa0b6b094a061904191b74076a675647597b4b4a2a4715471b761b061a751b1a271526152705260525021)) = box30597_7_gram16_run0 := by decide +kernel

private theorem box30597_7_gram16_run : box30597_7_gram15_left.bind (run row30597Orientation.signs 21 0xa0b6b094a061904191b74076a675647597b4b4a2a4715471b761b061a751b1a271526152705260525021) = box30597_7_gram16_run0 :=
  box30597_7_gram16_run0_eq

def box30597_7_gram16 : Tree 12 := .close 21 0xa0b6b094a061904191b74076a675647597b4b4a2a4715471b761b061a751b1a271526152705260525021
private theorem box30597_7_gram16_checked : box30597_7_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram16_run (by decide +kernel)

private def box30597_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram15_right.bind (run row30597Orientation.signs 30 0xa210a0b6b093b342904143b991b791749764b4a2a061b32131204076a67564754275a4715471b761b061a7513270b1a2715261527052605250213210))).map Grid.toRows)
private def box30597_7_gram17_run0 : Option (Grid 12) := box30597_7_gram17_run0Rows.map Grid.ofRows
private theorem box30597_7_gram17_run0_eq : (box30597_7_gram15_right.bind (run row30597Orientation.signs 30 0xa210a0b6b093b342904143b991b791749764b4a2a061b32131204076a67564754275a4715471b761b061a7513270b1a2715261527052605250213210)) = box30597_7_gram17_run0 := by decide +kernel

private theorem box30597_7_gram17_run : box30597_7_gram15_right.bind (run row30597Orientation.signs 30 0xa210a0b6b093b342904143b991b791749764b4a2a061b32131204076a67564754275a4715471b761b061a7513270b1a2715261527052605250213210) = box30597_7_gram17_run0 :=
  box30597_7_gram17_run0_eq

def box30597_7_gram17 : Tree 12 := .close 30 0xa210a0b6b093b342904143b991b791749764b4a2a061b32131204076a67564754275a4715471b761b061a7513270b1a2715261527052605250213210
private theorem box30597_7_gram17_checked : box30597_7_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram17_run (by decide +kernel)

def box30597_7_gram15 : Tree 12 := .split 5 0xa265a675a751a451a621 1 2 (133500497065606) box30597_7_gram16 box30597_7_gram17
private theorem box30597_7_gram15_checked : box30597_7_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram15_run box30597_7_gram15_left_eq box30597_7_gram15_right_eq box30597_7_gram16_checked box30597_7_gram17_checked

private theorem box30597_7_gram18_run : box30597_7_gram14_right.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram14_right :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram14_right

private def box30597_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram14_right 0 0 1 2 (133500497065606) false).map Grid.toRows)
private def box30597_7_gram18_left : Option (Grid 12) := box30597_7_gram18_leftRows.map Grid.ofRows
private theorem box30597_7_gram18_left_eq : splitChild? row30597Orientation.signs box30597_7_gram14_right 0 0 1 2 (133500497065606) false = box30597_7_gram18_left := by decide +kernel

private def box30597_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram14_right 0 0 1 2 (133500497065606) true).map Grid.toRows)
private def box30597_7_gram18_right : Option (Grid 12) := box30597_7_gram18_rightRows.map Grid.ofRows
private theorem box30597_7_gram18_right_eq : splitChild? row30597Orientation.signs box30597_7_gram14_right 0 0 1 2 (133500497065606) true = box30597_7_gram18_right := by decide +kernel

private def box30597_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram18_left.bind (run row30597Orientation.signs 27 0x714040b9b093b4a2904191b79764b761b061b32131206475b1a2a471547140713270a4754075a765a2657152615270526052a6215021))).map Grid.toRows)
private def box30597_7_gram19_run0 : Option (Grid 12) := box30597_7_gram19_run0Rows.map Grid.ofRows
private theorem box30597_7_gram19_run0_eq : (box30597_7_gram18_left.bind (run row30597Orientation.signs 27 0x714040b9b093b4a2904191b79764b761b061b32131206475b1a2a471547140713270a4754075a765a2657152615270526052a6215021)) = box30597_7_gram19_run0 := by decide +kernel

private theorem box30597_7_gram19_run : box30597_7_gram18_left.bind (run row30597Orientation.signs 27 0x714040b9b093b4a2904191b79764b761b061b32131206475b1a2a471547140713270a4754075a765a2657152615270526052a6215021) = box30597_7_gram19_run0 :=
  box30597_7_gram19_run0_eq

def box30597_7_gram19 : Tree 12 := .close 27 0x714040b9b093b4a2904191b79764b761b061b32131206475b1a2a471547140713270a4754075a765a2657152615270526052a6215021
private theorem box30597_7_gram19_checked : box30597_7_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram19_run (by decide +kernel)

private def box30597_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram18_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093b3719041317073a891b79764a3703120a6756475735454714071b761a7515370327073204075b1a27152615270526052a251a051a621502153203210))).map Grid.toRows)
private def box30597_7_gram20_run0 : Option (Grid 12) := box30597_7_gram20_run0Rows.map Grid.ofRows
private theorem box30597_7_gram20_run0_eq : (box30597_7_gram18_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093b3719041317073a891b79764a3703120a6756475735454714071b761a7515370327073204075b1a27152615270526052a251a051a621502153203210)) = box30597_7_gram20_run0 := by decide +kernel

private def box30597_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram20_run0.bind (run row30597Orientation.signs 1 0xa210))).map Grid.toRows)
private def box30597_7_gram20_run32 : Option (Grid 12) := box30597_7_gram20_run32Rows.map Grid.ofRows
private theorem box30597_7_gram20_run32_eq : (box30597_7_gram20_run0.bind (run row30597Orientation.signs 1 0xa210)) = box30597_7_gram20_run32 := by decide +kernel

private theorem box30597_7_gram20_run : box30597_7_gram18_right.bind (run row30597Orientation.signs 33 0xa210a0b6b093b3719041317073a891b79764a3703120a6756475735454714071b761a7515370327073204075b1a27152615270526052a251a051a621502153203210) = box30597_7_gram20_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xa210a0b6b093b3719041317073a891b79764a3703120a6756475735454714071b761a7515370327073204075b1a27152615270526052a251a051a621502153203210 box30597_7_gram20_run0_eq (box30597_7_gram20_run32_eq)

def box30597_7_gram20 : Tree 12 := .close 33 0xa210a0b6b093b3719041317073a891b79764a3703120a6756475735454714071b761a7515370327073204075b1a27152615270526052a251a051a621502153203210
private theorem box30597_7_gram20_checked : box30597_7_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram20_run (by decide +kernel)

def box30597_7_gram18 : Tree 12 := .split 0 0x0 1 2 (133500497065606) box30597_7_gram19 box30597_7_gram20
private theorem box30597_7_gram18_checked : box30597_7_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram18_run box30597_7_gram18_left_eq box30597_7_gram18_right_eq box30597_7_gram19_checked box30597_7_gram20_checked

def box30597_7_gram14 : Tree 12 := .split 6 0x64525471b062715260525021 1 10 (114275125040274) box30597_7_gram15 box30597_7_gram18
private theorem box30597_7_gram14_checked : box30597_7_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram14_run box30597_7_gram14_left_eq box30597_7_gram14_right_eq box30597_7_gram15_checked box30597_7_gram18_checked

private def box30597_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram13_right.bind (run row30597Orientation.signs 7 0xb062605250613210615250213120))).map Grid.toRows)
private def box30597_7_gram21_run0 : Option (Grid 12) := box30597_7_gram21_run0Rows.map Grid.ofRows
private theorem box30597_7_gram21_run0_eq : (box30597_7_gram13_right.bind (run row30597Orientation.signs 7 0xb062605250613210615250213120)) = box30597_7_gram21_run0 := by decide +kernel

private theorem box30597_7_gram21_run : box30597_7_gram13_right.bind (run row30597Orientation.signs 7 0xb062605250613210615250213120) = box30597_7_gram21_run0 :=
  box30597_7_gram21_run0_eq

private def box30597_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram21_run0 0 0 1 10 (114275125040274) false).map Grid.toRows)
private def box30597_7_gram21_left : Option (Grid 12) := box30597_7_gram21_leftRows.map Grid.ofRows
private theorem box30597_7_gram21_left_eq : splitChild? row30597Orientation.signs box30597_7_gram21_run0 0 0 1 10 (114275125040274) false = box30597_7_gram21_left := by decide +kernel

private def box30597_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram21_run0 0 0 1 10 (114275125040274) true).map Grid.toRows)
private def box30597_7_gram21_right : Option (Grid 12) := box30597_7_gram21_rightRows.map Grid.ofRows
private theorem box30597_7_gram21_right_eq : splitChild? row30597Orientation.signs box30597_7_gram21_run0 0 0 1 10 (114275125040274) true = box30597_7_gram21_right := by decide +kernel

private theorem box30597_7_gram22_run : box30597_7_gram21_left.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram21_left :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram21_left

private def box30597_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram21_left 0 0 1 2 (161648825936614) false).map Grid.toRows)
private def box30597_7_gram22_left : Option (Grid 12) := box30597_7_gram22_leftRows.map Grid.ofRows
private theorem box30597_7_gram22_left_eq : splitChild? row30597Orientation.signs box30597_7_gram21_left 0 0 1 2 (161648825936614) false = box30597_7_gram22_left := by decide +kernel

private def box30597_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram21_left 0 0 1 2 (161648825936614) true).map Grid.toRows)
private def box30597_7_gram22_right : Option (Grid 12) := box30597_7_gram22_rightRows.map Grid.ofRows
private theorem box30597_7_gram22_right_eq : splitChild? row30597Orientation.signs box30597_7_gram21_left 0 0 1 2 (161648825936614) true = box30597_7_gram22_right := by decide +kernel

private def box30597_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram22_left.bind (run row30597Orientation.signs 32 0xb0a3b0939043b0a2b371a371a061a6b0b760312032ba43b973a8a0b6b0939043b371b761b061a370317043b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a4514051a370a675427573545471a061a751a6515370732053107152615270526052a251a051a3215021))).map Grid.toRows)
private def box30597_7_gram23_run0 : Option (Grid 12) := box30597_7_gram23_run0Rows.map Grid.ofRows
private theorem box30597_7_gram23_run0_eq : (box30597_7_gram22_left.bind (run row30597Orientation.signs 32 0xb0a3b0939043b0a2b371a371a061a6b0b760312032ba43b973a8a0b6b0939043b371b761b061a370317043b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a4514051a370a675427573545471a061a751a6515370732053107152615270526052a251a051a3215021)) = box30597_7_gram23_run0 := by decide +kernel

private def box30597_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram23_run0.bind (run row30597Orientation.signs 22 0xb0a3b0939043b0a2b371a371a061a6b0b760312032ba43b973a8a0b6b0939043b371b761b061a370317043b9))).map Grid.toRows)
private def box30597_7_gram23_run32 : Option (Grid 12) := box30597_7_gram23_run32Rows.map Grid.ofRows
private theorem box30597_7_gram23_run32_eq : (box30597_7_gram23_run0.bind (run row30597Orientation.signs 22 0xb0a3b0939043b0a2b371a371a061a6b0b760312032ba43b973a8a0b6b0939043b371b761b061a370317043b9)) = box30597_7_gram23_run32 := by decide +kernel

private theorem box30597_7_gram23_run : box30597_7_gram22_left.bind (run row30597Orientation.signs 54 0xb0a3b0939043b0a2b371a371a061a6b0b760312032ba43b973a8a0b6b0939043b371b761b061a370317043b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a4514051a370a675427573545471a061a751a6515370732053107152615270526052a251a051a3215021) = box30597_7_gram23_run32 :=
  run_from_eq row30597Orientation.signs 32 22 0xb0a3b0939043b0a2b371a371a061a6b0b760312032ba43b973a8a0b6b0939043b371b761b061a370317043b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a4514051a370a675427573545471a061a751a6515370732053107152615270526052a251a051a3215021 box30597_7_gram23_run0_eq (box30597_7_gram23_run32_eq)

def box30597_7_gram23 : Tree 12 := .close 54 0xb0a3b0939043b0a2b371a371a061a6b0b760312032ba43b973a8a0b6b0939043b371b761b061a370317043b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a4514051a370a675427573545471a061a751a6515370732053107152615270526052a251a051a3215021
private theorem box30597_7_gram23_checked : box30597_7_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram23_run (by decide +kernel)

private def box30597_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram22_right.bind (run row30597Orientation.signs 32 0xa0b6b083a083b871b3718061a370317073a881a78175a061a37085a7a67573545471b761a061a751a651a3215370b1a27152615270526052a251a0515021532031203210))).map Grid.toRows)
private def box30597_7_gram24_run0 : Option (Grid 12) := box30597_7_gram24_run0Rows.map Grid.ofRows
private theorem box30597_7_gram24_run0_eq : (box30597_7_gram22_right.bind (run row30597Orientation.signs 32 0xa0b6b083a083b871b3718061a370317073a881a78175a061a37085a7a67573545471b761a061a751a651a3215370b1a27152615270526052a251a0515021532031203210)) = box30597_7_gram24_run0 := by decide +kernel

private def box30597_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram24_run0.bind (run row30597Orientation.signs 2 0xa0b6b083))).map Grid.toRows)
private def box30597_7_gram24_run32 : Option (Grid 12) := box30597_7_gram24_run32Rows.map Grid.ofRows
private theorem box30597_7_gram24_run32_eq : (box30597_7_gram24_run0.bind (run row30597Orientation.signs 2 0xa0b6b083)) = box30597_7_gram24_run32 := by decide +kernel

private theorem box30597_7_gram24_run : box30597_7_gram22_right.bind (run row30597Orientation.signs 34 0xa0b6b083a083b871b3718061a370317073a881a78175a061a37085a7a67573545471b761a061a751a651a3215370b1a27152615270526052a251a0515021532031203210) = box30597_7_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa0b6b083a083b871b3718061a370317073a881a78175a061a37085a7a67573545471b761a061a751a651a3215370b1a27152615270526052a251a0515021532031203210 box30597_7_gram24_run0_eq (box30597_7_gram24_run32_eq)

def box30597_7_gram24 : Tree 12 := .close 34 0xa0b6b083a083b871b3718061a370317073a881a78175a061a37085a7a67573545471b761a061a751a651a3215370b1a27152615270526052a251a0515021532031203210
private theorem box30597_7_gram24_checked : box30597_7_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram24_run (by decide +kernel)

def box30597_7_gram22 : Tree 12 := .split 0 0x0 1 2 (161648825936614) box30597_7_gram23 box30597_7_gram24
private theorem box30597_7_gram22_checked : box30597_7_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram22_run box30597_7_gram22_left_eq box30597_7_gram22_right_eq box30597_7_gram23_checked box30597_7_gram24_checked

private theorem box30597_7_gram25_run : box30597_7_gram21_right.bind (run row30597Orientation.signs 0 0x0) = box30597_7_gram21_right :=
  run_from_zero row30597Orientation.signs 0 box30597_7_gram21_right

private def box30597_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram21_right 0 0 1 2 (161648825936614) false).map Grid.toRows)
private def box30597_7_gram25_left : Option (Grid 12) := box30597_7_gram25_leftRows.map Grid.ofRows
private theorem box30597_7_gram25_left_eq : splitChild? row30597Orientation.signs box30597_7_gram21_right 0 0 1 2 (161648825936614) false = box30597_7_gram25_left := by decide +kernel

private def box30597_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram21_right 0 0 1 2 (161648825936614) true).map Grid.toRows)
private def box30597_7_gram25_right : Option (Grid 12) := box30597_7_gram25_rightRows.map Grid.ofRows
private theorem box30597_7_gram25_right_eq : splitChild? row30597Orientation.signs box30597_7_gram21_right 0 0 1 2 (161648825936614) true = box30597_7_gram25_right := by decide +kernel

private def box30597_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram25_left.bind (run row30597Orientation.signs 30 0xa0b6b083b3718061317073a8b871b861a37081a781757354537085a7a67573545471b761a75153705310b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_7_gram26_run0 : Option (Grid 12) := box30597_7_gram26_run0Rows.map Grid.ofRows
private theorem box30597_7_gram26_run0_eq : (box30597_7_gram25_left.bind (run row30597Orientation.signs 30 0xa0b6b083b3718061317073a8b871b861a37081a781757354537085a7a67573545471b761a75153705310b1a27152615270526052a251a051a6215021)) = box30597_7_gram26_run0 := by decide +kernel

private theorem box30597_7_gram26_run : box30597_7_gram25_left.bind (run row30597Orientation.signs 30 0xa0b6b083b3718061317073a8b871b861a37081a781757354537085a7a67573545471b761a75153705310b1a27152615270526052a251a051a6215021) = box30597_7_gram26_run0 :=
  box30597_7_gram26_run0_eq

def box30597_7_gram26 : Tree 12 := .close 30 0xa0b6b083b3718061317073a8b871b861a37081a781757354537085a7a67573545471b761a75153705310b1a27152615270526052a251a051a6215021
private theorem box30597_7_gram26_checked : box30597_7_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box30597_7_gram26_run (by decide +kernel)

private def box30597_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram25_right.bind (run row30597Orientation.signs 31 0x806363b1b37163718061317073b1738131706320312081a781757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021))).map Grid.toRows)
private def box30597_7_gram27_run0 : Option (Grid 12) := box30597_7_gram27_run0Rows.map Grid.ofRows
private theorem box30597_7_gram27_run0_eq : (box30597_7_gram25_right.bind (run row30597Orientation.signs 31 0x806363b1b37163718061317073b1738131706320312081a781757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021)) = box30597_7_gram27_run0 := by decide +kernel

private theorem box30597_7_gram27_run : box30597_7_gram25_right.bind (run row30597Orientation.signs 31 0x806363b1b37163718061317073b1738131706320312081a781757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021) = box30597_7_gram27_run0 :=
  box30597_7_gram27_run0_eq

def box30597_7_gram27 : Tree 12 := .close 31 0x806363b1b37163718061317073b1738131706320312081a781757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021
private theorem box30597_7_gram27_checked : box30597_7_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box30597_7_gram27_run (by decide +kernel)

def box30597_7_gram25 : Tree 12 := .split 0 0x0 1 2 (161648825936614) box30597_7_gram26 box30597_7_gram27
private theorem box30597_7_gram25_checked : box30597_7_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram25_run box30597_7_gram25_left_eq box30597_7_gram25_right_eq box30597_7_gram26_checked box30597_7_gram27_checked

def box30597_7_gram21 : Tree 12 := .split 7 0xb062605250613210615250213120 1 10 (114275125040274) box30597_7_gram22 box30597_7_gram25
private theorem box30597_7_gram21_checked : box30597_7_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram21_run box30597_7_gram21_left_eq box30597_7_gram21_right_eq box30597_7_gram22_checked box30597_7_gram25_checked

def box30597_7_gram13 : Tree 12 := .split 0 0x0 1 2 (147574661501110) box30597_7_gram14 box30597_7_gram21
private theorem box30597_7_gram13_checked : box30597_7_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram13_run box30597_7_gram13_left_eq box30597_7_gram13_right_eq box30597_7_gram14_checked box30597_7_gram21_checked

def box30597_7_gram3 : Tree 12 := .split 1 0x3210 1 10 (95781475969534) box30597_7_gram4 box30597_7_gram13
private theorem box30597_7_gram3_checked : box30597_7_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_7_gram3_run box30597_7_gram3_left_eq box30597_7_gram3_right_eq box30597_7_gram4_checked box30597_7_gram13_checked

def box30597_7_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (119426332630103) box30597_7_gram2 box30597_7_gram3
theorem box30597_7_gram1_checked : box30597_7_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_7_gram1_run box30597_7_gram1_left_eq box30597_7_gram1_right_eq box30597_7_gram2_checked box30597_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
