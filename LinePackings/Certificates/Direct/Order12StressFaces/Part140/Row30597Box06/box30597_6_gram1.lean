module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box06.Bounds

/-! # Gram checks for row 30597 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
private def box30597_6_gram1_run0 : Option (Grid 12) := box30597_6_gram1_run0Rows.map Grid.ofRows
private theorem box30597_6_gram1_run0_eq : (box30597_6_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_6_gram1_run0 := by decide +kernel

private theorem box30597_6_gram1_run : box30597_6_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_6_gram1_run0 :=
  box30597_6_gram1_run0_eq

private def box30597_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram1_run0 0 0 1 2 (120023101434510) false).map Grid.toRows)
private def box30597_6_gram1_left : Option (Grid 12) := box30597_6_gram1_leftRows.map Grid.ofRows
private theorem box30597_6_gram1_left_eq : splitChild? row30597Orientation.signs box30597_6_gram1_run0 0 0 1 2 (120023101434510) false = box30597_6_gram1_left := by decide +kernel

private def box30597_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram1_run0 0 0 1 2 (120023101434510) true).map Grid.toRows)
private def box30597_6_gram1_right : Option (Grid 12) := box30597_6_gram1_rightRows.map Grid.ofRows
private theorem box30597_6_gram1_right_eq : splitChild? row30597Orientation.signs box30597_6_gram1_run0 0 0 1 2 (120023101434510) true = box30597_6_gram1_right := by decide +kernel

private def box30597_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram1_left.bind (run row30597Orientation.signs 32 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7b07642752175b76597b4b09491747154b5a2b4a2b1a27152615270526052b1425471b7614051a42150214021b5764076647542752175b765a26597b47154b5a2b4a2b1a2715270525471b761a621a4215021b5764275a17521757154b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a62121757152))).map Grid.toRows)
private def box30597_6_gram2_run0 : Option (Grid 12) := box30597_6_gram2_run0Rows.map Grid.ofRows
private theorem box30597_6_gram2_run0_eq : (box30597_6_gram1_left.bind (run row30597Orientation.signs 32 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7b07642752175b76597b4b09491747154b5a2b4a2b1a27152615270526052b1425471b7614051a42150214021b5764076647542752175b765a26597b47154b5a2b4a2b1a2715270525471b761a621a4215021b5764275a17521757154b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a62121757152)) = box30597_6_gram2_run0 := by decide +kernel

private def box30597_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram2_run0.bind (run row30597Orientation.signs 32 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7b07642752175b76597b4b09491747154b5a2b4a2b1a27152615270526052b1425471b7614051a42150214021b5764076647542752175b765a26597b47154b5a2))).map Grid.toRows)
private def box30597_6_gram2_run32 : Option (Grid 12) := box30597_6_gram2_run32Rows.map Grid.ofRows
private theorem box30597_6_gram2_run32_eq : (box30597_6_gram2_run0.bind (run row30597Orientation.signs 32 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7b07642752175b76597b4b09491747154b5a2b4a2b1a27152615270526052b1425471b7614051a42150214021b5764076647542752175b765a26597b47154b5a2)) = box30597_6_gram2_run32 := by decide +kernel

private def box30597_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram2_run32.bind (run row30597Orientation.signs 21 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7))).map Grid.toRows)
private def box30597_6_gram2_run64 : Option (Grid 12) := box30597_6_gram2_run64Rows.map Grid.ofRows
private theorem box30597_6_gram2_run64_eq : (box30597_6_gram2_run32.bind (run row30597Orientation.signs 21 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7)) = box30597_6_gram2_run64 := by decide +kernel

private theorem box30597_6_gram2_run : box30597_6_gram1_left.bind (run row30597Orientation.signs 85 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7b07642752175b76597b4b09491747154b5a2b4a2b1a27152615270526052b1425471b7614051a42150214021b5764076647542752175b765a26597b47154b5a2b4a2b1a2715270525471b761a621a4215021b5764275a17521757154b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a62121757152) = box30597_6_gram2_run64 :=
  run_from_eq row30597Orientation.signs 32 53 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7b07642752175b76597b4b09491747154b5a2b4a2b1a27152615270526052b1425471b7614051a42150214021b5764076647542752175b765a26597b47154b5a2b4a2b1a2715270525471b761a621a4215021b5764275a17521757154b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a62121757152 box30597_6_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 21 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7b07642752175b76597b4b09491747154b5a2b4a2b1a27152615270526052b1425471b7614051a42150214021b5764076647542752175b765a26597b47154b5a2 box30597_6_gram2_run32_eq (box30597_6_gram2_run64_eq))

def box30597_6_gram2 : Tree 12 := .close 85 0xb091b0619041b160914040b991b7b07697b4b194b094b4a2b1a2705240519041a42150214021b76091b7b07642752175b76597b4b09491747154b5a2b4a2b1a27152615270526052b1425471b7614051a42150214021b5764076647542752175b765a26597b47154b5a2b4a2b1a2715270525471b761a621a4215021b5764275a17521757154b1a271525471b761b5a6a4752175a765a2657154b1a2b062645271525471a62121757152
private theorem box30597_6_gram2_checked : box30597_6_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram2_run (by decide +kernel)

private def box30597_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_6_gram3_run0 : Option (Grid 12) := box30597_6_gram3_run0Rows.map Grid.ofRows
private theorem box30597_6_gram3_run0_eq : (box30597_6_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_6_gram3_run0 := by decide +kernel

private theorem box30597_6_gram3_run : box30597_6_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_6_gram3_run0 :=
  box30597_6_gram3_run0_eq

private def box30597_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram3_run0 0 0 1 10 (93332454649481) false).map Grid.toRows)
private def box30597_6_gram3_left : Option (Grid 12) := box30597_6_gram3_leftRows.map Grid.ofRows
private theorem box30597_6_gram3_left_eq : splitChild? row30597Orientation.signs box30597_6_gram3_run0 0 0 1 10 (93332454649481) false = box30597_6_gram3_left := by decide +kernel

private def box30597_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram3_run0 0 0 1 10 (93332454649481) true).map Grid.toRows)
private def box30597_6_gram3_right : Option (Grid 12) := box30597_6_gram3_rightRows.map Grid.ofRows
private theorem box30597_6_gram3_right_eq : splitChild? row30597Orientation.signs box30597_6_gram3_run0 0 0 1 10 (93332454649481) true = box30597_6_gram3_right := by decide +kernel

private def box30597_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_6_gram4_run0 : Option (Grid 12) := box30597_6_gram4_run0Rows.map Grid.ofRows
private theorem box30597_6_gram4_run0_eq : (box30597_6_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_6_gram4_run0 := by decide +kernel

private theorem box30597_6_gram4_run : box30597_6_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_6_gram4_run0 :=
  box30597_6_gram4_run0_eq

private def box30597_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram4_run0 0 0 1 2 (151490170794390) false).map Grid.toRows)
private def box30597_6_gram4_left : Option (Grid 12) := box30597_6_gram4_leftRows.map Grid.ofRows
private theorem box30597_6_gram4_left_eq : splitChild? row30597Orientation.signs box30597_6_gram4_run0 0 0 1 2 (151490170794390) false = box30597_6_gram4_left := by decide +kernel

private def box30597_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram4_run0 0 0 1 2 (151490170794390) true).map Grid.toRows)
private def box30597_6_gram4_right : Option (Grid 12) := box30597_6_gram4_rightRows.map Grid.ofRows
private theorem box30597_6_gram4_right_eq : splitChild? row30597Orientation.signs box30597_6_gram4_run0 0 0 1 2 (151490170794390) true = box30597_6_gram4_right := by decide +kernel

private def box30597_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram4_left.bind (run row30597Orientation.signs 32 0xa174a754a4b2b492921092ba91b7a26592749754a6b1b761904195bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a475427540755471a751a1757152615270525021))).map Grid.toRows)
private def box30597_6_gram5_run0 : Option (Grid 12) := box30597_6_gram5_run0Rows.map Grid.ofRows
private theorem box30597_6_gram5_run0_eq : (box30597_6_gram4_left.bind (run row30597Orientation.signs 32 0xa174a754a4b2b492921092ba91b7a26592749754a6b1b761904195bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a475427540755471a751a1757152615270525021)) = box30597_6_gram5_run0 := by decide +kernel

private def box30597_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram5_run0.bind (run row30597Orientation.signs 8 0xa174a754a4b2b492921092ba91b7a265))).map Grid.toRows)
private def box30597_6_gram5_run32 : Option (Grid 12) := box30597_6_gram5_run32Rows.map Grid.ofRows
private theorem box30597_6_gram5_run32_eq : (box30597_6_gram5_run0.bind (run row30597Orientation.signs 8 0xa174a754a4b2b492921092ba91b7a265)) = box30597_6_gram5_run32 := by decide +kernel

private theorem box30597_6_gram5_run : box30597_6_gram4_left.bind (run row30597Orientation.signs 40 0xa174a754a4b2b492921092ba91b7a26592749754a6b1b761904195bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a475427540755471a751a1757152615270525021) = box30597_6_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0xa174a754a4b2b492921092ba91b7a26592749754a6b1b761904195bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a475427540755471a751a1757152615270525021 box30597_6_gram5_run0_eq (box30597_6_gram5_run32_eq)

def box30597_6_gram5 : Tree 12 := .close 40 0xa174a754a4b2b492921092ba91b7a26592749754a6b1b761904195bab194a94191b797b49174b76597b4b7a2b5a2b4a2b1a2a265a4719541b5a6a675a475427540755471a751a1757152615270525021
private theorem box30597_6_gram5_checked : box30597_6_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram5_run (by decide +kernel)

private def box30597_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram4_right.bind (run row30597Orientation.signs 8 0x31203210a265a4513120a6755471a751))).map Grid.toRows)
private def box30597_6_gram6_run0 : Option (Grid 12) := box30597_6_gram6_run0Rows.map Grid.ofRows
private theorem box30597_6_gram6_run0_eq : (box30597_6_gram4_right.bind (run row30597Orientation.signs 8 0x31203210a265a4513120a6755471a751)) = box30597_6_gram6_run0 := by decide +kernel

private theorem box30597_6_gram6_run : box30597_6_gram4_right.bind (run row30597Orientation.signs 8 0x31203210a265a4513120a6755471a751) = box30597_6_gram6_run0 :=
  box30597_6_gram6_run0_eq

private def box30597_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram6_run0 0 0 1 10 (74492208009887) false).map Grid.toRows)
private def box30597_6_gram6_left : Option (Grid 12) := box30597_6_gram6_leftRows.map Grid.ofRows
private theorem box30597_6_gram6_left_eq : splitChild? row30597Orientation.signs box30597_6_gram6_run0 0 0 1 10 (74492208009887) false = box30597_6_gram6_left := by decide +kernel

private def box30597_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram6_run0 0 0 1 10 (74492208009887) true).map Grid.toRows)
private def box30597_6_gram6_right : Option (Grid 12) := box30597_6_gram6_rightRows.map Grid.ofRows
private theorem box30597_6_gram6_right_eq : splitChild? row30597Orientation.signs box30597_6_gram6_run0 0 0 1 10 (74492208009887) true = box30597_6_gram6_right := by decide +kernel

private def box30597_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram6_left.bind (run row30597Orientation.signs 7 0x806181a5a26585a7a675a75171a5))).map Grid.toRows)
private def box30597_6_gram7_run0 : Option (Grid 12) := box30597_6_gram7_run0Rows.map Grid.ofRows
private theorem box30597_6_gram7_run0_eq : (box30597_6_gram6_left.bind (run row30597Orientation.signs 7 0x806181a5a26585a7a675a75171a5)) = box30597_6_gram7_run0 := by decide +kernel

private theorem box30597_6_gram7_run : box30597_6_gram6_left.bind (run row30597Orientation.signs 7 0x806181a5a26585a7a675a75171a5) = box30597_6_gram7_run0 :=
  box30597_6_gram7_run0_eq

private def box30597_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram7_run0 0 0 1 2 (164179223900213) false).map Grid.toRows)
private def box30597_6_gram7_left : Option (Grid 12) := box30597_6_gram7_leftRows.map Grid.ofRows
private theorem box30597_6_gram7_left_eq : splitChild? row30597Orientation.signs box30597_6_gram7_run0 0 0 1 2 (164179223900213) false = box30597_6_gram7_left := by decide +kernel

private def box30597_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram7_run0 0 0 1 2 (164179223900213) true).map Grid.toRows)
private def box30597_6_gram7_right : Option (Grid 12) := box30597_6_gram7_rightRows.map Grid.ofRows
private theorem box30597_6_gram7_right_eq : splitChild? row30597Orientation.signs box30597_6_gram7_run0 0 0 1 2 (164179223900213) true = box30597_6_gram7_right := by decide +kernel

private def box30597_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram7_left.bind (run row30597Orientation.signs 26 0x321032bab276a265b7a231a2b3424371a751a651b321a37031707320321031a88175a083b1a2715261527052a321a02150213210))).map Grid.toRows)
private def box30597_6_gram8_run0 : Option (Grid 12) := box30597_6_gram8_run0Rows.map Grid.ofRows
private theorem box30597_6_gram8_run0_eq : (box30597_6_gram7_left.bind (run row30597Orientation.signs 26 0x321032bab276a265b7a231a2b3424371a751a651b321a37031707320321031a88175a083b1a2715261527052a321a02150213210)) = box30597_6_gram8_run0 := by decide +kernel

private theorem box30597_6_gram8_run : box30597_6_gram7_left.bind (run row30597Orientation.signs 26 0x321032bab276a265b7a231a2b3424371a751a651b321a37031707320321031a88175a083b1a2715261527052a321a02150213210) = box30597_6_gram8_run0 :=
  box30597_6_gram8_run0_eq

def box30597_6_gram8 : Tree 12 := .close 26 0x321032bab276a265b7a231a2b3424371a751a651b321a37031707320321031a88175a083b1a2715261527052a321a02150213210
private theorem box30597_6_gram8_checked : box30597_6_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram8_run (by decide +kernel)

private def box30597_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram7_right.bind (run row30597Orientation.signs 15 0xa210a0838061a37081756175a083715270526052734242a1a321a0215021))).map Grid.toRows)
private def box30597_6_gram9_run0 : Option (Grid 12) := box30597_6_gram9_run0Rows.map Grid.ofRows
private theorem box30597_6_gram9_run0_eq : (box30597_6_gram7_right.bind (run row30597Orientation.signs 15 0xa210a0838061a37081756175a083715270526052734242a1a321a0215021)) = box30597_6_gram9_run0 := by decide +kernel

private theorem box30597_6_gram9_run : box30597_6_gram7_right.bind (run row30597Orientation.signs 15 0xa210a0838061a37081756175a083715270526052734242a1a321a0215021) = box30597_6_gram9_run0 :=
  box30597_6_gram9_run0_eq

def box30597_6_gram9 : Tree 12 := .close 15 0xa210a0838061a37081756175a083715270526052734242a1a321a0215021
private theorem box30597_6_gram9_checked : box30597_6_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram9_run (by decide +kernel)

def box30597_6_gram7 : Tree 12 := .split 7 0x806181a5a26585a7a675a75171a5 1 2 (164179223900213) box30597_6_gram8 box30597_6_gram9
private theorem box30597_6_gram7_checked : box30597_6_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram7_run box30597_6_gram7_left_eq box30597_6_gram7_right_eq box30597_6_gram8_checked box30597_6_gram9_checked

private theorem box30597_6_gram10_run : box30597_6_gram6_right.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram6_right :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram6_right

private def box30597_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram6_right 0 0 1 2 (164179223900213) false).map Grid.toRows)
private def box30597_6_gram10_left : Option (Grid 12) := box30597_6_gram10_leftRows.map Grid.ofRows
private theorem box30597_6_gram10_left_eq : splitChild? row30597Orientation.signs box30597_6_gram6_right 0 0 1 2 (164179223900213) false = box30597_6_gram10_left := by decide +kernel

private def box30597_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram6_right 0 0 1 2 (164179223900213) true).map Grid.toRows)
private def box30597_6_gram10_right : Option (Grid 12) := box30597_6_gram10_rightRows.map Grid.ofRows
private theorem box30597_6_gram10_right_eq : splitChild? row30597Orientation.signs box30597_6_gram6_right 0 0 1 2 (164179223900213) true = box30597_6_gram10_right := by decide +kernel

private def box30597_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a163717361312063ba32ba73a8b342b371b761a37043b973a8a083b4a2b321a021a37031708075a2657354b1a242a1a471a061a451a02153706320321085a7a675a26573545471a751a6515370732053207152615270525021))).map Grid.toRows)
private def box30597_6_gram11_run0 : Option (Grid 12) := box30597_6_gram11_run0Rows.map Grid.ofRows
private theorem box30597_6_gram11_run0_eq : (box30597_6_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a163717361312063ba32ba73a8b342b371b761a37043b973a8a083b4a2b321a021a37031708075a2657354b1a242a1a471a061a451a02153706320321085a7a675a26573545471a751a6515370732053207152615270525021)) = box30597_6_gram11_run0 := by decide +kernel

private def box30597_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram11_run0.bind (run row30597Orientation.signs 15 0xa083806363a163717361312063ba32ba73a8b342b371b761a37043b973a8))).map Grid.toRows)
private def box30597_6_gram11_run32 : Option (Grid 12) := box30597_6_gram11_run32Rows.map Grid.ofRows
private theorem box30597_6_gram11_run32_eq : (box30597_6_gram11_run0.bind (run row30597Orientation.signs 15 0xa083806363a163717361312063ba32ba73a8b342b371b761a37043b973a8)) = box30597_6_gram11_run32 := by decide +kernel

private theorem box30597_6_gram11_run : box30597_6_gram10_left.bind (run row30597Orientation.signs 47 0xa083806363a163717361312063ba32ba73a8b342b371b761a37043b973a8a083b4a2b321a021a37031708075a2657354b1a242a1a471a061a451a02153706320321085a7a675a26573545471a751a6515370732053207152615270525021) = box30597_6_gram11_run32 :=
  run_from_eq row30597Orientation.signs 32 15 0xa083806363a163717361312063ba32ba73a8b342b371b761a37043b973a8a083b4a2b321a021a37031708075a2657354b1a242a1a471a061a451a02153706320321085a7a675a26573545471a751a6515370732053207152615270525021 box30597_6_gram11_run0_eq (box30597_6_gram11_run32_eq)

def box30597_6_gram11 : Tree 12 := .close 47 0xa083806363a163717361312063ba32ba73a8b342b371b761a37043b973a8a083b4a2b321a021a37031708075a2657354b1a242a1a471a061a451a02153706320321085a7a675a26573545471a751a6515370732053207152615270525021
private theorem box30597_6_gram11_checked : box30597_6_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram11_run (by decide +kernel)

private def box30597_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram10_right.bind (run row30597Orientation.signs 26 0xa731a730312032ba73a8a265b371a061a370317073a8a675b761a061a751a3706175b1a2715270526052734242a1a321a0215021))).map Grid.toRows)
private def box30597_6_gram12_run0 : Option (Grid 12) := box30597_6_gram12_run0Rows.map Grid.ofRows
private theorem box30597_6_gram12_run0_eq : (box30597_6_gram10_right.bind (run row30597Orientation.signs 26 0xa731a730312032ba73a8a265b371a061a370317073a8a675b761a061a751a3706175b1a2715270526052734242a1a321a0215021)) = box30597_6_gram12_run0 := by decide +kernel

private theorem box30597_6_gram12_run : box30597_6_gram10_right.bind (run row30597Orientation.signs 26 0xa731a730312032ba73a8a265b371a061a370317073a8a675b761a061a751a3706175b1a2715270526052734242a1a321a0215021) = box30597_6_gram12_run0 :=
  box30597_6_gram12_run0_eq

def box30597_6_gram12 : Tree 12 := .close 26 0xa731a730312032ba73a8a265b371a061a370317073a8a675b761a061a751a3706175b1a2715270526052734242a1a321a0215021
private theorem box30597_6_gram12_checked : box30597_6_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram12_run (by decide +kernel)

def box30597_6_gram10 : Tree 12 := .split 0 0x0 1 2 (164179223900213) box30597_6_gram11 box30597_6_gram12
private theorem box30597_6_gram10_checked : box30597_6_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram10_run box30597_6_gram10_left_eq box30597_6_gram10_right_eq box30597_6_gram11_checked box30597_6_gram12_checked

def box30597_6_gram6 : Tree 12 := .split 8 0x31203210a265a4513120a6755471a751 1 10 (74492208009887) box30597_6_gram7 box30597_6_gram10
private theorem box30597_6_gram6_checked : box30597_6_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram6_run box30597_6_gram6_left_eq box30597_6_gram6_right_eq box30597_6_gram7_checked box30597_6_gram10_checked

def box30597_6_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (151490170794390) box30597_6_gram5 box30597_6_gram6
private theorem box30597_6_gram4_checked : box30597_6_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram4_run box30597_6_gram4_left_eq box30597_6_gram4_right_eq box30597_6_gram5_checked box30597_6_gram6_checked

private theorem box30597_6_gram13_run : box30597_6_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram3_right

private def box30597_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram3_right 0 0 1 2 (148445689220273) false).map Grid.toRows)
private def box30597_6_gram13_left : Option (Grid 12) := box30597_6_gram13_leftRows.map Grid.ofRows
private theorem box30597_6_gram13_left_eq : splitChild? row30597Orientation.signs box30597_6_gram3_right 0 0 1 2 (148445689220273) false = box30597_6_gram13_left := by decide +kernel

private def box30597_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram3_right 0 0 1 2 (148445689220273) true).map Grid.toRows)
private def box30597_6_gram13_right : Option (Grid 12) := box30597_6_gram13_rightRows.map Grid.ofRows
private theorem box30597_6_gram13_right_eq : splitChild? row30597Orientation.signs box30597_6_gram3_right 0 0 1 2 (148445689220273) true = box30597_6_gram13_right := by decide +kernel

private def box30597_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021))).map Grid.toRows)
private def box30597_6_gram14_run0 : Option (Grid 12) := box30597_6_gram14_run0Rows.map Grid.ofRows
private theorem box30597_6_gram14_run0_eq : (box30597_6_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021)) = box30597_6_gram14_run0 := by decide +kernel

private theorem box30597_6_gram14_run : box30597_6_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021) = box30597_6_gram14_run0 :=
  box30597_6_gram14_run0_eq

private def box30597_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram14_run0 0 0 1 10 (112172701289074) false).map Grid.toRows)
private def box30597_6_gram14_left : Option (Grid 12) := box30597_6_gram14_leftRows.map Grid.ofRows
private theorem box30597_6_gram14_left_eq : splitChild? row30597Orientation.signs box30597_6_gram14_run0 0 0 1 10 (112172701289074) false = box30597_6_gram14_left := by decide +kernel

private def box30597_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram14_run0 0 0 1 10 (112172701289074) true).map Grid.toRows)
private def box30597_6_gram14_right : Option (Grid 12) := box30597_6_gram14_rightRows.map Grid.ofRows
private theorem box30597_6_gram14_right_eq : splitChild? row30597Orientation.signs box30597_6_gram14_run0 0 0 1 10 (112172701289074) true = box30597_6_gram14_right := by decide +kernel

private def box30597_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621))).map Grid.toRows)
private def box30597_6_gram15_run0 : Option (Grid 12) := box30597_6_gram15_run0Rows.map Grid.ofRows
private theorem box30597_6_gram15_run0_eq : (box30597_6_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621)) = box30597_6_gram15_run0 := by decide +kernel

private theorem box30597_6_gram15_run : box30597_6_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621) = box30597_6_gram15_run0 :=
  box30597_6_gram15_run0_eq

private def box30597_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram15_run0 0 0 1 2 (134234395327391) false).map Grid.toRows)
private def box30597_6_gram15_left : Option (Grid 12) := box30597_6_gram15_leftRows.map Grid.ofRows
private theorem box30597_6_gram15_left_eq : splitChild? row30597Orientation.signs box30597_6_gram15_run0 0 0 1 2 (134234395327391) false = box30597_6_gram15_left := by decide +kernel

private def box30597_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram15_run0 0 0 1 2 (134234395327391) true).map Grid.toRows)
private def box30597_6_gram15_right : Option (Grid 12) := box30597_6_gram15_rightRows.map Grid.ofRows
private theorem box30597_6_gram15_right_eq : splitChild? row30597Orientation.signs box30597_6_gram15_run0 0 0 1 2 (134234395327391) true = box30597_6_gram15_right := by decide +kernel

private def box30597_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram15_left.bind (run row30597Orientation.signs 23 0xa0b6b094a061904191b74076647597b4b4a2b1a2a4715471b761b061a751a265b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_6_gram16_run0 : Option (Grid 12) := box30597_6_gram16_run0Rows.map Grid.ofRows
private theorem box30597_6_gram16_run0_eq : (box30597_6_gram15_left.bind (run row30597Orientation.signs 23 0xa0b6b094a061904191b74076647597b4b4a2b1a2a4715471b761b061a751a265b1a27152615270526052a6215021)) = box30597_6_gram16_run0 := by decide +kernel

private theorem box30597_6_gram16_run : box30597_6_gram15_left.bind (run row30597Orientation.signs 23 0xa0b6b094a061904191b74076647597b4b4a2b1a2a4715471b761b061a751a265b1a27152615270526052a6215021) = box30597_6_gram16_run0 :=
  box30597_6_gram16_run0_eq

def box30597_6_gram16 : Tree 12 := .close 23 0xa0b6b094a061904191b74076647597b4b4a2b1a2a4715471b761b061a751a265b1a27152615270526052a6215021
private theorem box30597_6_gram16_checked : box30597_6_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram16_run (by decide +kernel)

private def box30597_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram15_right.bind (run row30597Orientation.signs 30 0xa0b6b093b342904143b991b797b49174b4a2b3213120427597b4b4a2a47154714071b761b061a75132704075b1a27152615270526052a05150213210))).map Grid.toRows)
private def box30597_6_gram17_run0 : Option (Grid 12) := box30597_6_gram17_run0Rows.map Grid.ofRows
private theorem box30597_6_gram17_run0_eq : (box30597_6_gram15_right.bind (run row30597Orientation.signs 30 0xa0b6b093b342904143b991b797b49174b4a2b3213120427597b4b4a2a47154714071b761b061a75132704075b1a27152615270526052a05150213210)) = box30597_6_gram17_run0 := by decide +kernel

private theorem box30597_6_gram17_run : box30597_6_gram15_right.bind (run row30597Orientation.signs 30 0xa0b6b093b342904143b991b797b49174b4a2b3213120427597b4b4a2a47154714071b761b061a75132704075b1a27152615270526052a05150213210) = box30597_6_gram17_run0 :=
  box30597_6_gram17_run0_eq

def box30597_6_gram17 : Tree 12 := .close 30 0xa0b6b093b342904143b991b797b49174b4a2b3213120427597b4b4a2a47154714071b761b061a75132704075b1a27152615270526052a05150213210
private theorem box30597_6_gram17_checked : box30597_6_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram17_run (by decide +kernel)

def box30597_6_gram15 : Tree 12 := .split 5 0xa265a675a751a451a621 1 2 (134234395327391) box30597_6_gram16 box30597_6_gram17
private theorem box30597_6_gram15_checked : box30597_6_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram15_run box30597_6_gram15_left_eq box30597_6_gram15_right_eq box30597_6_gram16_checked box30597_6_gram17_checked

private theorem box30597_6_gram18_run : box30597_6_gram14_right.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram14_right :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram14_right

private def box30597_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram14_right 0 0 1 2 (134234395327391) false).map Grid.toRows)
private def box30597_6_gram18_left : Option (Grid 12) := box30597_6_gram18_leftRows.map Grid.ofRows
private theorem box30597_6_gram18_left_eq : splitChild? row30597Orientation.signs box30597_6_gram14_right 0 0 1 2 (134234395327391) false = box30597_6_gram18_left := by decide +kernel

private def box30597_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram14_right 0 0 1 2 (134234395327391) true).map Grid.toRows)
private def box30597_6_gram18_right : Option (Grid 12) := box30597_6_gram18_rightRows.map Grid.ofRows
private theorem box30597_6_gram18_right_eq : splitChild? row30597Orientation.signs box30597_6_gram14_right 0 0 1 2 (134234395327391) true = box30597_6_gram18_right := by decide +kernel

private def box30597_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram18_left.bind (run row30597Orientation.signs 32 0xa210a0b6b093b342904143b991b7a2659764b4a2b761b32131204076a67564754275b1a2a4715471a7513270a475a765a2657152615270526052a051a6215021))).map Grid.toRows)
private def box30597_6_gram19_run0 : Option (Grid 12) := box30597_6_gram19_run0Rows.map Grid.ofRows
private theorem box30597_6_gram19_run0_eq : (box30597_6_gram18_left.bind (run row30597Orientation.signs 32 0xa210a0b6b093b342904143b991b7a2659764b4a2b761b32131204076a67564754275b1a2a4715471a7513270a475a765a2657152615270526052a051a6215021)) = box30597_6_gram19_run0 := by decide +kernel

private theorem box30597_6_gram19_run : box30597_6_gram18_left.bind (run row30597Orientation.signs 32 0xa210a0b6b093b342904143b991b7a2659764b4a2b761b32131204076a67564754275b1a2a4715471a7513270a475a765a2657152615270526052a051a6215021) = box30597_6_gram19_run0 :=
  box30597_6_gram19_run0_eq

def box30597_6_gram19 : Tree 12 := .close 32 0xa210a0b6b093b342904143b991b7a2659764b4a2b761b32131204076a67564754275b1a2a4715471a7513270a475a765a2657152615270526052a051a6215021
private theorem box30597_6_gram19_checked : box30597_6_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram19_run (by decide +kernel)

private def box30597_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram18_right.bind (run row30597Orientation.signs 32 0xb093b061b370b760b16073a8b0939041b321a37091b797647354537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210))).map Grid.toRows)
private def box30597_6_gram20_run0 : Option (Grid 12) := box30597_6_gram20_run0Rows.map Grid.ofRows
private theorem box30597_6_gram20_run0_eq : (box30597_6_gram18_right.bind (run row30597Orientation.signs 32 0xb093b061b370b760b16073a8b0939041b321a37091b797647354537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210)) = box30597_6_gram20_run0 := by decide +kernel

private def box30597_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram20_run0.bind (run row30597Orientation.signs 4 0xb093b061b370b760))).map Grid.toRows)
private def box30597_6_gram20_run32 : Option (Grid 12) := box30597_6_gram20_run32Rows.map Grid.ofRows
private theorem box30597_6_gram20_run32_eq : (box30597_6_gram20_run0.bind (run row30597Orientation.signs 4 0xb093b061b370b760)) = box30597_6_gram20_run32 := by decide +kernel

private theorem box30597_6_gram20_run : box30597_6_gram18_right.bind (run row30597Orientation.signs 36 0xb093b061b370b760b16073a8b0939041b321a37091b797647354537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210) = box30597_6_gram20_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xb093b061b370b760b16073a8b0939041b321a37091b797647354537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210 box30597_6_gram20_run0_eq (box30597_6_gram20_run32_eq)

def box30597_6_gram20 : Tree 12 := .close 36 0xb093b061b370b760b16073a8b0939041b321a37091b797647354537031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a051502131203210
private theorem box30597_6_gram20_checked : box30597_6_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram20_run (by decide +kernel)

def box30597_6_gram18 : Tree 12 := .split 0 0x0 1 2 (134234395327391) box30597_6_gram19 box30597_6_gram20
private theorem box30597_6_gram18_checked : box30597_6_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram18_run box30597_6_gram18_left_eq box30597_6_gram18_right_eq box30597_6_gram19_checked box30597_6_gram20_checked

def box30597_6_gram14 : Tree 12 := .split 6 0x64525471b062715260525021 1 10 (112172701289074) box30597_6_gram15 box30597_6_gram18
private theorem box30597_6_gram14_checked : box30597_6_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram14_run box30597_6_gram14_left_eq box30597_6_gram14_right_eq box30597_6_gram15_checked box30597_6_gram18_checked

private def box30597_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram13_right.bind (run row30597Orientation.signs 5 0x6175b062715231203210))).map Grid.toRows)
private def box30597_6_gram21_run0 : Option (Grid 12) := box30597_6_gram21_run0Rows.map Grid.ofRows
private theorem box30597_6_gram21_run0_eq : (box30597_6_gram13_right.bind (run row30597Orientation.signs 5 0x6175b062715231203210)) = box30597_6_gram21_run0 := by decide +kernel

private theorem box30597_6_gram21_run : box30597_6_gram13_right.bind (run row30597Orientation.signs 5 0x6175b062715231203210) = box30597_6_gram21_run0 :=
  box30597_6_gram21_run0_eq

private def box30597_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram21_run0 0 0 1 10 (112172701289074) false).map Grid.toRows)
private def box30597_6_gram21_left : Option (Grid 12) := box30597_6_gram21_leftRows.map Grid.ofRows
private theorem box30597_6_gram21_left_eq : splitChild? row30597Orientation.signs box30597_6_gram21_run0 0 0 1 10 (112172701289074) false = box30597_6_gram21_left := by decide +kernel

private def box30597_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram21_run0 0 0 1 10 (112172701289074) true).map Grid.toRows)
private def box30597_6_gram21_right : Option (Grid 12) := box30597_6_gram21_rightRows.map Grid.ofRows
private theorem box30597_6_gram21_right_eq : splitChild? row30597Orientation.signs box30597_6_gram21_run0 0 0 1 10 (112172701289074) true = box30597_6_gram21_right := by decide +kernel

private def box30597_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram21_left.bind (run row30597Orientation.signs 2 0xb761b1a2))).map Grid.toRows)
private def box30597_6_gram22_run0 : Option (Grid 12) := box30597_6_gram22_run0Rows.map Grid.ofRows
private theorem box30597_6_gram22_run0_eq : (box30597_6_gram21_left.bind (run row30597Orientation.signs 2 0xb761b1a2)) = box30597_6_gram22_run0 := by decide +kernel

private theorem box30597_6_gram22_run : box30597_6_gram21_left.bind (run row30597Orientation.signs 2 0xb761b1a2) = box30597_6_gram22_run0 :=
  box30597_6_gram22_run0_eq

private def box30597_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram22_run0 0 0 1 2 (162656983113154) false).map Grid.toRows)
private def box30597_6_gram22_left : Option (Grid 12) := box30597_6_gram22_leftRows.map Grid.ofRows
private theorem box30597_6_gram22_left_eq : splitChild? row30597Orientation.signs box30597_6_gram22_run0 0 0 1 2 (162656983113154) false = box30597_6_gram22_left := by decide +kernel

private def box30597_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram22_run0 0 0 1 2 (162656983113154) true).map Grid.toRows)
private def box30597_6_gram22_right : Option (Grid 12) := box30597_6_gram22_rightRows.map Grid.ofRows
private theorem box30597_6_gram22_right_eq : splitChild? row30597Orientation.signs box30597_6_gram22_run0 0 0 1 2 (162656983113154) true = box30597_6_gram22_right := by decide +kernel

private def box30597_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram22_left.bind (run row30597Orientation.signs 32 0xa0b6b0939043b371b761312032ba43b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a061a4514051a370a675427573545471a751a65153705310b0727152615270526052a251a051a3215021))).map Grid.toRows)
private def box30597_6_gram23_run0 : Option (Grid 12) := box30597_6_gram23_run0Rows.map Grid.ofRows
private theorem box30597_6_gram23_run0_eq : (box30597_6_gram22_left.bind (run row30597Orientation.signs 32 0xa0b6b0939043b371b761312032ba43b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a061a4514051a370a675427573545471a751a65153705310b0727152615270526052a251a051a3215021)) = box30597_6_gram23_run0 := by decide +kernel

private def box30597_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram23_run0.bind (run row30597Orientation.signs 8 0xa0b6b0939043b371b761312032ba43b9))).map Grid.toRows)
private def box30597_6_gram23_run32 : Option (Grid 12) := box30597_6_gram23_run32Rows.map Grid.ofRows
private theorem box30597_6_gram23_run32_eq : (box30597_6_gram23_run0.bind (run row30597Orientation.signs 8 0xa0b6b0939043b371b761312032ba43b9)) = box30597_6_gram23_run32 := by decide +kernel

private theorem box30597_6_gram23_run : box30597_6_gram22_left.bind (run row30597Orientation.signs 40 0xa0b6b0939043b371b761312032ba43b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a061a4514051a370a675427573545471a751a65153705310b0727152615270526052a251a051a3215021) = box30597_6_gram23_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0xa0b6b0939043b371b761312032ba43b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a061a4514051a370a675427573545471a751a65153705310b0727152615270526052a251a051a3215021 box30597_6_gram23_run0_eq (box30597_6_gram23_run32_eq)

def box30597_6_gram23 : Tree 12 := .close 40 0xa0b6b0939043b371b761312032ba43b973a8b4a2b1a2b371b761a370317073a8a265b1a2a471a061a4514051a370a675427573545471a751a65153705310b0727152615270526052a251a051a3215021
private theorem box30597_6_gram23_checked : box30597_6_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram23_run (by decide +kernel)

private def box30597_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram22_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37073a885a7b761a061a751a651a3216175b1a2b072715270526052a251502131203210))).map Grid.toRows)
private def box30597_6_gram24_run0 : Option (Grid 12) := box30597_6_gram24_run0Rows.map Grid.ofRows
private theorem box30597_6_gram24_run0_eq : (box30597_6_gram22_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37073a885a7b761a061a751a651a3216175b1a2b072715270526052a251502131203210)) = box30597_6_gram24_run0 := by decide +kernel

private theorem box30597_6_gram24_run : box30597_6_gram22_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37073a885a7b761a061a751a651a3216175b1a2b072715270526052a251502131203210) = box30597_6_gram24_run0 :=
  box30597_6_gram24_run0_eq

def box30597_6_gram24 : Tree 12 := .close 27 0xa0b6b083b871b3718061317073a881a78175a37073a885a7b761a061a751a651a3216175b1a2b072715270526052a251502131203210
private theorem box30597_6_gram24_checked : box30597_6_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram24_run (by decide +kernel)

def box30597_6_gram22 : Tree 12 := .split 2 0xb761b1a2 1 2 (162656983113154) box30597_6_gram23 box30597_6_gram24
private theorem box30597_6_gram22_checked : box30597_6_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram22_run box30597_6_gram22_left_eq box30597_6_gram22_right_eq box30597_6_gram23_checked box30597_6_gram24_checked

private theorem box30597_6_gram25_run : box30597_6_gram21_right.bind (run row30597Orientation.signs 0 0x0) = box30597_6_gram21_right :=
  run_from_zero row30597Orientation.signs 0 box30597_6_gram21_right

private def box30597_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram21_right 0 0 1 2 (162656983113154) false).map Grid.toRows)
private def box30597_6_gram25_left : Option (Grid 12) := box30597_6_gram25_leftRows.map Grid.ofRows
private theorem box30597_6_gram25_left_eq : splitChild? row30597Orientation.signs box30597_6_gram21_right 0 0 1 2 (162656983113154) false = box30597_6_gram25_left := by decide +kernel

private def box30597_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram21_right 0 0 1 2 (162656983113154) true).map Grid.toRows)
private def box30597_6_gram25_right : Option (Grid 12) := box30597_6_gram25_rightRows.map Grid.ofRows
private theorem box30597_6_gram25_right_eq : splitChild? row30597Orientation.signs box30597_6_gram21_right 0 0 1 2 (162656983113154) true = box30597_6_gram25_right := by decide +kernel

private def box30597_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram25_left.bind (run row30597Orientation.signs 31 0xa0b6b083b871b371317073a88061a37081a781757354a061537085a7a67573545471b761b061a751a65153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_6_gram26_run0 : Option (Grid 12) := box30597_6_gram26_run0Rows.map Grid.ofRows
private theorem box30597_6_gram26_run0_eq : (box30597_6_gram25_left.bind (run row30597Orientation.signs 31 0xa0b6b083b871b371317073a88061a37081a781757354a061537085a7a67573545471b761b061a751a65153705310b1a27152615270526052a251a0515021)) = box30597_6_gram26_run0 := by decide +kernel

private theorem box30597_6_gram26_run : box30597_6_gram25_left.bind (run row30597Orientation.signs 31 0xa0b6b083b871b371317073a88061a37081a781757354a061537085a7a67573545471b761b061a751a65153705310b1a27152615270526052a251a0515021) = box30597_6_gram26_run0 :=
  box30597_6_gram26_run0_eq

def box30597_6_gram26 : Tree 12 := .close 31 0xa0b6b083b871b371317073a88061a37081a781757354a061537085a7a67573545471b761b061a751a65153705310b1a27152615270526052a251a0515021
private theorem box30597_6_gram26_checked : box30597_6_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box30597_6_gram26_run (by decide +kernel)

private def box30597_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram25_right.bind (run row30597Orientation.signs 32 0x63b1b37163713170631031b7b173b37273b173816381317081606320312081a7a78581757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021))).map Grid.toRows)
private def box30597_6_gram27_run0 : Option (Grid 12) := box30597_6_gram27_run0Rows.map Grid.ofRows
private theorem box30597_6_gram27_run0_eq : (box30597_6_gram25_right.bind (run row30597Orientation.signs 32 0x63b1b37163713170631031b7b173b37273b173816381317081606320312081a7a78581757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021)) = box30597_6_gram27_run0 := by decide +kernel

private def box30597_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_gram27_run0.bind (run row30597Orientation.signs 4 0x63b1b37163713170))).map Grid.toRows)
private def box30597_6_gram27_run32 : Option (Grid 12) := box30597_6_gram27_run32Rows.map Grid.ofRows
private theorem box30597_6_gram27_run32_eq : (box30597_6_gram27_run0.bind (run row30597Orientation.signs 4 0x63b1b37163713170)) = box30597_6_gram27_run32 := by decide +kernel

private theorem box30597_6_gram27_run : box30597_6_gram25_right.bind (run row30597Orientation.signs 36 0x63b1b37163713170631031b7b173b37273b173816381317081606320312081a7a78581757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021) = box30597_6_gram27_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0x63b1b37163713170631031b7b173b37273b173816381317081606320312081a7a78581757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021 box30597_6_gram27_run0_eq (box30597_6_gram27_run32_eq)

def box30597_6_gram27 : Tree 12 := .close 36 0x63b1b37163713170631031b7b173b37273b173816381317081606320312081a7a78581757354537085a7735470525471b7615061a751537053206175b1a2715270526052a2515021
private theorem box30597_6_gram27_checked : box30597_6_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box30597_6_gram27_run (by decide +kernel)

def box30597_6_gram25 : Tree 12 := .split 0 0x0 1 2 (162656983113154) box30597_6_gram26 box30597_6_gram27
private theorem box30597_6_gram25_checked : box30597_6_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram25_run box30597_6_gram25_left_eq box30597_6_gram25_right_eq box30597_6_gram26_checked box30597_6_gram27_checked

def box30597_6_gram21 : Tree 12 := .split 5 0x6175b062715231203210 1 10 (112172701289074) box30597_6_gram22 box30597_6_gram25
private theorem box30597_6_gram21_checked : box30597_6_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram21_run box30597_6_gram21_left_eq box30597_6_gram21_right_eq box30597_6_gram22_checked box30597_6_gram25_checked

def box30597_6_gram13 : Tree 12 := .split 0 0x0 1 2 (148445689220273) box30597_6_gram14 box30597_6_gram21
private theorem box30597_6_gram13_checked : box30597_6_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram13_run box30597_6_gram13_left_eq box30597_6_gram13_right_eq box30597_6_gram14_checked box30597_6_gram21_checked

def box30597_6_gram3 : Tree 12 := .split 1 0x3210 1 10 (93332454649481) box30597_6_gram4 box30597_6_gram13
private theorem box30597_6_gram3_checked : box30597_6_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_6_gram3_run box30597_6_gram3_left_eq box30597_6_gram3_right_eq box30597_6_gram4_checked box30597_6_gram13_checked

def box30597_6_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (120023101434510) box30597_6_gram2 box30597_6_gram3
theorem box30597_6_gram1_checked : box30597_6_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_6_gram1_run box30597_6_gram1_left_eq box30597_6_gram1_right_eq box30597_6_gram2_checked box30597_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
