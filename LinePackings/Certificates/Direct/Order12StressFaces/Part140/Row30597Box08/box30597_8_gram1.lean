module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08.Bounds

/-! # Gram checks for row 30597 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
private def box30597_8_gram1_run0 : Option (Grid 12) := box30597_8_gram1_run0Rows.map Grid.ofRows
private theorem box30597_8_gram1_run0_eq : (box30597_8_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_8_gram1_run0 := by decide +kernel

private theorem box30597_8_gram1_run : box30597_8_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_8_gram1_run0 :=
  box30597_8_gram1_run0_eq

private def box30597_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram1_run0 0 0 1 2 (118817133457577) false).map Grid.toRows)
private def box30597_8_gram1_left : Option (Grid 12) := box30597_8_gram1_leftRows.map Grid.ofRows
private theorem box30597_8_gram1_left_eq : splitChild? row30597Orientation.signs box30597_8_gram1_run0 0 0 1 2 (118817133457577) false = box30597_8_gram1_left := by decide +kernel

private def box30597_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram1_run0 0 0 1 2 (118817133457577) true).map Grid.toRows)
private def box30597_8_gram1_right : Option (Grid 12) := box30597_8_gram1_rightRows.map Grid.ofRows
private theorem box30597_8_gram1_right_eq : splitChild? row30597Orientation.signs box30597_8_gram1_run0 0 0 1 2 (118817133457577) true = box30597_8_gram1_right := by decide +kernel

private def box30597_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram1_left.bind (run row30597Orientation.signs 32 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7b576647542752175b765a26597b496b4917497647154b5a2b4a2b1a27152b1425471b761a621a421b576647542752175b765a2657154b5a2b4a2b1a271525471b761a621a421b576407664754275a1752175a2657154b7a2715270525471b761a6215021a475a1752175a7657154b1a2b0626452715254712175a2657152a621))).map Grid.toRows)
private def box30597_8_gram2_run0 : Option (Grid 12) := box30597_8_gram2_run0Rows.map Grid.ofRows
private theorem box30597_8_gram2_run0_eq : (box30597_8_gram1_left.bind (run row30597Orientation.signs 32 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7b576647542752175b765a26597b496b4917497647154b5a2b4a2b1a27152b1425471b761a621a421b576647542752175b765a2657154b5a2b4a2b1a271525471b761a621a421b576407664754275a1752175a2657154b7a2715270525471b761a6215021a475a1752175a7657154b1a2b0626452715254712175a2657152a621)) = box30597_8_gram2_run0 := by decide +kernel

private def box30597_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram2_run0.bind (run row30597Orientation.signs 32 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7b576647542752175b765a26597b496b4917497647154b5a2b4a2b1a27152b1425471b761a621a421b576647542752175b765a2657154b5a2b4a2b1a271525471))).map Grid.toRows)
private def box30597_8_gram2_run32 : Option (Grid 12) := box30597_8_gram2_run32Rows.map Grid.ofRows
private theorem box30597_8_gram2_run32_eq : (box30597_8_gram2_run0.bind (run row30597Orientation.signs 32 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7b576647542752175b765a26597b496b4917497647154b5a2b4a2b1a27152b1425471b761a621a421b576647542752175b765a2657154b5a2b4a2b1a271525471)) = box30597_8_gram2_run32 := by decide +kernel

private def box30597_8_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram2_run32.bind (run row30597Orientation.signs 32 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7))).map Grid.toRows)
private def box30597_8_gram2_run64 : Option (Grid 12) := box30597_8_gram2_run64Rows.map Grid.ofRows
private theorem box30597_8_gram2_run64_eq : (box30597_8_gram2_run32.bind (run row30597Orientation.signs 32 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7)) = box30597_8_gram2_run64 := by decide +kernel

private def box30597_8_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram2_run64.bind (run row30597Orientation.signs 8 0x10b6b076b194b094b4a2615270526052))).map Grid.toRows)
private def box30597_8_gram2_run96 : Option (Grid 12) := box30597_8_gram2_run96Rows.map Grid.ofRows
private theorem box30597_8_gram2_run96_eq : (box30597_8_gram2_run64.bind (run row30597Orientation.signs 8 0x10b6b076b194b094b4a2615270526052)) = box30597_8_gram2_run96 := by decide +kernel

private theorem box30597_8_gram2_run : box30597_8_gram1_left.bind (run row30597Orientation.signs 104 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7b576647542752175b765a26597b496b4917497647154b5a2b4a2b1a27152b1425471b761a621a421b576647542752175b765a2657154b5a2b4a2b1a271525471b761a621a421b576407664754275a1752175a2657154b7a2715270525471b761a6215021a475a1752175a7657154b1a2b0626452715254712175a2657152a621) = box30597_8_gram2_run96 :=
  run_from_eq row30597Orientation.signs 32 72 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7b576647542752175b765a26597b496b4917497647154b5a2b4a2b1a27152b1425471b761a621a421b576647542752175b765a2657154b5a2b4a2b1a271525471b761a621a421b576407664754275a1752175a2657154b7a2715270525471b761a6215021a475a1752175a7657154b1a2b0626452715254712175a2657152a621 box30597_8_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 40 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7b576647542752175b765a26597b496b4917497647154b5a2b4a2b1a27152b1425471b761a621a421b576647542752175b765a2657154b5a2b4a2b1a271525471 box30597_8_gram2_run32_eq (run_from_eq row30597Orientation.signs 32 8 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7 box30597_8_gram2_run64_eq (box30597_8_gram2_run96_eq)))

def box30597_8_gram2 : Tree 12 := .close 104 0x10b6b076b194b094b4a2615270526052b761405190415041a4215021b760914040b991b7b07642752175b765b194b09497647154b5a2b4a2b1a27152705260525471b76140519041a4215021402191b7b576647542752175b765a26597b496b4917497647154b5a2b4a2b1a27152b1425471b761a621a421b576647542752175b765a2657154b5a2b4a2b1a271525471b761a621a421b576407664754275a1752175a2657154b7a2715270525471b761a6215021a475a1752175a7657154b1a2b0626452715254712175a2657152a621
private theorem box30597_8_gram2_checked : box30597_8_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram2_run (by decide +kernel)

private def box30597_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_8_gram3_run0 : Option (Grid 12) := box30597_8_gram3_run0Rows.map Grid.ofRows
private theorem box30597_8_gram3_run0_eq : (box30597_8_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_8_gram3_run0 := by decide +kernel

private theorem box30597_8_gram3_run : box30597_8_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_8_gram3_run0 :=
  box30597_8_gram3_run0_eq

private def box30597_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram3_run0 0 0 1 10 (98283240656066) false).map Grid.toRows)
private def box30597_8_gram3_left : Option (Grid 12) := box30597_8_gram3_leftRows.map Grid.ofRows
private theorem box30597_8_gram3_left_eq : splitChild? row30597Orientation.signs box30597_8_gram3_run0 0 0 1 10 (98283240656066) false = box30597_8_gram3_left := by decide +kernel

private def box30597_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram3_run0 0 0 1 10 (98283240656066) true).map Grid.toRows)
private def box30597_8_gram3_right : Option (Grid 12) := box30597_8_gram3_rightRows.map Grid.ofRows
private theorem box30597_8_gram3_right_eq : splitChild? row30597Orientation.signs box30597_8_gram3_run0 0 0 1 10 (98283240656066) true = box30597_8_gram3_right := by decide +kernel

private def box30597_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_8_gram4_run0 : Option (Grid 12) := box30597_8_gram4_run0Rows.map Grid.ofRows
private theorem box30597_8_gram4_run0_eq : (box30597_8_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_8_gram4_run0 := by decide +kernel

private theorem box30597_8_gram4_run : box30597_8_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_8_gram4_run0 :=
  box30597_8_gram4_run0_eq

private def box30597_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram4_run0 0 0 1 2 (150649936201548) false).map Grid.toRows)
private def box30597_8_gram4_left : Option (Grid 12) := box30597_8_gram4_leftRows.map Grid.ofRows
private theorem box30597_8_gram4_left_eq : splitChild? row30597Orientation.signs box30597_8_gram4_run0 0 0 1 2 (150649936201548) false = box30597_8_gram4_left := by decide +kernel

private def box30597_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram4_run0 0 0 1 2 (150649936201548) true).map Grid.toRows)
private def box30597_8_gram4_right : Option (Grid 12) := box30597_8_gram4_rightRows.map Grid.ofRows
private theorem box30597_8_gram4_right_eq : splitChild? row30597Orientation.signs box30597_8_gram4_run0 0 0 1 2 (150649936201548) true = box30597_8_gram4_right := by decide +kernel

private def box30597_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram4_left.bind (run row30597Orientation.signs 32 0xa1b6617571a4b194a4b2b492921092ba91b792749754b76195b7b194975495baa941904191b797b49174b761b76597b4b7a2b5a2b4a2b1a2b765a265b5a2a4719541b5a6a675a47542754075a2655471a751a651a1757152615270525021))).map Grid.toRows)
private def box30597_8_gram5_run0 : Option (Grid 12) := box30597_8_gram5_run0Rows.map Grid.ofRows
private theorem box30597_8_gram5_run0_eq : (box30597_8_gram4_left.bind (run row30597Orientation.signs 32 0xa1b6617571a4b194a4b2b492921092ba91b792749754b76195b7b194975495baa941904191b797b49174b761b76597b4b7a2b5a2b4a2b1a2b765a265b5a2a4719541b5a6a675a47542754075a2655471a751a651a1757152615270525021)) = box30597_8_gram5_run0 := by decide +kernel

private def box30597_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram5_run0.bind (run row30597Orientation.signs 15 0xa1b6617571a4b194a4b2b492921092ba91b792749754b76195b7b1949754))).map Grid.toRows)
private def box30597_8_gram5_run32 : Option (Grid 12) := box30597_8_gram5_run32Rows.map Grid.ofRows
private theorem box30597_8_gram5_run32_eq : (box30597_8_gram5_run0.bind (run row30597Orientation.signs 15 0xa1b6617571a4b194a4b2b492921092ba91b792749754b76195b7b1949754)) = box30597_8_gram5_run32 := by decide +kernel

private theorem box30597_8_gram5_run : box30597_8_gram4_left.bind (run row30597Orientation.signs 47 0xa1b6617571a4b194a4b2b492921092ba91b792749754b76195b7b194975495baa941904191b797b49174b761b76597b4b7a2b5a2b4a2b1a2b765a265b5a2a4719541b5a6a675a47542754075a2655471a751a651a1757152615270525021) = box30597_8_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 15 0xa1b6617571a4b194a4b2b492921092ba91b792749754b76195b7b194975495baa941904191b797b49174b761b76597b4b7a2b5a2b4a2b1a2b765a265b5a2a4719541b5a6a675a47542754075a2655471a751a651a1757152615270525021 box30597_8_gram5_run0_eq (box30597_8_gram5_run32_eq)

def box30597_8_gram5 : Tree 12 := .close 47 0xa1b6617571a4b194a4b2b492921092ba91b792749754b76195b7b194975495baa941904191b797b49174b761b76597b4b7a2b5a2b4a2b1a2b765a265b5a2a4719541b5a6a675a47542754075a2655471a751a651a1757152615270525021
private theorem box30597_8_gram5_checked : box30597_8_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram5_run (by decide +kernel)

private def box30597_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram4_right.bind (run row30597Orientation.signs 9 0xa265a451a6755471a7516175715231203210))).map Grid.toRows)
private def box30597_8_gram6_run0 : Option (Grid 12) := box30597_8_gram6_run0Rows.map Grid.ofRows
private theorem box30597_8_gram6_run0_eq : (box30597_8_gram4_right.bind (run row30597Orientation.signs 9 0xa265a451a6755471a7516175715231203210)) = box30597_8_gram6_run0 := by decide +kernel

private theorem box30597_8_gram6_run : box30597_8_gram4_right.bind (run row30597Orientation.signs 9 0xa265a451a6755471a7516175715231203210) = box30597_8_gram6_run0 :=
  box30597_8_gram6_run0_eq

private def box30597_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram6_run0 0 0 1 10 (80144979715259) false).map Grid.toRows)
private def box30597_8_gram6_left : Option (Grid 12) := box30597_8_gram6_leftRows.map Grid.ofRows
private theorem box30597_8_gram6_left_eq : splitChild? row30597Orientation.signs box30597_8_gram6_run0 0 0 1 10 (80144979715259) false = box30597_8_gram6_left := by decide +kernel

private def box30597_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram6_run0 0 0 1 10 (80144979715259) true).map Grid.toRows)
private def box30597_8_gram6_right : Option (Grid 12) := box30597_8_gram6_rightRows.map Grid.ofRows
private theorem box30597_8_gram6_right_eq : splitChild? row30597Orientation.signs box30597_8_gram6_run0 0 0 1 10 (80144979715259) true = box30597_8_gram6_right := by decide +kernel

private def box30597_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram6_left.bind (run row30597Orientation.signs 6 0x81a5a26585a7a675a751a451))).map Grid.toRows)
private def box30597_8_gram7_run0 : Option (Grid 12) := box30597_8_gram7_run0Rows.map Grid.ofRows
private theorem box30597_8_gram7_run0_eq : (box30597_8_gram6_left.bind (run row30597Orientation.signs 6 0x81a5a26585a7a675a751a451)) = box30597_8_gram7_run0 := by decide +kernel

private theorem box30597_8_gram7_run : box30597_8_gram6_left.bind (run row30597Orientation.signs 6 0x81a5a26585a7a675a751a451) = box30597_8_gram7_run0 :=
  box30597_8_gram7_run0_eq

private def box30597_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram7_run0 0 0 1 2 (162607971364717) false).map Grid.toRows)
private def box30597_8_gram7_left : Option (Grid 12) := box30597_8_gram7_leftRows.map Grid.ofRows
private theorem box30597_8_gram7_left_eq : splitChild? row30597Orientation.signs box30597_8_gram7_run0 0 0 1 2 (162607971364717) false = box30597_8_gram7_left := by decide +kernel

private def box30597_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram7_run0 0 0 1 2 (162607971364717) true).map Grid.toRows)
private def box30597_8_gram7_right : Option (Grid 12) := box30597_8_gram7_rightRows.map Grid.ofRows
private theorem box30597_8_gram7_right_eq : splitChild? row30597Orientation.signs box30597_8_gram7_run0 0 0 1 2 (162607971364717) true = box30597_8_gram7_right := by decide +kernel

private def box30597_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram7_left.bind (run row30597Orientation.signs 32 0x754373a243a2a3725372437242a132a1a4713271a45173a0537031707320321053a831a881a7a0835471a0618061a751a370a175a0657152615270526052a3215021))).map Grid.toRows)
private def box30597_8_gram8_run0 : Option (Grid 12) := box30597_8_gram8_run0Rows.map Grid.ofRows
private theorem box30597_8_gram8_run0_eq : (box30597_8_gram7_left.bind (run row30597Orientation.signs 32 0x754373a243a2a3725372437242a132a1a4713271a45173a0537031707320321053a831a881a7a0835471a0618061a751a370a175a0657152615270526052a3215021)) = box30597_8_gram8_run0 := by decide +kernel

private def box30597_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram8_run0.bind (run row30597Orientation.signs 1 0x7543))).map Grid.toRows)
private def box30597_8_gram8_run32 : Option (Grid 12) := box30597_8_gram8_run32Rows.map Grid.ofRows
private theorem box30597_8_gram8_run32_eq : (box30597_8_gram8_run0.bind (run row30597Orientation.signs 1 0x7543)) = box30597_8_gram8_run32 := by decide +kernel

private theorem box30597_8_gram8_run : box30597_8_gram7_left.bind (run row30597Orientation.signs 33 0x754373a243a2a3725372437242a132a1a4713271a45173a0537031707320321053a831a881a7a0835471a0618061a751a370a175a0657152615270526052a3215021) = box30597_8_gram8_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0x754373a243a2a3725372437242a132a1a4713271a45173a0537031707320321053a831a881a7a0835471a0618061a751a370a175a0657152615270526052a3215021 box30597_8_gram8_run0_eq (box30597_8_gram8_run32_eq)

def box30597_8_gram8 : Tree 12 := .close 33 0x754373a243a2a3725372437242a132a1a4713271a45173a0537031707320321053a831a881a7a0835471a0618061a751a370a175a0657152615270526052a3215021
private theorem box30597_8_gram8_checked : box30597_8_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram8_run (by decide +kernel)

private def box30597_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram7_right.bind (run row30597Orientation.signs 32 0xa32132a031a0a3703120321032ba31a7b2767354a083b7a2b34254714371b761a0618061a751a37053703170312081756175b1a2715270526052734242a1a021502153203210))).map Grid.toRows)
private def box30597_8_gram9_run0 : Option (Grid 12) := box30597_8_gram9_run0Rows.map Grid.ofRows
private theorem box30597_8_gram9_run0_eq : (box30597_8_gram7_right.bind (run row30597Orientation.signs 32 0xa32132a031a0a3703120321032ba31a7b2767354a083b7a2b34254714371b761a0618061a751a37053703170312081756175b1a2715270526052734242a1a021502153203210)) = box30597_8_gram9_run0 := by decide +kernel

private def box30597_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram9_run0.bind (run row30597Orientation.signs 3 0xa32132a031a0))).map Grid.toRows)
private def box30597_8_gram9_run32 : Option (Grid 12) := box30597_8_gram9_run32Rows.map Grid.ofRows
private theorem box30597_8_gram9_run32_eq : (box30597_8_gram9_run0.bind (run row30597Orientation.signs 3 0xa32132a031a0)) = box30597_8_gram9_run32 := by decide +kernel

private theorem box30597_8_gram9_run : box30597_8_gram7_right.bind (run row30597Orientation.signs 35 0xa32132a031a0a3703120321032ba31a7b2767354a083b7a2b34254714371b761a0618061a751a37053703170312081756175b1a2715270526052734242a1a021502153203210) = box30597_8_gram9_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0xa32132a031a0a3703120321032ba31a7b2767354a083b7a2b34254714371b761a0618061a751a37053703170312081756175b1a2715270526052734242a1a021502153203210 box30597_8_gram9_run0_eq (box30597_8_gram9_run32_eq)

def box30597_8_gram9 : Tree 12 := .close 35 0xa32132a031a0a3703120321032ba31a7b2767354a083b7a2b34254714371b761a0618061a751a37053703170312081756175b1a2715270526052734242a1a021502153203210
private theorem box30597_8_gram9_checked : box30597_8_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram9_run (by decide +kernel)

def box30597_8_gram7 : Tree 12 := .split 6 0x81a5a26585a7a675a751a451 1 2 (162607971364717) box30597_8_gram8 box30597_8_gram9
private theorem box30597_8_gram7_checked : box30597_8_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram7_run box30597_8_gram7_left_eq box30597_8_gram7_right_eq box30597_8_gram8_checked box30597_8_gram9_checked

private def box30597_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram6_right.bind (run row30597Orientation.signs 1 0xa061))).map Grid.toRows)
private def box30597_8_gram10_run0 : Option (Grid 12) := box30597_8_gram10_run0Rows.map Grid.ofRows
private theorem box30597_8_gram10_run0_eq : (box30597_8_gram6_right.bind (run row30597Orientation.signs 1 0xa061)) = box30597_8_gram10_run0 := by decide +kernel

private theorem box30597_8_gram10_run : box30597_8_gram6_right.bind (run row30597Orientation.signs 1 0xa061) = box30597_8_gram10_run0 :=
  box30597_8_gram10_run0_eq

private def box30597_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram10_run0 0 0 1 2 (162607971364717) false).map Grid.toRows)
private def box30597_8_gram10_left : Option (Grid 12) := box30597_8_gram10_leftRows.map Grid.ofRows
private theorem box30597_8_gram10_left_eq : splitChild? row30597Orientation.signs box30597_8_gram10_run0 0 0 1 2 (162607971364717) false = box30597_8_gram10_left := by decide +kernel

private def box30597_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram10_run0 0 0 1 2 (162607971364717) true).map Grid.toRows)
private def box30597_8_gram10_right : Option (Grid 12) := box30597_8_gram10_rightRows.map Grid.ofRows
private theorem box30597_8_gram10_right_eq : splitChild? row30597Orientation.signs box30597_8_gram10_run0 0 0 1 2 (162607971364717) true = box30597_8_gram10_right := by decide +kernel

private def box30597_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a16370312073a132a1312063ba32bab3716371b761a37031708075a2657354b1a2a061537085a7a67573545471a75153706320531071526152705260525021))).map Grid.toRows)
private def box30597_8_gram11_run0 : Option (Grid 12) := box30597_8_gram11_run0Rows.map Grid.ofRows
private theorem box30597_8_gram11_run0_eq : (box30597_8_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a16370312073a132a1312063ba32bab3716371b761a37031708075a2657354b1a2a061537085a7a67573545471a75153706320531071526152705260525021)) = box30597_8_gram11_run0 := by decide +kernel

private def box30597_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram11_run0.bind (run row30597Orientation.signs 2 0xa0838063))).map Grid.toRows)
private def box30597_8_gram11_run32 : Option (Grid 12) := box30597_8_gram11_run32Rows.map Grid.ofRows
private theorem box30597_8_gram11_run32_eq : (box30597_8_gram11_run0.bind (run row30597Orientation.signs 2 0xa0838063)) = box30597_8_gram11_run32 := by decide +kernel

private theorem box30597_8_gram11_run : box30597_8_gram10_left.bind (run row30597Orientation.signs 34 0xa083806363a16370312073a132a1312063ba32bab3716371b761a37031708075a2657354b1a2a061537085a7a67573545471a75153706320531071526152705260525021) = box30597_8_gram11_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa083806363a16370312073a132a1312063ba32bab3716371b761a37031708075a2657354b1a2a061537085a7a67573545471a75153706320531071526152705260525021 box30597_8_gram11_run0_eq (box30597_8_gram11_run32_eq)

def box30597_8_gram11 : Tree 12 := .close 34 0xa083806363a16370312073a132a1312063ba32bab3716371b761a37031708075a2657354b1a2a061537085a7a67573545471a75153706320531071526152705260525021
private theorem box30597_8_gram11_checked : box30597_8_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram11_run (by decide +kernel)

private def box30597_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram10_right.bind (run row30597Orientation.signs 31 0xa731a7303120321032ba73a8a265b371a061a370317073a8a67570526052b761a0615061a751a3706175b1a2715261527052734242a1a321a02150213210))).map Grid.toRows)
private def box30597_8_gram12_run0 : Option (Grid 12) := box30597_8_gram12_run0Rows.map Grid.ofRows
private theorem box30597_8_gram12_run0_eq : (box30597_8_gram10_right.bind (run row30597Orientation.signs 31 0xa731a7303120321032ba73a8a265b371a061a370317073a8a67570526052b761a0615061a751a3706175b1a2715261527052734242a1a321a02150213210)) = box30597_8_gram12_run0 := by decide +kernel

private theorem box30597_8_gram12_run : box30597_8_gram10_right.bind (run row30597Orientation.signs 31 0xa731a7303120321032ba73a8a265b371a061a370317073a8a67570526052b761a0615061a751a3706175b1a2715261527052734242a1a321a02150213210) = box30597_8_gram12_run0 :=
  box30597_8_gram12_run0_eq

def box30597_8_gram12 : Tree 12 := .close 31 0xa731a7303120321032ba73a8a265b371a061a370317073a8a67570526052b761a0615061a751a3706175b1a2715261527052734242a1a321a02150213210
private theorem box30597_8_gram12_checked : box30597_8_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram12_run (by decide +kernel)

def box30597_8_gram10 : Tree 12 := .split 1 0xa061 1 2 (162607971364717) box30597_8_gram11 box30597_8_gram12
private theorem box30597_8_gram10_checked : box30597_8_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram10_run box30597_8_gram10_left_eq box30597_8_gram10_right_eq box30597_8_gram11_checked box30597_8_gram12_checked

def box30597_8_gram6 : Tree 12 := .split 9 0xa265a451a6755471a7516175715231203210 1 10 (80144979715259) box30597_8_gram7 box30597_8_gram10
private theorem box30597_8_gram6_checked : box30597_8_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram6_run box30597_8_gram6_left_eq box30597_8_gram6_right_eq box30597_8_gram7_checked box30597_8_gram10_checked

def box30597_8_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (150649936201548) box30597_8_gram5 box30597_8_gram6
private theorem box30597_8_gram4_checked : box30597_8_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram4_run box30597_8_gram4_left_eq box30597_8_gram4_right_eq box30597_8_gram5_checked box30597_8_gram6_checked

private theorem box30597_8_gram13_run : box30597_8_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram3_right

private def box30597_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram3_right 0 0 1 2 (146691569992732) false).map Grid.toRows)
private def box30597_8_gram13_left : Option (Grid 12) := box30597_8_gram13_leftRows.map Grid.ofRows
private theorem box30597_8_gram13_left_eq : splitChild? row30597Orientation.signs box30597_8_gram3_right 0 0 1 2 (146691569992732) false = box30597_8_gram13_left := by decide +kernel

private def box30597_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram3_right 0 0 1 2 (146691569992732) true).map Grid.toRows)
private def box30597_8_gram13_right : Option (Grid 12) := box30597_8_gram13_rightRows.map Grid.ofRows
private theorem box30597_8_gram13_right_eq : splitChild? row30597Orientation.signs box30597_8_gram3_right 0 0 1 2 (146691569992732) true = box30597_8_gram13_right := by decide +kernel

private def box30597_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram13_left.bind (run row30597Orientation.signs 7 0x427564525471b062715260525021))).map Grid.toRows)
private def box30597_8_gram14_run0 : Option (Grid 12) := box30597_8_gram14_run0Rows.map Grid.ofRows
private theorem box30597_8_gram14_run0_eq : (box30597_8_gram13_left.bind (run row30597Orientation.signs 7 0x427564525471b062715260525021)) = box30597_8_gram14_run0 := by decide +kernel

private theorem box30597_8_gram14_run : box30597_8_gram13_left.bind (run row30597Orientation.signs 7 0x427564525471b062715260525021) = box30597_8_gram14_run0 :=
  box30597_8_gram14_run0_eq

private def box30597_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram14_run0 0 0 1 10 (116421501596873) false).map Grid.toRows)
private def box30597_8_gram14_left : Option (Grid 12) := box30597_8_gram14_leftRows.map Grid.ofRows
private theorem box30597_8_gram14_left_eq : splitChild? row30597Orientation.signs box30597_8_gram14_run0 0 0 1 10 (116421501596873) false = box30597_8_gram14_left := by decide +kernel

private def box30597_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram14_run0 0 0 1 10 (116421501596873) true).map Grid.toRows)
private def box30597_8_gram14_right : Option (Grid 12) := box30597_8_gram14_rightRows.map Grid.ofRows
private theorem box30597_8_gram14_right_eq : splitChild? row30597Orientation.signs box30597_8_gram14_run0 0 0 1 10 (116421501596873) true = box30597_8_gram14_right := by decide +kernel

private def box30597_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621))).map Grid.toRows)
private def box30597_8_gram15_run0 : Option (Grid 12) := box30597_8_gram15_run0Rows.map Grid.ofRows
private theorem box30597_8_gram15_run0_eq : (box30597_8_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621)) = box30597_8_gram15_run0 := by decide +kernel

private theorem box30597_8_gram15_run : box30597_8_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621) = box30597_8_gram15_run0 :=
  box30597_8_gram15_run0_eq

private def box30597_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram15_run0 0 0 1 2 (132754351725154) false).map Grid.toRows)
private def box30597_8_gram15_left : Option (Grid 12) := box30597_8_gram15_leftRows.map Grid.ofRows
private theorem box30597_8_gram15_left_eq : splitChild? row30597Orientation.signs box30597_8_gram15_run0 0 0 1 2 (132754351725154) false = box30597_8_gram15_left := by decide +kernel

private def box30597_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram15_run0 0 0 1 2 (132754351725154) true).map Grid.toRows)
private def box30597_8_gram15_right : Option (Grid 12) := box30597_8_gram15_rightRows.map Grid.ofRows
private theorem box30597_8_gram15_right_eq : splitChild? row30597Orientation.signs box30597_8_gram15_run0 0 0 1 2 (132754351725154) true = box30597_8_gram15_right := by decide +kernel

private def box30597_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram15_left.bind (run row30597Orientation.signs 26 0xa0b6b094b4a2b061904191b74076a6756475427597b4b4a2b1a2a4715471b761a061a751a265b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_8_gram16_run0 : Option (Grid 12) := box30597_8_gram16_run0Rows.map Grid.ofRows
private theorem box30597_8_gram16_run0_eq : (box30597_8_gram15_left.bind (run row30597Orientation.signs 26 0xa0b6b094b4a2b061904191b74076a6756475427597b4b4a2b1a2a4715471b761a061a751a265b1a27152615270526052a6215021)) = box30597_8_gram16_run0 := by decide +kernel

private theorem box30597_8_gram16_run : box30597_8_gram15_left.bind (run row30597Orientation.signs 26 0xa0b6b094b4a2b061904191b74076a6756475427597b4b4a2b1a2a4715471b761a061a751a265b1a27152615270526052a6215021) = box30597_8_gram16_run0 :=
  box30597_8_gram16_run0_eq

def box30597_8_gram16 : Tree 12 := .close 26 0xa0b6b094b4a2b061904191b74076a6756475427597b4b4a2b1a2a4715471b761a061a751a265b1a27152615270526052a6215021
private theorem box30597_8_gram16_checked : box30597_8_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram16_run (by decide +kernel)

private def box30597_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram15_right.bind (run row30597Orientation.signs 32 0xb094b4a2b0a2a0619041a6b0a410b210421040b9a0b6b093b342904143b991b7a26591749764b4a2b32131204076a67564754275a47154714071b761b061a75132704075b1a27152615270526052a05150213210))).map Grid.toRows)
private def box30597_8_gram17_run0 : Option (Grid 12) := box30597_8_gram17_run0Rows.map Grid.ofRows
private theorem box30597_8_gram17_run0_eq : (box30597_8_gram15_right.bind (run row30597Orientation.signs 32 0xb094b4a2b0a2a0619041a6b0a410b210421040b9a0b6b093b342904143b991b7a26591749764b4a2b32131204076a67564754275a47154714071b761b061a75132704075b1a27152615270526052a05150213210)) = box30597_8_gram17_run0 := by decide +kernel

private def box30597_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram17_run0.bind (run row30597Orientation.signs 10 0xb094b4a2b0a2a0619041a6b0a410b210421040b9))).map Grid.toRows)
private def box30597_8_gram17_run32 : Option (Grid 12) := box30597_8_gram17_run32Rows.map Grid.ofRows
private theorem box30597_8_gram17_run32_eq : (box30597_8_gram17_run0.bind (run row30597Orientation.signs 10 0xb094b4a2b0a2a0619041a6b0a410b210421040b9)) = box30597_8_gram17_run32 := by decide +kernel

private theorem box30597_8_gram17_run : box30597_8_gram15_right.bind (run row30597Orientation.signs 42 0xb094b4a2b0a2a0619041a6b0a410b210421040b9a0b6b093b342904143b991b7a26591749764b4a2b32131204076a67564754275a47154714071b761b061a75132704075b1a27152615270526052a05150213210) = box30597_8_gram17_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0xb094b4a2b0a2a0619041a6b0a410b210421040b9a0b6b093b342904143b991b7a26591749764b4a2b32131204076a67564754275a47154714071b761b061a75132704075b1a27152615270526052a05150213210 box30597_8_gram17_run0_eq (box30597_8_gram17_run32_eq)

def box30597_8_gram17 : Tree 12 := .close 42 0xb094b4a2b0a2a0619041a6b0a410b210421040b9a0b6b093b342904143b991b7a26591749764b4a2b32131204076a67564754275a47154714071b761b061a75132704075b1a27152615270526052a05150213210
private theorem box30597_8_gram17_checked : box30597_8_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram17_run (by decide +kernel)

def box30597_8_gram15 : Tree 12 := .split 5 0xa265a675a751a451a621 1 2 (132754351725154) box30597_8_gram16 box30597_8_gram17
private theorem box30597_8_gram15_checked : box30597_8_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram15_run box30597_8_gram15_left_eq box30597_8_gram15_right_eq box30597_8_gram16_checked box30597_8_gram17_checked

private theorem box30597_8_gram18_run : box30597_8_gram14_right.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram14_right :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram14_right

private def box30597_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram14_right 0 0 1 2 (132754351725154) false).map Grid.toRows)
private def box30597_8_gram18_left : Option (Grid 12) := box30597_8_gram18_leftRows.map Grid.ofRows
private theorem box30597_8_gram18_left_eq : splitChild? row30597Orientation.signs box30597_8_gram14_right 0 0 1 2 (132754351725154) false = box30597_8_gram18_left := by decide +kernel

private def box30597_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram14_right 0 0 1 2 (132754351725154) true).map Grid.toRows)
private def box30597_8_gram18_right : Option (Grid 12) := box30597_8_gram18_rightRows.map Grid.ofRows
private theorem box30597_8_gram18_right_eq : splitChild? row30597Orientation.signs box30597_8_gram14_right 0 0 1 2 (132754351725154) true = box30597_8_gram18_right := by decide +kernel

private def box30597_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram18_left.bind (run row30597Orientation.signs 30 0x97b1b791b761b160914040b9b093b4a2904191b79764b761b061b321312040766475b1a2a47154713270a475a765a2657152615270526052a6215021))).map Grid.toRows)
private def box30597_8_gram19_run0 : Option (Grid 12) := box30597_8_gram19_run0Rows.map Grid.ofRows
private theorem box30597_8_gram19_run0_eq : (box30597_8_gram18_left.bind (run row30597Orientation.signs 30 0x97b1b791b761b160914040b9b093b4a2904191b79764b761b061b321312040766475b1a2a47154713270a475a765a2657152615270526052a6215021)) = box30597_8_gram19_run0 := by decide +kernel

private theorem box30597_8_gram19_run : box30597_8_gram18_left.bind (run row30597Orientation.signs 30 0x97b1b791b761b160914040b9b093b4a2904191b79764b761b061b321312040766475b1a2a47154713270a475a765a2657152615270526052a6215021) = box30597_8_gram19_run0 :=
  box30597_8_gram19_run0_eq

def box30597_8_gram19 : Tree 12 := .close 30 0x97b1b791b761b160914040b9b093b4a2904191b79764b761b061b321312040766475b1a2a47154713270a475a765a2657152615270526052a6215021
private theorem box30597_8_gram19_checked : box30597_8_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram19_run (by decide +kernel)

private def box30597_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram18_right.bind (run row30597Orientation.signs 32 0xb093b371b761b061b16073a8b093b3719041a370317073a891b79764a37031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a05150213120))).map Grid.toRows)
private def box30597_8_gram20_run0 : Option (Grid 12) := box30597_8_gram20_run0Rows.map Grid.ofRows
private theorem box30597_8_gram20_run0_eq : (box30597_8_gram18_right.bind (run row30597Orientation.signs 32 0xb093b371b761b061b16073a8b093b3719041a370317073a891b79764a37031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a05150213120)) = box30597_8_gram20_run0 := by decide +kernel

private def box30597_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram20_run0.bind (run row30597Orientation.signs 4 0xb093b371b761b061))).map Grid.toRows)
private def box30597_8_gram20_run32 : Option (Grid 12) := box30597_8_gram20_run32Rows.map Grid.ofRows
private theorem box30597_8_gram20_run32_eq : (box30597_8_gram20_run0.bind (run row30597Orientation.signs 4 0xb093b371b761b061)) = box30597_8_gram20_run32 := by decide +kernel

private theorem box30597_8_gram20_run : box30597_8_gram18_right.bind (run row30597Orientation.signs 36 0xb093b371b761b061b16073a8b093b3719041a370317073a891b79764a37031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a05150213120) = box30597_8_gram20_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xb093b371b761b061b16073a8b093b3719041a370317073a891b79764a37031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a05150213120 box30597_8_gram20_run0_eq (box30597_8_gram20_run32_eq)

def box30597_8_gram20 : Tree 12 := .close 36 0xb093b371b761b061b16073a8b093b3719041a370317073a891b79764a37031206475735454714071b761b061a7515370327053104075b1a27152615270526052a251a05150213120
private theorem box30597_8_gram20_checked : box30597_8_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram20_run (by decide +kernel)

def box30597_8_gram18 : Tree 12 := .split 0 0x0 1 2 (132754351725154) box30597_8_gram19 box30597_8_gram20
private theorem box30597_8_gram18_checked : box30597_8_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram18_run box30597_8_gram18_left_eq box30597_8_gram18_right_eq box30597_8_gram19_checked box30597_8_gram20_checked

def box30597_8_gram14 : Tree 12 := .split 7 0x427564525471b062715260525021 1 10 (116421501596873) box30597_8_gram15 box30597_8_gram18
private theorem box30597_8_gram14_checked : box30597_8_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram14_run box30597_8_gram14_left_eq box30597_8_gram14_right_eq box30597_8_gram15_checked box30597_8_gram18_checked

private def box30597_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram13_right.bind (run row30597Orientation.signs 7 0x3210b06271526052502131203210))).map Grid.toRows)
private def box30597_8_gram21_run0 : Option (Grid 12) := box30597_8_gram21_run0Rows.map Grid.ofRows
private theorem box30597_8_gram21_run0_eq : (box30597_8_gram13_right.bind (run row30597Orientation.signs 7 0x3210b06271526052502131203210)) = box30597_8_gram21_run0 := by decide +kernel

private theorem box30597_8_gram21_run : box30597_8_gram13_right.bind (run row30597Orientation.signs 7 0x3210b06271526052502131203210) = box30597_8_gram21_run0 :=
  box30597_8_gram21_run0_eq

private def box30597_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram21_run0 0 0 1 10 (116421501596873) false).map Grid.toRows)
private def box30597_8_gram21_left : Option (Grid 12) := box30597_8_gram21_leftRows.map Grid.ofRows
private theorem box30597_8_gram21_left_eq : splitChild? row30597Orientation.signs box30597_8_gram21_run0 0 0 1 10 (116421501596873) false = box30597_8_gram21_left := by decide +kernel

private def box30597_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram21_run0 0 0 1 10 (116421501596873) true).map Grid.toRows)
private def box30597_8_gram21_right : Option (Grid 12) := box30597_8_gram21_rightRows.map Grid.ofRows
private theorem box30597_8_gram21_right_eq : splitChild? row30597Orientation.signs box30597_8_gram21_run0 0 0 1 10 (116421501596873) true = box30597_8_gram21_right := by decide +kernel

private theorem box30597_8_gram22_run : box30597_8_gram21_left.bind (run row30597Orientation.signs 0 0x0) = box30597_8_gram21_left :=
  run_from_zero row30597Orientation.signs 0 box30597_8_gram21_left

private def box30597_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram21_left 0 0 1 2 (160628788260309) false).map Grid.toRows)
private def box30597_8_gram22_left : Option (Grid 12) := box30597_8_gram22_leftRows.map Grid.ofRows
private theorem box30597_8_gram22_left_eq : splitChild? row30597Orientation.signs box30597_8_gram21_left 0 0 1 2 (160628788260309) false = box30597_8_gram22_left := by decide +kernel

private def box30597_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram21_left 0 0 1 2 (160628788260309) true).map Grid.toRows)
private def box30597_8_gram22_right : Option (Grid 12) := box30597_8_gram22_rightRows.map Grid.ofRows
private theorem box30597_8_gram22_right_eq : splitChild? row30597Orientation.signs box30597_8_gram21_left 0 0 1 2 (160628788260309) true = box30597_8_gram22_right := by decide +kernel

private def box30597_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram22_left.bind (run row30597Orientation.signs 32 0xa0b6b093a073904373b1b371312032ba43b973a8b371b761a370317073a8a37073a8a265b4a2a471a061a4514051a370a67573545471a751a651537073205310b1a27152615270526052a251a051a3215021))).map Grid.toRows)
private def box30597_8_gram23_run0 : Option (Grid 12) := box30597_8_gram23_run0Rows.map Grid.ofRows
private theorem box30597_8_gram23_run0_eq : (box30597_8_gram22_left.bind (run row30597Orientation.signs 32 0xa0b6b093a073904373b1b371312032ba43b973a8b371b761a370317073a8a37073a8a265b4a2a471a061a4514051a370a67573545471a751a651537073205310b1a27152615270526052a251a051a3215021)) = box30597_8_gram23_run0 := by decide +kernel

private def box30597_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram23_run0.bind (run row30597Orientation.signs 9 0xa0b6b093a073904373b1b371312032ba43b9))).map Grid.toRows)
private def box30597_8_gram23_run32 : Option (Grid 12) := box30597_8_gram23_run32Rows.map Grid.ofRows
private theorem box30597_8_gram23_run32_eq : (box30597_8_gram23_run0.bind (run row30597Orientation.signs 9 0xa0b6b093a073904373b1b371312032ba43b9)) = box30597_8_gram23_run32 := by decide +kernel

private theorem box30597_8_gram23_run : box30597_8_gram22_left.bind (run row30597Orientation.signs 41 0xa0b6b093a073904373b1b371312032ba43b973a8b371b761a370317073a8a37073a8a265b4a2a471a061a4514051a370a67573545471a751a651537073205310b1a27152615270526052a251a051a3215021) = box30597_8_gram23_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xa0b6b093a073904373b1b371312032ba43b973a8b371b761a370317073a8a37073a8a265b4a2a471a061a4514051a370a67573545471a751a651537073205310b1a27152615270526052a251a051a3215021 box30597_8_gram23_run0_eq (box30597_8_gram23_run32_eq)

def box30597_8_gram23 : Tree 12 := .close 41 0xa0b6b093a073904373b1b371312032ba43b973a8b371b761a370317073a8a37073a8a265b4a2a471a061a4514051a370a67573545471a751a651537073205310b1a27152615270526052a251a051a3215021
private theorem box30597_8_gram23_checked : box30597_8_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram23_run (by decide +kernel)

private def box30597_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram22_right.bind (run row30597Orientation.signs 32 0xa0b6b083b871b371317073a881a781758075a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120))).map Grid.toRows)
private def box30597_8_gram24_run0 : Option (Grid 12) := box30597_8_gram24_run0Rows.map Grid.ofRows
private theorem box30597_8_gram24_run0_eq : (box30597_8_gram22_right.bind (run row30597Orientation.signs 32 0xa0b6b083b871b371317073a881a781758075a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120)) = box30597_8_gram24_run0 := by decide +kernel

private def box30597_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram24_run0.bind (run row30597Orientation.signs 1 0xa0b6))).map Grid.toRows)
private def box30597_8_gram24_run32 : Option (Grid 12) := box30597_8_gram24_run32Rows.map Grid.ofRows
private theorem box30597_8_gram24_run32_eq : (box30597_8_gram24_run0.bind (run row30597Orientation.signs 1 0xa0b6)) = box30597_8_gram24_run32 := by decide +kernel

private theorem box30597_8_gram24_run : box30597_8_gram22_right.bind (run row30597Orientation.signs 33 0xa0b6b083b871b371317073a881a781758075a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120) = box30597_8_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xa0b6b083b871b371317073a881a781758075a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120 box30597_8_gram24_run0_eq (box30597_8_gram24_run32_eq)

def box30597_8_gram24 : Tree 12 := .close 33 0xa0b6b083b871b371317073a881a781758075a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120
private theorem box30597_8_gram24_checked : box30597_8_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram24_run (by decide +kernel)

def box30597_8_gram22 : Tree 12 := .split 0 0x0 1 2 (160628788260309) box30597_8_gram23 box30597_8_gram24
private theorem box30597_8_gram22_checked : box30597_8_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram22_run box30597_8_gram22_left_eq box30597_8_gram22_right_eq box30597_8_gram23_checked box30597_8_gram24_checked

private def box30597_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram21_right.bind (run row30597Orientation.signs 2 0xa675a751))).map Grid.toRows)
private def box30597_8_gram25_run0 : Option (Grid 12) := box30597_8_gram25_run0Rows.map Grid.ofRows
private theorem box30597_8_gram25_run0_eq : (box30597_8_gram21_right.bind (run row30597Orientation.signs 2 0xa675a751)) = box30597_8_gram25_run0 := by decide +kernel

private theorem box30597_8_gram25_run : box30597_8_gram21_right.bind (run row30597Orientation.signs 2 0xa675a751) = box30597_8_gram25_run0 :=
  box30597_8_gram25_run0_eq

private def box30597_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram25_run0 0 0 1 2 (160628788260309) false).map Grid.toRows)
private def box30597_8_gram25_left : Option (Grid 12) := box30597_8_gram25_leftRows.map Grid.ofRows
private theorem box30597_8_gram25_left_eq : splitChild? row30597Orientation.signs box30597_8_gram25_run0 0 0 1 2 (160628788260309) false = box30597_8_gram25_left := by decide +kernel

private def box30597_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_8_gram25_run0 0 0 1 2 (160628788260309) true).map Grid.toRows)
private def box30597_8_gram25_right : Option (Grid 12) := box30597_8_gram25_rightRows.map Grid.ofRows
private theorem box30597_8_gram25_right_eq : splitChild? row30597Orientation.signs box30597_8_gram25_run0 0 0 1 2 (160628788260309) true = box30597_8_gram25_right := by decide +kernel

private def box30597_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram25_left.bind (run row30597Orientation.signs 32 0x51a0a0b6b083b871b3718061317073a881a78175a37085a7a67573545471b761b061a061a751a651537073205310b1a27152615270526052a251a051a3215021))).map Grid.toRows)
private def box30597_8_gram26_run0 : Option (Grid 12) := box30597_8_gram26_run0Rows.map Grid.ofRows
private theorem box30597_8_gram26_run0_eq : (box30597_8_gram25_left.bind (run row30597Orientation.signs 32 0x51a0a0b6b083b871b3718061317073a881a78175a37085a7a67573545471b761b061a061a751a651537073205310b1a27152615270526052a251a051a3215021)) = box30597_8_gram26_run0 := by decide +kernel

private theorem box30597_8_gram26_run : box30597_8_gram25_left.bind (run row30597Orientation.signs 32 0x51a0a0b6b083b871b3718061317073a881a78175a37085a7a67573545471b761b061a061a751a651537073205310b1a27152615270526052a251a051a3215021) = box30597_8_gram26_run0 :=
  box30597_8_gram26_run0_eq

def box30597_8_gram26 : Tree 12 := .close 32 0x51a0a0b6b083b871b3718061317073a881a78175a37085a7a67573545471b761b061a061a751a651537073205310b1a27152615270526052a251a051a3215021
private theorem box30597_8_gram26_checked : box30597_8_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box30597_8_gram26_run (by decide +kernel)

private def box30597_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_8_gram25_right.bind (run row30597Orientation.signs 32 0x806363b1b37163718061317073b17381867131706320312081a781757354537085a77354705260525471b7615061a751537053206175b1a271527052a2515021))).map Grid.toRows)
private def box30597_8_gram27_run0 : Option (Grid 12) := box30597_8_gram27_run0Rows.map Grid.ofRows
private theorem box30597_8_gram27_run0_eq : (box30597_8_gram25_right.bind (run row30597Orientation.signs 32 0x806363b1b37163718061317073b17381867131706320312081a781757354537085a77354705260525471b7615061a751537053206175b1a271527052a2515021)) = box30597_8_gram27_run0 := by decide +kernel

private theorem box30597_8_gram27_run : box30597_8_gram25_right.bind (run row30597Orientation.signs 32 0x806363b1b37163718061317073b17381867131706320312081a781757354537085a77354705260525471b7615061a751537053206175b1a271527052a2515021) = box30597_8_gram27_run0 :=
  box30597_8_gram27_run0_eq

def box30597_8_gram27 : Tree 12 := .close 32 0x806363b1b37163718061317073b17381867131706320312081a781757354537085a77354705260525471b7615061a751537053206175b1a271527052a2515021
private theorem box30597_8_gram27_checked : box30597_8_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box30597_8_gram27_run (by decide +kernel)

def box30597_8_gram25 : Tree 12 := .split 2 0xa675a751 1 2 (160628788260309) box30597_8_gram26 box30597_8_gram27
private theorem box30597_8_gram25_checked : box30597_8_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram25_run box30597_8_gram25_left_eq box30597_8_gram25_right_eq box30597_8_gram26_checked box30597_8_gram27_checked

def box30597_8_gram21 : Tree 12 := .split 7 0x3210b06271526052502131203210 1 10 (116421501596873) box30597_8_gram22 box30597_8_gram25
private theorem box30597_8_gram21_checked : box30597_8_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram21_run box30597_8_gram21_left_eq box30597_8_gram21_right_eq box30597_8_gram22_checked box30597_8_gram25_checked

def box30597_8_gram13 : Tree 12 := .split 0 0x0 1 2 (146691569992732) box30597_8_gram14 box30597_8_gram21
private theorem box30597_8_gram13_checked : box30597_8_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram13_run box30597_8_gram13_left_eq box30597_8_gram13_right_eq box30597_8_gram14_checked box30597_8_gram21_checked

def box30597_8_gram3 : Tree 12 := .split 1 0x3210 1 10 (98283240656066) box30597_8_gram4 box30597_8_gram13
private theorem box30597_8_gram3_checked : box30597_8_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_8_gram3_run box30597_8_gram3_left_eq box30597_8_gram3_right_eq box30597_8_gram4_checked box30597_8_gram13_checked

def box30597_8_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (118817133457577) box30597_8_gram2 box30597_8_gram3
theorem box30597_8_gram1_checked : box30597_8_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_8_gram1_run box30597_8_gram1_left_eq box30597_8_gram1_right_eq box30597_8_gram2_checked box30597_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
