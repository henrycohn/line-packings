module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09.Bounds

/-! # Gram checks for row 30597 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
private def box30597_9_gram1_run0 : Option (Grid 12) := box30597_9_gram1_run0Rows.map Grid.ofRows
private theorem box30597_9_gram1_run0_eq : (box30597_9_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_9_gram1_run0 := by decide +kernel

private theorem box30597_9_gram1_run : box30597_9_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_9_gram1_run0 :=
  box30597_9_gram1_run0_eq

private def box30597_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram1_run0 0 0 1 2 (118195597909800) false).map Grid.toRows)
private def box30597_9_gram1_left : Option (Grid 12) := box30597_9_gram1_leftRows.map Grid.ofRows
private theorem box30597_9_gram1_left_eq : splitChild? row30597Orientation.signs box30597_9_gram1_run0 0 0 1 2 (118195597909800) false = box30597_9_gram1_left := by decide +kernel

private def box30597_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram1_run0 0 0 1 2 (118195597909800) true).map Grid.toRows)
private def box30597_9_gram1_right : Option (Grid 12) := box30597_9_gram1_rightRows.map Grid.ofRows
private theorem box30597_9_gram1_right_eq : splitChild? row30597Orientation.signs box30597_9_gram1_run0 0 0 1 2 (118195597909800) true = box30597_9_gram1_right := by decide +kernel

private def box30597_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram1_left.bind (run row30597Orientation.signs 32 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471b761a75190415021402191b7647542752175b76597b496b4b094917497647154b5a2b4a2b1a271525471b761a4214021b57664754275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b7a2b1a270525471b761a6215021a475b0626452715254712175a765a265b1a27152a621))).map Grid.toRows)
private def box30597_9_gram2_run0 : Option (Grid 12) := box30597_9_gram2_run0Rows.map Grid.ofRows
private theorem box30597_9_gram2_run0_eq : (box30597_9_gram1_left.bind (run row30597Orientation.signs 32 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471b761a75190415021402191b7647542752175b76597b496b4b094917497647154b5a2b4a2b1a271525471b761a4214021b57664754275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b7a2b1a270525471b761a6215021a475b0626452715254712175a765a265b1a27152a621)) = box30597_9_gram2_run0 := by decide +kernel

private def box30597_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram2_run0.bind (run row30597Orientation.signs 32 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471b761a75190415021402191b7647542752175b76597b496b4b094917497647154b5a2b4a2b1a271525471b761a4214021b57664754275a1752175b765a2657154))).map Grid.toRows)
private def box30597_9_gram2_run32 : Option (Grid 12) := box30597_9_gram2_run32Rows.map Grid.ofRows
private theorem box30597_9_gram2_run32_eq : (box30597_9_gram2_run0.bind (run row30597Orientation.signs 32 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471b761a75190415021402191b7647542752175b76597b496b4b094917497647154b5a2b4a2b1a271525471b761a4214021b57664754275a1752175b765a2657154)) = box30597_9_gram2_run32 := by decide +kernel

private def box30597_9_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram2_run32.bind (run row30597Orientation.signs 22 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471))).map Grid.toRows)
private def box30597_9_gram2_run64 : Option (Grid 12) := box30597_9_gram2_run64Rows.map Grid.ofRows
private theorem box30597_9_gram2_run64_eq : (box30597_9_gram2_run32.bind (run row30597Orientation.signs 22 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471)) = box30597_9_gram2_run64 := by decide +kernel

private theorem box30597_9_gram2_run : box30597_9_gram1_left.bind (run row30597Orientation.signs 86 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471b761a75190415021402191b7647542752175b76597b496b4b094917497647154b5a2b4a2b1a271525471b761a4214021b57664754275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b7a2b1a270525471b761a6215021a475b0626452715254712175a765a265b1a27152a621) = box30597_9_gram2_run64 :=
  run_from_eq row30597Orientation.signs 32 54 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471b761a75190415021402191b7647542752175b76597b496b4b094917497647154b5a2b4a2b1a271525471b761a4214021b57664754275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b7a2b1a270525471b761a6215021a475b0626452715254712175a765a265b1a27152a621 box30597_9_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 22 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471b761a75190415021402191b7647542752175b76597b496b4b094917497647154b5a2b4a2b1a271525471b761a4214021b57664754275a1752175b765a2657154 box30597_9_gram2_run32_eq (box30597_9_gram2_run64_eq))

def box30597_9_gram2 : Tree 12 := .close 86 0xa0b6b094b4a26052a051405190415041a421502140b991b7b076a6754275a175217597647154705260525471b761a75190415021402191b7647542752175b76597b496b4b094917497647154b5a2b4a2b1a271525471b761a4214021b57664754275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b7a2b1a270525471b761a6215021a475b0626452715254712175a765a265b1a27152a621
private theorem box30597_9_gram2_checked : box30597_9_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram2_run (by decide +kernel)

private def box30597_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram1_right.bind (run row30597Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box30597_9_gram3_run0 : Option (Grid 12) := box30597_9_gram3_run0Rows.map Grid.ofRows
private theorem box30597_9_gram3_run0_eq : (box30597_9_gram1_right.bind (run row30597Orientation.signs 2 0x31203210)) = box30597_9_gram3_run0 := by decide +kernel

private theorem box30597_9_gram3_run : box30597_9_gram1_right.bind (run row30597Orientation.signs 2 0x31203210) = box30597_9_gram3_run0 :=
  box30597_9_gram3_run0_eq

private def box30597_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram3_run0 0 0 1 10 (100838495958529) false).map Grid.toRows)
private def box30597_9_gram3_left : Option (Grid 12) := box30597_9_gram3_leftRows.map Grid.ofRows
private theorem box30597_9_gram3_left_eq : splitChild? row30597Orientation.signs box30597_9_gram3_run0 0 0 1 10 (100838495958529) false = box30597_9_gram3_left := by decide +kernel

private def box30597_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram3_run0 0 0 1 10 (100838495958529) true).map Grid.toRows)
private def box30597_9_gram3_right : Option (Grid 12) := box30597_9_gram3_rightRows.map Grid.ofRows
private theorem box30597_9_gram3_right_eq : splitChild? row30597Orientation.signs box30597_9_gram3_run0 0 0 1 10 (100838495958529) true = box30597_9_gram3_right := by decide +kernel

private def box30597_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_9_gram4_run0 : Option (Grid 12) := box30597_9_gram4_run0Rows.map Grid.ofRows
private theorem box30597_9_gram4_run0_eq : (box30597_9_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_9_gram4_run0 := by decide +kernel

private theorem box30597_9_gram4_run : box30597_9_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_9_gram4_run0 :=
  box30597_9_gram4_run0_eq

private def box30597_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram4_run0 0 0 1 2 (150196190651949) false).map Grid.toRows)
private def box30597_9_gram4_left : Option (Grid 12) := box30597_9_gram4_leftRows.map Grid.ofRows
private theorem box30597_9_gram4_left_eq : splitChild? row30597Orientation.signs box30597_9_gram4_run0 0 0 1 2 (150196190651949) false = box30597_9_gram4_left := by decide +kernel

private def box30597_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram4_run0 0 0 1 2 (150196190651949) true).map Grid.toRows)
private def box30597_9_gram4_right : Option (Grid 12) := box30597_9_gram4_rightRows.map Grid.ofRows
private theorem box30597_9_gram4_right_eq : splitChild? row30597Orientation.signs box30597_9_gram4_run0 0 0 1 2 (150196190651949) true = box30597_9_gram4_right := by decide +kernel

private def box30597_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram4_left.bind (run row30597Orientation.signs 32 0xa1b6617571a4b194a4b2b492921092ba91b790759754957195b791b7975495b792749754b761a94195b791b7b1949754b76195ba91b7b194a94191b7917497b4b761b765b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021))).map Grid.toRows)
private def box30597_9_gram5_run0 : Option (Grid 12) := box30597_9_gram5_run0Rows.map Grid.ofRows
private theorem box30597_9_gram5_run0_eq : (box30597_9_gram4_left.bind (run row30597Orientation.signs 32 0xa1b6617571a4b194a4b2b492921092ba91b790759754957195b791b7975495b792749754b761a94195b791b7b1949754b76195ba91b7b194a94191b7917497b4b761b765b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021)) = box30597_9_gram5_run0 := by decide +kernel

private def box30597_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram5_run0.bind (run row30597Orientation.signs 19 0xa1b6617571a4b194a4b2b492921092ba91b790759754957195b791b7975495b792749754b761))).map Grid.toRows)
private def box30597_9_gram5_run32 : Option (Grid 12) := box30597_9_gram5_run32Rows.map Grid.ofRows
private theorem box30597_9_gram5_run32_eq : (box30597_9_gram5_run0.bind (run row30597Orientation.signs 19 0xa1b6617571a4b194a4b2b492921092ba91b790759754957195b791b7975495b792749754b761)) = box30597_9_gram5_run32 := by decide +kernel

private theorem box30597_9_gram5_run : box30597_9_gram4_left.bind (run row30597Orientation.signs 51 0xa1b6617571a4b194a4b2b492921092ba91b790759754957195b791b7975495b792749754b761a94195b791b7b1949754b76195ba91b7b194a94191b7917497b4b761b765b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021) = box30597_9_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 19 0xa1b6617571a4b194a4b2b492921092ba91b790759754957195b791b7975495b792749754b761a94195b791b7b1949754b76195ba91b7b194a94191b7917497b4b761b765b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021 box30597_9_gram5_run0_eq (box30597_9_gram5_run32_eq)

def box30597_9_gram5 : Tree 12 := .close 51 0xa1b6617571a4b194a4b2b492921092ba91b790759754957195b791b7975495b792749754b761a94195b791b7b1949754b76195ba91b7b194a94191b7917497b4b761b765b5a2b4a2b1a2a265a4719541b5a6a675a47542755471a751a1757152615270525021
private theorem box30597_9_gram5_checked : box30597_9_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram5_run (by decide +kernel)

private def box30597_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram4_right.bind (run row30597Orientation.signs 10 0xa265a451a6755471a75132106175b06271523120))).map Grid.toRows)
private def box30597_9_gram6_run0 : Option (Grid 12) := box30597_9_gram6_run0Rows.map Grid.ofRows
private theorem box30597_9_gram6_run0_eq : (box30597_9_gram4_right.bind (run row30597Orientation.signs 10 0xa265a451a6755471a75132106175b06271523120)) = box30597_9_gram6_run0 := by decide +kernel

private theorem box30597_9_gram6_run : box30597_9_gram4_right.bind (run row30597Orientation.signs 10 0xa265a451a6755471a75132106175b06271523120) = box30597_9_gram6_run0 :=
  box30597_9_gram6_run0_eq

private def box30597_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram6_run0 0 0 1 10 (83064538250310) false).map Grid.toRows)
private def box30597_9_gram6_left : Option (Grid 12) := box30597_9_gram6_leftRows.map Grid.ofRows
private theorem box30597_9_gram6_left_eq : splitChild? row30597Orientation.signs box30597_9_gram6_run0 0 0 1 10 (83064538250310) false = box30597_9_gram6_left := by decide +kernel

private def box30597_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram6_run0 0 0 1 10 (83064538250310) true).map Grid.toRows)
private def box30597_9_gram6_right : Option (Grid 12) := box30597_9_gram6_rightRows.map Grid.ofRows
private theorem box30597_9_gram6_right_eq : splitChild? row30597Orientation.signs box30597_9_gram6_run0 0 0 1 10 (83064538250310) true = box30597_9_gram6_right := by decide +kernel

private def box30597_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram6_left.bind (run row30597Orientation.signs 8 0x531081a5a265a45185a7a6755061a751))).map Grid.toRows)
private def box30597_9_gram7_run0 : Option (Grid 12) := box30597_9_gram7_run0Rows.map Grid.ofRows
private theorem box30597_9_gram7_run0_eq : (box30597_9_gram6_left.bind (run row30597Orientation.signs 8 0x531081a5a265a45185a7a6755061a751)) = box30597_9_gram7_run0 := by decide +kernel

private theorem box30597_9_gram7_run : box30597_9_gram6_left.bind (run row30597Orientation.signs 8 0x531081a5a265a45185a7a6755061a751) = box30597_9_gram7_run0 :=
  box30597_9_gram7_run0_eq

private def box30597_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram7_run0 0 0 1 2 (161796583857913) false).map Grid.toRows)
private def box30597_9_gram7_left : Option (Grid 12) := box30597_9_gram7_leftRows.map Grid.ofRows
private theorem box30597_9_gram7_left_eq : splitChild? row30597Orientation.signs box30597_9_gram7_run0 0 0 1 2 (161796583857913) false = box30597_9_gram7_left := by decide +kernel

private def box30597_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram7_run0 0 0 1 2 (161796583857913) true).map Grid.toRows)
private def box30597_9_gram7_right : Option (Grid 12) := box30597_9_gram7_rightRows.map Grid.ofRows
private theorem box30597_9_gram7_right_eq : splitChild? row30597Orientation.signs box30597_9_gram7_run0 0 0 1 2 (161796583857913) true = box30597_9_gram7_right := by decide +kernel

private def box30597_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram7_left.bind (run row30597Orientation.signs 15 0x708373a0a083a0618061a751a3707320a0657152615270526052a0215021))).map Grid.toRows)
private def box30597_9_gram8_run0 : Option (Grid 12) := box30597_9_gram8_run0Rows.map Grid.ofRows
private theorem box30597_9_gram8_run0_eq : (box30597_9_gram7_left.bind (run row30597Orientation.signs 15 0x708373a0a083a0618061a751a3707320a0657152615270526052a0215021)) = box30597_9_gram8_run0 := by decide +kernel

private theorem box30597_9_gram8_run : box30597_9_gram7_left.bind (run row30597Orientation.signs 15 0x708373a0a083a0618061a751a3707320a0657152615270526052a0215021) = box30597_9_gram8_run0 :=
  box30597_9_gram8_run0_eq

def box30597_9_gram8 : Tree 12 := .close 15 0x708373a0a083a0618061a751a3707320a0657152615270526052a0215021
private theorem box30597_9_gram8_checked : box30597_9_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram8_run (by decide +kernel)

private def box30597_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram7_right.bind (run row30597Orientation.signs 29 0xa23132a0a37031606320321063ba31a7a6757354a083b342547143718061a751a37053703170312081756175715270526052734242a1a0215021))).map Grid.toRows)
private def box30597_9_gram9_run0 : Option (Grid 12) := box30597_9_gram9_run0Rows.map Grid.ofRows
private theorem box30597_9_gram9_run0_eq : (box30597_9_gram7_right.bind (run row30597Orientation.signs 29 0xa23132a0a37031606320321063ba31a7a6757354a083b342547143718061a751a37053703170312081756175715270526052734242a1a0215021)) = box30597_9_gram9_run0 := by decide +kernel

private theorem box30597_9_gram9_run : box30597_9_gram7_right.bind (run row30597Orientation.signs 29 0xa23132a0a37031606320321063ba31a7a6757354a083b342547143718061a751a37053703170312081756175715270526052734242a1a0215021) = box30597_9_gram9_run0 :=
  box30597_9_gram9_run0_eq

def box30597_9_gram9 : Tree 12 := .close 29 0xa23132a0a37031606320321063ba31a7a6757354a083b342547143718061a751a37053703170312081756175715270526052734242a1a0215021
private theorem box30597_9_gram9_checked : box30597_9_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram9_run (by decide +kernel)

def box30597_9_gram7 : Tree 12 := .split 8 0x531081a5a265a45185a7a6755061a751 1 2 (161796583857913) box30597_9_gram8 box30597_9_gram9
private theorem box30597_9_gram7_checked : box30597_9_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram7_run box30597_9_gram7_left_eq box30597_9_gram7_right_eq box30597_9_gram8_checked box30597_9_gram9_checked

private def box30597_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram6_right.bind (run row30597Orientation.signs 1 0xa061))).map Grid.toRows)
private def box30597_9_gram10_run0 : Option (Grid 12) := box30597_9_gram10_run0Rows.map Grid.ofRows
private theorem box30597_9_gram10_run0_eq : (box30597_9_gram6_right.bind (run row30597Orientation.signs 1 0xa061)) = box30597_9_gram10_run0 := by decide +kernel

private theorem box30597_9_gram10_run : box30597_9_gram6_right.bind (run row30597Orientation.signs 1 0xa061) = box30597_9_gram10_run0 :=
  box30597_9_gram10_run0_eq

private def box30597_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram10_run0 0 0 1 2 (161796583857913) false).map Grid.toRows)
private def box30597_9_gram10_left : Option (Grid 12) := box30597_9_gram10_leftRows.map Grid.ofRows
private theorem box30597_9_gram10_left_eq : splitChild? row30597Orientation.signs box30597_9_gram10_run0 0 0 1 2 (161796583857913) false = box30597_9_gram10_left := by decide +kernel

private def box30597_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram10_run0 0 0 1 2 (161796583857913) true).map Grid.toRows)
private def box30597_9_gram10_right : Option (Grid 12) := box30597_9_gram10_rightRows.map Grid.ofRows
private theorem box30597_9_gram10_right_eq : splitChild? row30597Orientation.signs box30597_9_gram10_run0 0 0 1 2 (161796583857913) true = box30597_9_gram10_right := by decide +kernel

private def box30597_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram10_left.bind (run row30597Orientation.signs 32 0x70b6b0a660a5a675b093a0838063904363a143a140a1b371a731a431312043b973a832a1b761b361a3216370316063ba32ba73a8b4a2b1a242a1b3716371b761a37031708075a2657354b1a2a471a061a451537085a7a67573545471a751537073206320531071526152705260525021))).map Grid.toRows)
private def box30597_9_gram11_run0 : Option (Grid 12) := box30597_9_gram11_run0Rows.map Grid.ofRows
private theorem box30597_9_gram11_run0_eq : (box30597_9_gram10_left.bind (run row30597Orientation.signs 32 0x70b6b0a660a5a675b093a0838063904363a143a140a1b371a731a431312043b973a832a1b761b361a3216370316063ba32ba73a8b4a2b1a242a1b3716371b761a37031708075a2657354b1a2a471a061a451537085a7a67573545471a751537073206320531071526152705260525021)) = box30597_9_gram11_run0 := by decide +kernel

private def box30597_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram11_run0.bind (run row30597Orientation.signs 24 0x70b6b0a660a5a675b093a0838063904363a143a140a1b371a731a431312043b973a832a1b761b361a3216370316063ba))).map Grid.toRows)
private def box30597_9_gram11_run32 : Option (Grid 12) := box30597_9_gram11_run32Rows.map Grid.ofRows
private theorem box30597_9_gram11_run32_eq : (box30597_9_gram11_run0.bind (run row30597Orientation.signs 24 0x70b6b0a660a5a675b093a0838063904363a143a140a1b371a731a431312043b973a832a1b761b361a3216370316063ba)) = box30597_9_gram11_run32 := by decide +kernel

private theorem box30597_9_gram11_run : box30597_9_gram10_left.bind (run row30597Orientation.signs 56 0x70b6b0a660a5a675b093a0838063904363a143a140a1b371a731a431312043b973a832a1b761b361a3216370316063ba32ba73a8b4a2b1a242a1b3716371b761a37031708075a2657354b1a2a471a061a451537085a7a67573545471a751537073206320531071526152705260525021) = box30597_9_gram11_run32 :=
  run_from_eq row30597Orientation.signs 32 24 0x70b6b0a660a5a675b093a0838063904363a143a140a1b371a731a431312043b973a832a1b761b361a3216370316063ba32ba73a8b4a2b1a242a1b3716371b761a37031708075a2657354b1a2a471a061a451537085a7a67573545471a751537073206320531071526152705260525021 box30597_9_gram11_run0_eq (box30597_9_gram11_run32_eq)

def box30597_9_gram11 : Tree 12 := .close 56 0x70b6b0a660a5a675b093a0838063904363a143a140a1b371a731a431312043b973a832a1b761b361a3216370316063ba32ba73a8b4a2b1a242a1b3716371b761a37031708075a2657354b1a2a471a061a451537085a7a67573545471a751537073206320531071526152705260525021
private theorem box30597_9_gram11_checked : box30597_9_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram11_run (by decide +kernel)

private def box30597_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram10_right.bind (run row30597Orientation.signs 32 0x807580a370a3a083807373a1a3718061a0213120321032ba73a88175a265b371a37073a885a7a6757052b761a0615061a751a3706175b1a27152615270526052734242a1a321a021502131203210))).map Grid.toRows)
private def box30597_9_gram12_run0 : Option (Grid 12) := box30597_9_gram12_run0Rows.map Grid.ofRows
private theorem box30597_9_gram12_run0_eq : (box30597_9_gram10_right.bind (run row30597Orientation.signs 32 0x807580a370a3a083807373a1a3718061a0213120321032ba73a88175a265b371a37073a885a7a6757052b761a0615061a751a3706175b1a27152615270526052734242a1a321a021502131203210)) = box30597_9_gram12_run0 := by decide +kernel

private def box30597_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram12_run0.bind (run row30597Orientation.signs 7 0x807580a370a3a083807373a1a371))).map Grid.toRows)
private def box30597_9_gram12_run32 : Option (Grid 12) := box30597_9_gram12_run32Rows.map Grid.ofRows
private theorem box30597_9_gram12_run32_eq : (box30597_9_gram12_run0.bind (run row30597Orientation.signs 7 0x807580a370a3a083807373a1a371)) = box30597_9_gram12_run32 := by decide +kernel

private theorem box30597_9_gram12_run : box30597_9_gram10_right.bind (run row30597Orientation.signs 39 0x807580a370a3a083807373a1a3718061a0213120321032ba73a88175a265b371a37073a885a7a6757052b761a0615061a751a3706175b1a27152615270526052734242a1a321a021502131203210) = box30597_9_gram12_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0x807580a370a3a083807373a1a3718061a0213120321032ba73a88175a265b371a37073a885a7a6757052b761a0615061a751a3706175b1a27152615270526052734242a1a321a021502131203210 box30597_9_gram12_run0_eq (box30597_9_gram12_run32_eq)

def box30597_9_gram12 : Tree 12 := .close 39 0x807580a370a3a083807373a1a3718061a0213120321032ba73a88175a265b371a37073a885a7a6757052b761a0615061a751a3706175b1a27152615270526052734242a1a321a021502131203210
private theorem box30597_9_gram12_checked : box30597_9_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram12_run (by decide +kernel)

def box30597_9_gram10 : Tree 12 := .split 1 0xa061 1 2 (161796583857913) box30597_9_gram11 box30597_9_gram12
private theorem box30597_9_gram10_checked : box30597_9_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram10_run box30597_9_gram10_left_eq box30597_9_gram10_right_eq box30597_9_gram11_checked box30597_9_gram12_checked

def box30597_9_gram6 : Tree 12 := .split 10 0xa265a451a6755471a75132106175b06271523120 1 10 (83064538250310) box30597_9_gram7 box30597_9_gram10
private theorem box30597_9_gram6_checked : box30597_9_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram6_run box30597_9_gram6_left_eq box30597_9_gram6_right_eq box30597_9_gram7_checked box30597_9_gram10_checked

def box30597_9_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (150196190651949) box30597_9_gram5 box30597_9_gram6
private theorem box30597_9_gram4_checked : box30597_9_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram4_run box30597_9_gram4_left_eq box30597_9_gram4_right_eq box30597_9_gram5_checked box30597_9_gram6_checked

private theorem box30597_9_gram13_run : box30597_9_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram3_right

private def box30597_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram3_right 0 0 1 2 (145796287486838) false).map Grid.toRows)
private def box30597_9_gram13_left : Option (Grid 12) := box30597_9_gram13_leftRows.map Grid.ofRows
private theorem box30597_9_gram13_left_eq : splitChild? row30597Orientation.signs box30597_9_gram3_right 0 0 1 2 (145796287486838) false = box30597_9_gram13_left := by decide +kernel

private def box30597_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram3_right 0 0 1 2 (145796287486838) true).map Grid.toRows)
private def box30597_9_gram13_right : Option (Grid 12) := box30597_9_gram13_rightRows.map Grid.ofRows
private theorem box30597_9_gram13_right_eq : splitChild? row30597Orientation.signs box30597_9_gram3_right 0 0 1 2 (145796287486838) true = box30597_9_gram13_right := by decide +kernel

private def box30597_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021))).map Grid.toRows)
private def box30597_9_gram14_run0 : Option (Grid 12) := box30597_9_gram14_run0Rows.map Grid.ofRows
private theorem box30597_9_gram14_run0_eq : (box30597_9_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021)) = box30597_9_gram14_run0 := by decide +kernel

private theorem box30597_9_gram14_run : box30597_9_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021) = box30597_9_gram14_run0 :=
  box30597_9_gram14_run0_eq

private def box30597_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram14_run0 0 0 1 10 (118612453666747) false).map Grid.toRows)
private def box30597_9_gram14_left : Option (Grid 12) := box30597_9_gram14_leftRows.map Grid.ofRows
private theorem box30597_9_gram14_left_eq : splitChild? row30597Orientation.signs box30597_9_gram14_run0 0 0 1 10 (118612453666747) false = box30597_9_gram14_left := by decide +kernel

private def box30597_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram14_run0 0 0 1 10 (118612453666747) true).map Grid.toRows)
private def box30597_9_gram14_right : Option (Grid 12) := box30597_9_gram14_rightRows.map Grid.ofRows
private theorem box30597_9_gram14_right_eq : splitChild? row30597Orientation.signs box30597_9_gram14_run0 0 0 1 10 (118612453666747) true = box30597_9_gram14_right := by decide +kernel

private def box30597_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621))).map Grid.toRows)
private def box30597_9_gram15_run0 : Option (Grid 12) := box30597_9_gram15_run0Rows.map Grid.ofRows
private theorem box30597_9_gram15_run0_eq : (box30597_9_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621)) = box30597_9_gram15_run0 := by decide +kernel

private theorem box30597_9_gram15_run : box30597_9_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621) = box30597_9_gram15_run0 :=
  box30597_9_gram15_run0_eq

private def box30597_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram15_run0 0 0 1 2 (131995942698319) false).map Grid.toRows)
private def box30597_9_gram15_left : Option (Grid 12) := box30597_9_gram15_leftRows.map Grid.ofRows
private theorem box30597_9_gram15_left_eq : splitChild? row30597Orientation.signs box30597_9_gram15_run0 0 0 1 2 (131995942698319) false = box30597_9_gram15_left := by decide +kernel

private def box30597_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram15_run0 0 0 1 2 (131995942698319) true).map Grid.toRows)
private def box30597_9_gram15_right : Option (Grid 12) := box30597_9_gram15_rightRows.map Grid.ofRows
private theorem box30597_9_gram15_right_eq : splitChild? row30597Orientation.signs box30597_9_gram15_run0 0 0 1 2 (131995942698319) true = box30597_9_gram15_right := by decide +kernel

private def box30597_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram15_left.bind (run row30597Orientation.signs 20 0x714040b9b094b061904191b74076647597b4b4a2a4715471b761a751b1a271526152705260525021))).map Grid.toRows)
private def box30597_9_gram16_run0 : Option (Grid 12) := box30597_9_gram16_run0Rows.map Grid.ofRows
private theorem box30597_9_gram16_run0_eq : (box30597_9_gram15_left.bind (run row30597Orientation.signs 20 0x714040b9b094b061904191b74076647597b4b4a2a4715471b761a751b1a271526152705260525021)) = box30597_9_gram16_run0 := by decide +kernel

private theorem box30597_9_gram16_run : box30597_9_gram15_left.bind (run row30597Orientation.signs 20 0x714040b9b094b061904191b74076647597b4b4a2a4715471b761a751b1a271526152705260525021) = box30597_9_gram16_run0 :=
  box30597_9_gram16_run0_eq

def box30597_9_gram16 : Tree 12 := .close 20 0x714040b9b094b061904191b74076647597b4b4a2a4715471b761a751b1a271526152705260525021
private theorem box30597_9_gram16_checked : box30597_9_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram16_run (by decide +kernel)

private def box30597_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram15_right.bind (run row30597Orientation.signs 32 0xa6b0a610a0b6b093b370b7607354b093b3429041537043b991b797647354b4a2b32153703120a675647542757354a47154714071b761b061a75153703270732053104075b1a27152615270526052a05150213210))).map Grid.toRows)
private def box30597_9_gram17_run0 : Option (Grid 12) := box30597_9_gram17_run0Rows.map Grid.ofRows
private theorem box30597_9_gram17_run0_eq : (box30597_9_gram15_right.bind (run row30597Orientation.signs 32 0xa6b0a610a0b6b093b370b7607354b093b3429041537043b991b797647354b4a2b32153703120a675647542757354a47154714071b761b061a75153703270732053104075b1a27152615270526052a05150213210)) = box30597_9_gram17_run0 := by decide +kernel

private def box30597_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram17_run0.bind (run row30597Orientation.signs 10 0xa6b0a610a0b6b093b370b7607354b093b3429041))).map Grid.toRows)
private def box30597_9_gram17_run32 : Option (Grid 12) := box30597_9_gram17_run32Rows.map Grid.ofRows
private theorem box30597_9_gram17_run32_eq : (box30597_9_gram17_run0.bind (run row30597Orientation.signs 10 0xa6b0a610a0b6b093b370b7607354b093b3429041)) = box30597_9_gram17_run32 := by decide +kernel

private theorem box30597_9_gram17_run : box30597_9_gram15_right.bind (run row30597Orientation.signs 42 0xa6b0a610a0b6b093b370b7607354b093b3429041537043b991b797647354b4a2b32153703120a675647542757354a47154714071b761b061a75153703270732053104075b1a27152615270526052a05150213210) = box30597_9_gram17_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0xa6b0a610a0b6b093b370b7607354b093b3429041537043b991b797647354b4a2b32153703120a675647542757354a47154714071b761b061a75153703270732053104075b1a27152615270526052a05150213210 box30597_9_gram17_run0_eq (box30597_9_gram17_run32_eq)

def box30597_9_gram17 : Tree 12 := .close 42 0xa6b0a610a0b6b093b370b7607354b093b3429041537043b991b797647354b4a2b32153703120a675647542757354a47154714071b761b061a75153703270732053104075b1a27152615270526052a05150213210
private theorem box30597_9_gram17_checked : box30597_9_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram17_run (by decide +kernel)

def box30597_9_gram15 : Tree 12 := .split 5 0xa265a675a751a451a621 1 2 (131995942698319) box30597_9_gram16 box30597_9_gram17
private theorem box30597_9_gram15_checked : box30597_9_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram15_run box30597_9_gram15_left_eq box30597_9_gram15_right_eq box30597_9_gram16_checked box30597_9_gram17_checked

private theorem box30597_9_gram18_run : box30597_9_gram14_right.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram14_right :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram14_right

private def box30597_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram14_right 0 0 1 2 (131995942698319) false).map Grid.toRows)
private def box30597_9_gram18_left : Option (Grid 12) := box30597_9_gram18_leftRows.map Grid.ofRows
private theorem box30597_9_gram18_left_eq : splitChild? row30597Orientation.signs box30597_9_gram14_right 0 0 1 2 (131995942698319) false = box30597_9_gram18_left := by decide +kernel

private def box30597_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram14_right 0 0 1 2 (131995942698319) true).map Grid.toRows)
private def box30597_9_gram18_right : Option (Grid 12) := box30597_9_gram18_rightRows.map Grid.ofRows
private theorem box30597_9_gram18_right_eq : splitChild? row30597Orientation.signs box30597_9_gram14_right 0 0 1 2 (131995942698319) true = box30597_9_gram18_right := by decide +kernel

private def box30597_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram18_left.bind (run row30597Orientation.signs 32 0xb094b4a2b0619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a6215021))).map Grid.toRows)
private def box30597_9_gram19_run0 : Option (Grid 12) := box30597_9_gram19_run0Rows.map Grid.ofRows
private theorem box30597_9_gram19_run0_eq : (box30597_9_gram18_left.bind (run row30597Orientation.signs 32 0xb094b4a2b0619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a6215021)) = box30597_9_gram19_run0 := by decide +kernel

private theorem box30597_9_gram19_run : box30597_9_gram18_left.bind (run row30597Orientation.signs 32 0xb094b4a2b0619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a6215021) = box30597_9_gram19_run0 :=
  box30597_9_gram19_run0_eq

def box30597_9_gram19 : Tree 12 := .close 32 0xb094b4a2b0619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a6215021
private theorem box30597_9_gram19_checked : box30597_9_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram19_run (by decide +kernel)

private def box30597_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram18_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093b3616370317073a8637163519041b321a370537073a891b79764a3703120a6756475735454714071b761a75153703270732053104075b1a27152615270526052a251a051a62150213210))).map Grid.toRows)
private def box30597_9_gram20_run0 : Option (Grid 12) := box30597_9_gram20_run0Rows.map Grid.ofRows
private theorem box30597_9_gram20_run0_eq : (box30597_9_gram18_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093b3616370317073a8637163519041b321a370537073a891b79764a3703120a6756475735454714071b761a75153703270732053104075b1a27152615270526052a251a051a62150213210)) = box30597_9_gram20_run0 := by decide +kernel

private def box30597_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram20_run0.bind (run row30597Orientation.signs 8 0xa210a0b6b093b3616370317073a86371))).map Grid.toRows)
private def box30597_9_gram20_run32 : Option (Grid 12) := box30597_9_gram20_run32Rows.map Grid.ofRows
private theorem box30597_9_gram20_run32_eq : (box30597_9_gram20_run0.bind (run row30597Orientation.signs 8 0xa210a0b6b093b3616370317073a86371)) = box30597_9_gram20_run32 := by decide +kernel

private theorem box30597_9_gram20_run : box30597_9_gram18_right.bind (run row30597Orientation.signs 40 0xa210a0b6b093b3616370317073a8637163519041b321a370537073a891b79764a3703120a6756475735454714071b761a75153703270732053104075b1a27152615270526052a251a051a62150213210) = box30597_9_gram20_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0xa210a0b6b093b3616370317073a8637163519041b321a370537073a891b79764a3703120a6756475735454714071b761a75153703270732053104075b1a27152615270526052a251a051a62150213210 box30597_9_gram20_run0_eq (box30597_9_gram20_run32_eq)

def box30597_9_gram20 : Tree 12 := .close 40 0xa210a0b6b093b3616370317073a8637163519041b321a370537073a891b79764a3703120a6756475735454714071b761a75153703270732053104075b1a27152615270526052a251a051a62150213210
private theorem box30597_9_gram20_checked : box30597_9_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram20_run (by decide +kernel)

def box30597_9_gram18 : Tree 12 := .split 0 0x0 1 2 (131995942698319) box30597_9_gram19 box30597_9_gram20
private theorem box30597_9_gram18_checked : box30597_9_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram18_run box30597_9_gram18_left_eq box30597_9_gram18_right_eq box30597_9_gram19_checked box30597_9_gram20_checked

def box30597_9_gram14 : Tree 12 := .split 6 0x64525471b062715260525021 1 10 (118612453666747) box30597_9_gram15 box30597_9_gram18
private theorem box30597_9_gram14_checked : box30597_9_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram14_run box30597_9_gram14_left_eq box30597_9_gram14_right_eq box30597_9_gram15_checked box30597_9_gram18_checked

private def box30597_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram13_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210))).map Grid.toRows)
private def box30597_9_gram21_run0 : Option (Grid 12) := box30597_9_gram21_run0Rows.map Grid.ofRows
private theorem box30597_9_gram21_run0_eq : (box30597_9_gram13_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210)) = box30597_9_gram21_run0 := by decide +kernel

private theorem box30597_9_gram21_run : box30597_9_gram13_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210) = box30597_9_gram21_run0 :=
  box30597_9_gram21_run0_eq

private def box30597_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram21_run0 0 0 1 10 (118612453666747) false).map Grid.toRows)
private def box30597_9_gram21_left : Option (Grid 12) := box30597_9_gram21_leftRows.map Grid.ofRows
private theorem box30597_9_gram21_left_eq : splitChild? row30597Orientation.signs box30597_9_gram21_run0 0 0 1 10 (118612453666747) false = box30597_9_gram21_left := by decide +kernel

private def box30597_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram21_run0 0 0 1 10 (118612453666747) true).map Grid.toRows)
private def box30597_9_gram21_right : Option (Grid 12) := box30597_9_gram21_rightRows.map Grid.ofRows
private theorem box30597_9_gram21_right_eq : splitChild? row30597Orientation.signs box30597_9_gram21_run0 0 0 1 10 (118612453666747) true = box30597_9_gram21_right := by decide +kernel

private theorem box30597_9_gram22_run : box30597_9_gram21_left.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram21_left :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram21_left

private def box30597_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram21_left 0 0 1 2 (159596632275357) false).map Grid.toRows)
private def box30597_9_gram22_left : Option (Grid 12) := box30597_9_gram22_leftRows.map Grid.ofRows
private theorem box30597_9_gram22_left_eq : splitChild? row30597Orientation.signs box30597_9_gram21_left 0 0 1 2 (159596632275357) false = box30597_9_gram22_left := by decide +kernel

private def box30597_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram21_left 0 0 1 2 (159596632275357) true).map Grid.toRows)
private def box30597_9_gram22_right : Option (Grid 12) := box30597_9_gram22_rightRows.map Grid.ofRows
private theorem box30597_9_gram22_right_eq : splitChild? row30597Orientation.signs box30597_9_gram21_left 0 0 1 2 (159596632275357) true = box30597_9_gram22_right := by decide +kernel

private def box30597_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram22_left.bind (run row30597Orientation.signs 32 0xa621a6b021a0a210a0b6b0939043b371317043b973a8b371b761b061a370317073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021))).map Grid.toRows)
private def box30597_9_gram23_run0 : Option (Grid 12) := box30597_9_gram23_run0Rows.map Grid.ofRows
private theorem box30597_9_gram23_run0_eq : (box30597_9_gram22_left.bind (run row30597Orientation.signs 32 0xa621a6b021a0a210a0b6b0939043b371317043b973a8b371b761b061a370317073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021)) = box30597_9_gram23_run0 := by decide +kernel

private def box30597_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram23_run0.bind (run row30597Orientation.signs 11 0xa621a6b021a0a210a0b6b0939043b371317043b973a8))).map Grid.toRows)
private def box30597_9_gram23_run32 : Option (Grid 12) := box30597_9_gram23_run32Rows.map Grid.ofRows
private theorem box30597_9_gram23_run32_eq : (box30597_9_gram23_run0.bind (run row30597Orientation.signs 11 0xa621a6b021a0a210a0b6b0939043b371317043b973a8)) = box30597_9_gram23_run32 := by decide +kernel

private theorem box30597_9_gram23_run : box30597_9_gram22_left.bind (run row30597Orientation.signs 43 0xa621a6b021a0a210a0b6b0939043b371317043b973a8b371b761b061a370317073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021) = box30597_9_gram23_run32 :=
  run_from_eq row30597Orientation.signs 32 11 0xa621a6b021a0a210a0b6b0939043b371317043b973a8b371b761b061a370317073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021 box30597_9_gram23_run0_eq (box30597_9_gram23_run32_eq)

def box30597_9_gram23 : Tree 12 := .close 43 0xa621a6b021a0a210a0b6b0939043b371317043b973a8b371b761b061a370317073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021
private theorem box30597_9_gram23_checked : box30597_9_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram23_run (by decide +kernel)

private def box30597_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram22_right.bind (run row30597Orientation.signs 32 0xa0b6b083b871b3718061317073a881a78175a051a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120))).map Grid.toRows)
private def box30597_9_gram24_run0 : Option (Grid 12) := box30597_9_gram24_run0Rows.map Grid.ofRows
private theorem box30597_9_gram24_run0_eq : (box30597_9_gram22_right.bind (run row30597Orientation.signs 32 0xa0b6b083b871b3718061317073a881a78175a051a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120)) = box30597_9_gram24_run0 := by decide +kernel

private def box30597_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram24_run0.bind (run row30597Orientation.signs 2 0xa0b6b083))).map Grid.toRows)
private def box30597_9_gram24_run32 : Option (Grid 12) := box30597_9_gram24_run32Rows.map Grid.ofRows
private theorem box30597_9_gram24_run32_eq : (box30597_9_gram24_run0.bind (run row30597Orientation.signs 2 0xa0b6b083)) = box30597_9_gram24_run32 := by decide +kernel

private theorem box30597_9_gram24_run : box30597_9_gram22_right.bind (run row30597Orientation.signs 34 0xa0b6b083b871b3718061317073a881a78175a051a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120) = box30597_9_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa0b6b083b871b3718061317073a881a78175a051a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120 box30597_9_gram24_run0_eq (box30597_9_gram24_run32_eq)

def box30597_9_gram24 : Tree 12 := .close 34 0xa0b6b083b871b3718061317073a881a78175a051a37085a7a6757354705260525471b761b061a0615061a751a651a32153706175b1a2715270526052a251502153203120
private theorem box30597_9_gram24_checked : box30597_9_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram24_run (by decide +kernel)

def box30597_9_gram22 : Tree 12 := .split 0 0x0 1 2 (159596632275357) box30597_9_gram23 box30597_9_gram24
private theorem box30597_9_gram22_checked : box30597_9_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram22_run box30597_9_gram22_left_eq box30597_9_gram22_right_eq box30597_9_gram23_checked box30597_9_gram24_checked

private theorem box30597_9_gram25_run : box30597_9_gram21_right.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram21_right :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram21_right

private def box30597_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram21_right 0 0 1 2 (159596632275357) false).map Grid.toRows)
private def box30597_9_gram25_left : Option (Grid 12) := box30597_9_gram25_leftRows.map Grid.ofRows
private theorem box30597_9_gram25_left_eq : splitChild? row30597Orientation.signs box30597_9_gram21_right 0 0 1 2 (159596632275357) false = box30597_9_gram25_left := by decide +kernel

private def box30597_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram21_right 0 0 1 2 (159596632275357) true).map Grid.toRows)
private def box30597_9_gram25_right : Option (Grid 12) := box30597_9_gram25_rightRows.map Grid.ofRows
private theorem box30597_9_gram25_right_eq : splitChild? row30597Orientation.signs box30597_9_gram21_right 0 0 1 2 (159596632275357) true = box30597_9_gram25_right := by decide +kernel

private def box30597_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram25_left.bind (run row30597Orientation.signs 32 0xa7313170736073a870a8806363b1b3716371a370317073a873b18061a370317073a88175a37085a773545471b761a7515370732063205310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_9_gram26_run0 : Option (Grid 12) := box30597_9_gram26_run0Rows.map Grid.ofRows
private theorem box30597_9_gram26_run0_eq : (box30597_9_gram25_left.bind (run row30597Orientation.signs 32 0xa7313170736073a870a8806363b1b3716371a370317073a873b18061a370317073a88175a37085a773545471b761a7515370732063205310b1a27152615270526052a251a0515021)) = box30597_9_gram26_run0 := by decide +kernel

private def box30597_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram26_run0.bind (run row30597Orientation.signs 4 0xa7313170736073a8))).map Grid.toRows)
private def box30597_9_gram26_run32 : Option (Grid 12) := box30597_9_gram26_run32Rows.map Grid.ofRows
private theorem box30597_9_gram26_run32_eq : (box30597_9_gram26_run0.bind (run row30597Orientation.signs 4 0xa7313170736073a8)) = box30597_9_gram26_run32 := by decide +kernel

private theorem box30597_9_gram26_run : box30597_9_gram25_left.bind (run row30597Orientation.signs 36 0xa7313170736073a870a8806363b1b3716371a370317073a873b18061a370317073a88175a37085a773545471b761a7515370732063205310b1a27152615270526052a251a0515021) = box30597_9_gram26_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xa7313170736073a870a8806363b1b3716371a370317073a873b18061a370317073a88175a37085a773545471b761a7515370732063205310b1a27152615270526052a251a0515021 box30597_9_gram26_run0_eq (box30597_9_gram26_run32_eq)

def box30597_9_gram26 : Tree 12 := .close 36 0xa7313170736073a870a8806363b1b3716371a370317073a873b18061a370317073a88175a37085a773545471b761a7515370732063205310b1a27152615270526052a251a0515021
private theorem box30597_9_gram26_checked : box30597_9_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram26_run (by decide +kernel)

private def box30597_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram25_right.bind (run row30597Orientation.signs 32 0xb0838063b07263b1b871b37163718061317073a873b1a37031706320312081a781757354537085a7735470525471b761a0615061a751a651537053206175b1a2715261527052a2515021))).map Grid.toRows)
private def box30597_9_gram27_run0 : Option (Grid 12) := box30597_9_gram27_run0Rows.map Grid.ofRows
private theorem box30597_9_gram27_run0_eq : (box30597_9_gram25_right.bind (run row30597Orientation.signs 32 0xb0838063b07263b1b871b37163718061317073a873b1a37031706320312081a781757354537085a7735470525471b761a0615061a751a651537053206175b1a2715261527052a2515021)) = box30597_9_gram27_run0 := by decide +kernel

private def box30597_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram27_run0.bind (run row30597Orientation.signs 5 0xb0838063b07263b1b871))).map Grid.toRows)
private def box30597_9_gram27_run32 : Option (Grid 12) := box30597_9_gram27_run32Rows.map Grid.ofRows
private theorem box30597_9_gram27_run32_eq : (box30597_9_gram27_run0.bind (run row30597Orientation.signs 5 0xb0838063b07263b1b871)) = box30597_9_gram27_run32 := by decide +kernel

private theorem box30597_9_gram27_run : box30597_9_gram25_right.bind (run row30597Orientation.signs 37 0xb0838063b07263b1b871b37163718061317073a873b1a37031706320312081a781757354537085a7735470525471b761a0615061a751a651537053206175b1a2715261527052a2515021) = box30597_9_gram27_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xb0838063b07263b1b871b37163718061317073a873b1a37031706320312081a781757354537085a7735470525471b761a0615061a751a651537053206175b1a2715261527052a2515021 box30597_9_gram27_run0_eq (box30597_9_gram27_run32_eq)

def box30597_9_gram27 : Tree 12 := .close 37 0xb0838063b07263b1b871b37163718061317073a873b1a37031706320312081a781757354537085a7735470525471b761a0615061a751a651537053206175b1a2715261527052a2515021
private theorem box30597_9_gram27_checked : box30597_9_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram27_run (by decide +kernel)

def box30597_9_gram25 : Tree 12 := .split 0 0x0 1 2 (159596632275357) box30597_9_gram26 box30597_9_gram27
private theorem box30597_9_gram25_checked : box30597_9_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram25_run box30597_9_gram25_left_eq box30597_9_gram25_right_eq box30597_9_gram26_checked box30597_9_gram27_checked

def box30597_9_gram21 : Tree 12 := .split 5 0xb0626052502131203210 1 10 (118612453666747) box30597_9_gram22 box30597_9_gram25
private theorem box30597_9_gram21_checked : box30597_9_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram21_run box30597_9_gram21_left_eq box30597_9_gram21_right_eq box30597_9_gram22_checked box30597_9_gram25_checked

def box30597_9_gram13 : Tree 12 := .split 0 0x0 1 2 (145796287486838) box30597_9_gram14 box30597_9_gram21
private theorem box30597_9_gram13_checked : box30597_9_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram13_run box30597_9_gram13_left_eq box30597_9_gram13_right_eq box30597_9_gram14_checked box30597_9_gram21_checked

def box30597_9_gram3 : Tree 12 := .split 2 0x31203210 1 10 (100838495958529) box30597_9_gram4 box30597_9_gram13
private theorem box30597_9_gram3_checked : box30597_9_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram3_run box30597_9_gram3_left_eq box30597_9_gram3_right_eq box30597_9_gram4_checked box30597_9_gram13_checked

def box30597_9_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (118195597909800) box30597_9_gram2 box30597_9_gram3
theorem box30597_9_gram1_checked : box30597_9_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram1_run box30597_9_gram1_left_eq box30597_9_gram1_right_eq box30597_9_gram2_checked box30597_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
