module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box05.Bounds

/-! # Gram checks for row 30597 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
private def box30597_5_gram1_run0 : Option (Grid 12) := box30597_5_gram1_run0Rows.map Grid.ofRows
private theorem box30597_5_gram1_run0_eq : (box30597_5_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_5_gram1_run0 := by decide +kernel

private theorem box30597_5_gram1_run : box30597_5_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_5_gram1_run0 :=
  box30597_5_gram1_run0_eq

private def box30597_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram1_run0 0 0 1 2 (120607356921762) false).map Grid.toRows)
private def box30597_5_gram1_left : Option (Grid 12) := box30597_5_gram1_leftRows.map Grid.ofRows
private theorem box30597_5_gram1_left_eq : splitChild? row30597Orientation.signs box30597_5_gram1_run0 0 0 1 2 (120607356921762) false = box30597_5_gram1_left := by decide +kernel

private def box30597_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram1_run0 0 0 1 2 (120607356921762) true).map Grid.toRows)
private def box30597_5_gram1_right : Option (Grid 12) := box30597_5_gram1_rightRows.map Grid.ofRows
private theorem box30597_5_gram1_right_eq : splitChild? row30597Orientation.signs box30597_5_gram1_run0 0 0 1 2 (120607356921762) true = box30597_5_gram1_right := by decide +kernel

private def box30597_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram1_left.bind (run row30597Orientation.signs 32 0x9041914040b991b790b7b07697b4b094b4a270526052b142b7614051a42150214021b760b076907642752175b765a26597b496b4b0947154a4b2b5a2b4a2b1a2705260525471b7614051a621a42150214021b57664754275a1752175a2657154b1a271525471b761a621a47521757154b7a27152405254712175a765a2657154b1a2b572b062645271525471b761a62150212175b1a27152))).map Grid.toRows)
private def box30597_5_gram2_run0 : Option (Grid 12) := box30597_5_gram2_run0Rows.map Grid.ofRows
private theorem box30597_5_gram2_run0_eq : (box30597_5_gram1_left.bind (run row30597Orientation.signs 32 0x9041914040b991b790b7b07697b4b094b4a270526052b142b7614051a42150214021b760b076907642752175b765a26597b496b4b0947154a4b2b5a2b4a2b1a2705260525471b7614051a621a42150214021b57664754275a1752175a2657154b1a271525471b761a621a47521757154b7a27152405254712175a765a2657154b1a2b572b062645271525471b761a62150212175b1a27152)) = box30597_5_gram2_run0 := by decide +kernel

private def box30597_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram2_run0.bind (run row30597Orientation.signs 32 0x9041914040b991b790b7b07697b4b094b4a270526052b142b7614051a42150214021b760b076907642752175b765a26597b496b4b0947154a4b2b5a2b4a2b1a2705260525471b7614051a621a42150214021b57664754275))).map Grid.toRows)
private def box30597_5_gram2_run32 : Option (Grid 12) := box30597_5_gram2_run32Rows.map Grid.ofRows
private theorem box30597_5_gram2_run32_eq : (box30597_5_gram2_run0.bind (run row30597Orientation.signs 32 0x9041914040b991b790b7b07697b4b094b4a270526052b142b7614051a42150214021b760b076907642752175b765a26597b496b4b0947154a4b2b5a2b4a2b1a2705260525471b7614051a621a42150214021b57664754275)) = box30597_5_gram2_run32 := by decide +kernel

private def box30597_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram2_run32.bind (run row30597Orientation.signs 12 0x9041914040b991b790b7b07697b4b094b4a270526052b142))).map Grid.toRows)
private def box30597_5_gram2_run64 : Option (Grid 12) := box30597_5_gram2_run64Rows.map Grid.ofRows
private theorem box30597_5_gram2_run64_eq : (box30597_5_gram2_run32.bind (run row30597Orientation.signs 12 0x9041914040b991b790b7b07697b4b094b4a270526052b142)) = box30597_5_gram2_run64 := by decide +kernel

private theorem box30597_5_gram2_run : box30597_5_gram1_left.bind (run row30597Orientation.signs 76 0x9041914040b991b790b7b07697b4b094b4a270526052b142b7614051a42150214021b760b076907642752175b765a26597b496b4b0947154a4b2b5a2b4a2b1a2705260525471b7614051a621a42150214021b57664754275a1752175a2657154b1a271525471b761a621a47521757154b7a27152405254712175a765a2657154b1a2b572b062645271525471b761a62150212175b1a27152) = box30597_5_gram2_run64 :=
  run_from_eq row30597Orientation.signs 32 44 0x9041914040b991b790b7b07697b4b094b4a270526052b142b7614051a42150214021b760b076907642752175b765a26597b496b4b0947154a4b2b5a2b4a2b1a2705260525471b7614051a621a42150214021b57664754275a1752175a2657154b1a271525471b761a621a47521757154b7a27152405254712175a765a2657154b1a2b572b062645271525471b761a62150212175b1a27152 box30597_5_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 12 0x9041914040b991b790b7b07697b4b094b4a270526052b142b7614051a42150214021b760b076907642752175b765a26597b496b4b0947154a4b2b5a2b4a2b1a2705260525471b7614051a621a42150214021b57664754275 box30597_5_gram2_run32_eq (box30597_5_gram2_run64_eq))

def box30597_5_gram2 : Tree 12 := .close 76 0x9041914040b991b790b7b07697b4b094b4a270526052b142b7614051a42150214021b760b076907642752175b765a26597b496b4b0947154a4b2b5a2b4a2b1a2705260525471b7614051a621a42150214021b57664754275a1752175a2657154b1a271525471b761a621a47521757154b7a27152405254712175a765a2657154b1a2b572b062645271525471b761a62150212175b1a27152
private theorem box30597_5_gram2_checked : box30597_5_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram2_run (by decide +kernel)

private def box30597_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_5_gram3_run0 : Option (Grid 12) := box30597_5_gram3_run0Rows.map Grid.ofRows
private theorem box30597_5_gram3_run0_eq : (box30597_5_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_5_gram3_run0 := by decide +kernel

private theorem box30597_5_gram3_run : box30597_5_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_5_gram3_run0 :=
  box30597_5_gram3_run0_eq

private def box30597_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram3_run0 0 0 1 10 (90935444657984) false).map Grid.toRows)
private def box30597_5_gram3_left : Option (Grid 12) := box30597_5_gram3_leftRows.map Grid.ofRows
private theorem box30597_5_gram3_left_eq : splitChild? row30597Orientation.signs box30597_5_gram3_run0 0 0 1 10 (90935444657984) false = box30597_5_gram3_left := by decide +kernel

private def box30597_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram3_run0 0 0 1 10 (90935444657984) true).map Grid.toRows)
private def box30597_5_gram3_right : Option (Grid 12) := box30597_5_gram3_rightRows.map Grid.ofRows
private theorem box30597_5_gram3_right_eq : splitChild? row30597Orientation.signs box30597_5_gram3_run0 0 0 1 10 (90935444657984) true = box30597_5_gram3_right := by decide +kernel

private def box30597_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_5_gram4_run0 : Option (Grid 12) := box30597_5_gram4_run0Rows.map Grid.ofRows
private theorem box30597_5_gram4_run0_eq : (box30597_5_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_5_gram4_run0 := by decide +kernel

private theorem box30597_5_gram4_run : box30597_5_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_5_gram4_run0 :=
  box30597_5_gram4_run0_eq

private def box30597_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram4_run0 0 0 1 2 (151876633373026) false).map Grid.toRows)
private def box30597_5_gram4_left : Option (Grid 12) := box30597_5_gram4_leftRows.map Grid.ofRows
private theorem box30597_5_gram4_left_eq : splitChild? row30597Orientation.signs box30597_5_gram4_run0 0 0 1 2 (151876633373026) false = box30597_5_gram4_left := by decide +kernel

private def box30597_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram4_run0 0 0 1 2 (151876633373026) true).map Grid.toRows)
private def box30597_5_gram4_right : Option (Grid 12) := box30597_5_gram4_rightRows.map Grid.ofRows
private theorem box30597_5_gram4_right_eq : splitChild? row30597Orientation.signs box30597_5_gram4_run0 0 0 1 2 (151876633373026) true = box30597_5_gram4_right := by decide +kernel

private def box30597_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram4_left.bind (run row30597Orientation.signs 32 0x9052954254715021921092ba95b791b7b5a6b2a671a521a5a765a26592749754a6b1b7a1b76195bab194a941904191b797b49174b76597b4a4b2b7a2b5a2b4a2b1a2a265a4719541b5a64076a675a4756475427564525471a751a17571526152705260525021))).map Grid.toRows)
private def box30597_5_gram5_run0 : Option (Grid 12) := box30597_5_gram5_run0Rows.map Grid.ofRows
private theorem box30597_5_gram5_run0_eq : (box30597_5_gram4_left.bind (run row30597Orientation.signs 32 0x9052954254715021921092ba95b791b7b5a6b2a671a521a5a765a26592749754a6b1b7a1b76195bab194a941904191b797b49174b76597b4a4b2b7a2b5a2b4a2b1a2a265a4719541b5a64076a675a4756475427564525471a751a17571526152705260525021)) = box30597_5_gram5_run0 := by decide +kernel

private def box30597_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram5_run0.bind (run row30597Orientation.signs 19 0x9052954254715021921092ba95b791b7b5a6b2a671a521a5a765a26592749754a6b1b7a1b761))).map Grid.toRows)
private def box30597_5_gram5_run32 : Option (Grid 12) := box30597_5_gram5_run32Rows.map Grid.ofRows
private theorem box30597_5_gram5_run32_eq : (box30597_5_gram5_run0.bind (run row30597Orientation.signs 19 0x9052954254715021921092ba95b791b7b5a6b2a671a521a5a765a26592749754a6b1b7a1b761)) = box30597_5_gram5_run32 := by decide +kernel

private theorem box30597_5_gram5_run : box30597_5_gram4_left.bind (run row30597Orientation.signs 51 0x9052954254715021921092ba95b791b7b5a6b2a671a521a5a765a26592749754a6b1b7a1b76195bab194a941904191b797b49174b76597b4a4b2b7a2b5a2b4a2b1a2a265a4719541b5a64076a675a4756475427564525471a751a17571526152705260525021) = box30597_5_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 19 0x9052954254715021921092ba95b791b7b5a6b2a671a521a5a765a26592749754a6b1b7a1b76195bab194a941904191b797b49174b76597b4a4b2b7a2b5a2b4a2b1a2a265a4719541b5a64076a675a4756475427564525471a751a17571526152705260525021 box30597_5_gram5_run0_eq (box30597_5_gram5_run32_eq)

def box30597_5_gram5 : Tree 12 := .close 51 0x9052954254715021921092ba95b791b7b5a6b2a671a521a5a765a26592749754a6b1b7a1b76195bab194a941904191b797b49174b76597b4a4b2b7a2b5a2b4a2b1a2a265a4719541b5a64076a675a4756475427564525471a751a17571526152705260525021
private theorem box30597_5_gram5_checked : box30597_5_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram5_run (by decide +kernel)

private def box30597_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram4_right.bind (run row30597Orientation.signs 11 0xa265a4513120321085a7a6755471a751312061757152))).map Grid.toRows)
private def box30597_5_gram6_run0 : Option (Grid 12) := box30597_5_gram6_run0Rows.map Grid.ofRows
private theorem box30597_5_gram6_run0_eq : (box30597_5_gram4_right.bind (run row30597Orientation.signs 11 0xa265a4513120321085a7a6755471a751312061757152)) = box30597_5_gram6_run0 := by decide +kernel

private theorem box30597_5_gram6_run : box30597_5_gram4_right.bind (run row30597Orientation.signs 11 0xa265a4513120321085a7a6755471a751312061757152) = box30597_5_gram6_run0 :=
  box30597_5_gram6_run0_eq

private def box30597_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram6_run0 0 0 1 10 (71757269004296) false).map Grid.toRows)
private def box30597_5_gram6_left : Option (Grid 12) := box30597_5_gram6_leftRows.map Grid.ofRows
private theorem box30597_5_gram6_left_eq : splitChild? row30597Orientation.signs box30597_5_gram6_run0 0 0 1 10 (71757269004296) false = box30597_5_gram6_left := by decide +kernel

private def box30597_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram6_run0 0 0 1 10 (71757269004296) true).map Grid.toRows)
private def box30597_5_gram6_right : Option (Grid 12) := box30597_5_gram6_rightRows.map Grid.ofRows
private theorem box30597_5_gram6_right_eq : splitChild? row30597Orientation.signs box30597_5_gram6_run0 0 0 1 10 (71757269004296) true = box30597_5_gram6_right := by decide +kernel

private def box30597_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram6_left.bind (run row30597Orientation.signs 9 0x8061816081a5a265806185a781a5a675a751))).map Grid.toRows)
private def box30597_5_gram7_run0 : Option (Grid 12) := box30597_5_gram7_run0Rows.map Grid.ofRows
private theorem box30597_5_gram7_run0_eq : (box30597_5_gram6_left.bind (run row30597Orientation.signs 9 0x8061816081a5a265806185a781a5a675a751)) = box30597_5_gram7_run0 := by decide +kernel

private theorem box30597_5_gram7_run : box30597_5_gram6_left.bind (run row30597Orientation.signs 9 0x8061816081a5a265806185a781a5a675a751) = box30597_5_gram7_run0 :=
  box30597_5_gram7_run0_eq

private def box30597_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram7_run0 0 0 1 2 (164939414423110) false).map Grid.toRows)
private def box30597_5_gram7_left : Option (Grid 12) := box30597_5_gram7_leftRows.map Grid.ofRows
private theorem box30597_5_gram7_left_eq : splitChild? row30597Orientation.signs box30597_5_gram7_run0 0 0 1 2 (164939414423110) false = box30597_5_gram7_left := by decide +kernel

private def box30597_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram7_run0 0 0 1 2 (164939414423110) true).map Grid.toRows)
private def box30597_5_gram7_right : Option (Grid 12) := box30597_5_gram7_rightRows.map Grid.ofRows
private theorem box30597_5_gram7_right_eq : splitChild? row30597Orientation.signs box30597_5_gram7_run0 0 0 1 2 (164939414423110) true = box30597_5_gram7_right := by decide +kernel

private def box30597_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram7_left.bind (run row30597Orientation.signs 18 0xa03232a132a0a37031707320321031a8a1758175a08371527052a321a021502131203210))).map Grid.toRows)
private def box30597_5_gram8_run0 : Option (Grid 12) := box30597_5_gram8_run0Rows.map Grid.ofRows
private theorem box30597_5_gram8_run0_eq : (box30597_5_gram7_left.bind (run row30597Orientation.signs 18 0xa03232a132a0a37031707320321031a8a1758175a08371527052a321a021502131203210)) = box30597_5_gram8_run0 := by decide +kernel

private theorem box30597_5_gram8_run : box30597_5_gram7_left.bind (run row30597Orientation.signs 18 0xa03232a132a0a37031707320321031a8a1758175a08371527052a321a021502131203210) = box30597_5_gram8_run0 :=
  box30597_5_gram8_run0_eq

def box30597_5_gram8 : Tree 12 := .close 18 0xa03232a132a0a37031707320321031a8a1758175a08371527052a321a021502131203210
private theorem box30597_5_gram8_checked : box30597_5_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram8_run (by decide +kernel)

private def box30597_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram7_right.bind (run row30597Orientation.signs 11 0xa210a083a3708075a0837052734242a1a321a0215021))).map Grid.toRows)
private def box30597_5_gram9_run0 : Option (Grid 12) := box30597_5_gram9_run0Rows.map Grid.ofRows
private theorem box30597_5_gram9_run0_eq : (box30597_5_gram7_right.bind (run row30597Orientation.signs 11 0xa210a083a3708075a0837052734242a1a321a0215021)) = box30597_5_gram9_run0 := by decide +kernel

private theorem box30597_5_gram9_run : box30597_5_gram7_right.bind (run row30597Orientation.signs 11 0xa210a083a3708075a0837052734242a1a321a0215021) = box30597_5_gram9_run0 :=
  box30597_5_gram9_run0_eq

def box30597_5_gram9 : Tree 12 := .close 11 0xa210a083a3708075a0837052734242a1a321a0215021
private theorem box30597_5_gram9_checked : box30597_5_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram9_run (by decide +kernel)

def box30597_5_gram7 : Tree 12 := .split 9 0x8061816081a5a265806185a781a5a675a751 1 2 (164939414423110) box30597_5_gram8 box30597_5_gram9
private theorem box30597_5_gram7_checked : box30597_5_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram7_run box30597_5_gram7_left_eq box30597_5_gram7_right_eq box30597_5_gram8_checked box30597_5_gram9_checked

private def box30597_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram6_right.bind (run row30597Orientation.signs 1 0xa061))).map Grid.toRows)
private def box30597_5_gram10_run0 : Option (Grid 12) := box30597_5_gram10_run0Rows.map Grid.ofRows
private theorem box30597_5_gram10_run0_eq : (box30597_5_gram6_right.bind (run row30597Orientation.signs 1 0xa061)) = box30597_5_gram10_run0 := by decide +kernel

private theorem box30597_5_gram10_run : box30597_5_gram6_right.bind (run row30597Orientation.signs 1 0xa061) = box30597_5_gram10_run0 :=
  box30597_5_gram10_run0_eq

private def box30597_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram10_run0 0 0 1 2 (164939414423110) false).map Grid.toRows)
private def box30597_5_gram10_left : Option (Grid 12) := box30597_5_gram10_leftRows.map Grid.ofRows
private theorem box30597_5_gram10_left_eq : splitChild? row30597Orientation.signs box30597_5_gram10_run0 0 0 1 2 (164939414423110) false = box30597_5_gram10_left := by decide +kernel

private def box30597_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram10_run0 0 0 1 2 (164939414423110) true).map Grid.toRows)
private def box30597_5_gram10_right : Option (Grid 12) := box30597_5_gram10_rightRows.map Grid.ofRows
private theorem box30597_5_gram10_right_eq : splitChild? row30597Orientation.signs box30597_5_gram10_run0 0 0 1 2 (164939414423110) true = box30597_5_gram10_right := by decide +kernel

private def box30597_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram10_left.bind (run row30597Orientation.signs 31 0xa083806363a16371312063ba32bab371b7616351a370317073a8a37080757354b1a2a061a021537085a7a67573545471a751537053207152615270525021))).map Grid.toRows)
private def box30597_5_gram11_run0 : Option (Grid 12) := box30597_5_gram11_run0Rows.map Grid.ofRows
private theorem box30597_5_gram11_run0_eq : (box30597_5_gram10_left.bind (run row30597Orientation.signs 31 0xa083806363a16371312063ba32bab371b7616351a370317073a8a37080757354b1a2a061a021537085a7a67573545471a751537053207152615270525021)) = box30597_5_gram11_run0 := by decide +kernel

private theorem box30597_5_gram11_run : box30597_5_gram10_left.bind (run row30597Orientation.signs 31 0xa083806363a16371312063ba32bab371b7616351a370317073a8a37080757354b1a2a061a021537085a7a67573545471a751537053207152615270525021) = box30597_5_gram11_run0 :=
  box30597_5_gram11_run0_eq

def box30597_5_gram11 : Tree 12 := .close 31 0xa083806363a16371312063ba32bab371b7616351a370317073a8a37080757354b1a2a061a021537085a7a67573545471a751537053207152615270525021
private theorem box30597_5_gram11_checked : box30597_5_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram11_run (by decide +kernel)

private def box30597_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram10_right.bind (run row30597Orientation.signs 32 0xa32132a0a37073203120321032ba73a831a7a265a083b371a061a370317073a8a675a08370526052b76180615061a751a37081756175b1a2715270526052734242a1a321a0215021))).map Grid.toRows)
private def box30597_5_gram12_run0 : Option (Grid 12) := box30597_5_gram12_run0Rows.map Grid.ofRows
private theorem box30597_5_gram12_run0_eq : (box30597_5_gram10_right.bind (run row30597Orientation.signs 32 0xa32132a0a37073203120321032ba73a831a7a265a083b371a061a370317073a8a675a08370526052b76180615061a751a37081756175b1a2715270526052734242a1a321a0215021)) = box30597_5_gram12_run0 := by decide +kernel

private def box30597_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram12_run0.bind (run row30597Orientation.signs 4 0xa32132a0a3707320))).map Grid.toRows)
private def box30597_5_gram12_run32 : Option (Grid 12) := box30597_5_gram12_run32Rows.map Grid.ofRows
private theorem box30597_5_gram12_run32_eq : (box30597_5_gram12_run0.bind (run row30597Orientation.signs 4 0xa32132a0a3707320)) = box30597_5_gram12_run32 := by decide +kernel

private theorem box30597_5_gram12_run : box30597_5_gram10_right.bind (run row30597Orientation.signs 36 0xa32132a0a37073203120321032ba73a831a7a265a083b371a061a370317073a8a675a08370526052b76180615061a751a37081756175b1a2715270526052734242a1a321a0215021) = box30597_5_gram12_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xa32132a0a37073203120321032ba73a831a7a265a083b371a061a370317073a8a675a08370526052b76180615061a751a37081756175b1a2715270526052734242a1a321a0215021 box30597_5_gram12_run0_eq (box30597_5_gram12_run32_eq)

def box30597_5_gram12 : Tree 12 := .close 36 0xa32132a0a37073203120321032ba73a831a7a265a083b371a061a370317073a8a675a08370526052b76180615061a751a37081756175b1a2715270526052734242a1a321a0215021
private theorem box30597_5_gram12_checked : box30597_5_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram12_run (by decide +kernel)

def box30597_5_gram10 : Tree 12 := .split 1 0xa061 1 2 (164939414423110) box30597_5_gram11 box30597_5_gram12
private theorem box30597_5_gram10_checked : box30597_5_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram10_run box30597_5_gram10_left_eq box30597_5_gram10_right_eq box30597_5_gram11_checked box30597_5_gram12_checked

def box30597_5_gram6 : Tree 12 := .split 11 0xa265a4513120321085a7a6755471a751312061757152 1 10 (71757269004296) box30597_5_gram7 box30597_5_gram10
private theorem box30597_5_gram6_checked : box30597_5_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram6_run box30597_5_gram6_left_eq box30597_5_gram6_right_eq box30597_5_gram7_checked box30597_5_gram10_checked

def box30597_5_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (151876633373026) box30597_5_gram5 box30597_5_gram6
private theorem box30597_5_gram4_checked : box30597_5_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram4_run box30597_5_gram4_left_eq box30597_5_gram4_right_eq box30597_5_gram5_checked box30597_5_gram6_checked

private theorem box30597_5_gram13_run : box30597_5_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_5_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_5_gram3_right

private def box30597_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram3_right 0 0 1 2 (149304776197478) false).map Grid.toRows)
private def box30597_5_gram13_left : Option (Grid 12) := box30597_5_gram13_leftRows.map Grid.ofRows
private theorem box30597_5_gram13_left_eq : splitChild? row30597Orientation.signs box30597_5_gram3_right 0 0 1 2 (149304776197478) false = box30597_5_gram13_left := by decide +kernel

private def box30597_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram3_right 0 0 1 2 (149304776197478) true).map Grid.toRows)
private def box30597_5_gram13_right : Option (Grid 12) := box30597_5_gram13_rightRows.map Grid.ofRows
private theorem box30597_5_gram13_right_eq : splitChild? row30597Orientation.signs box30597_5_gram3_right 0 0 1 2 (149304776197478) true = box30597_5_gram13_right := by decide +kernel

private def box30597_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021))).map Grid.toRows)
private def box30597_5_gram14_run0 : Option (Grid 12) := box30597_5_gram14_run0Rows.map Grid.ofRows
private theorem box30597_5_gram14_run0_eq : (box30597_5_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021)) = box30597_5_gram14_run0 := by decide +kernel

private theorem box30597_5_gram14_run : box30597_5_gram13_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021) = box30597_5_gram14_run0 :=
  box30597_5_gram14_run0_eq

private def box30597_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram14_run0 0 0 1 10 (110113620311671) false).map Grid.toRows)
private def box30597_5_gram14_left : Option (Grid 12) := box30597_5_gram14_leftRows.map Grid.ofRows
private theorem box30597_5_gram14_left_eq : splitChild? row30597Orientation.signs box30597_5_gram14_run0 0 0 1 10 (110113620311671) false = box30597_5_gram14_left := by decide +kernel

private def box30597_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram14_run0 0 0 1 10 (110113620311671) true).map Grid.toRows)
private def box30597_5_gram14_right : Option (Grid 12) := box30597_5_gram14_rightRows.map Grid.ofRows
private theorem box30597_5_gram14_right_eq : splitChild? row30597Orientation.signs box30597_5_gram14_run0 0 0 1 10 (110113620311671) true = box30597_5_gram14_right := by decide +kernel

private def box30597_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621))).map Grid.toRows)
private def box30597_5_gram15_run0 : Option (Grid 12) := box30597_5_gram15_run0Rows.map Grid.ofRows
private theorem box30597_5_gram15_run0_eq : (box30597_5_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621)) = box30597_5_gram15_run0 := by decide +kernel

private theorem box30597_5_gram15_run : box30597_5_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621) = box30597_5_gram15_run0 :=
  box30597_5_gram15_run0_eq

private def box30597_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram15_run0 0 0 1 2 (134956066559620) false).map Grid.toRows)
private def box30597_5_gram15_left : Option (Grid 12) := box30597_5_gram15_leftRows.map Grid.ofRows
private theorem box30597_5_gram15_left_eq : splitChild? row30597Orientation.signs box30597_5_gram15_run0 0 0 1 2 (134956066559620) false = box30597_5_gram15_left := by decide +kernel

private def box30597_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram15_run0 0 0 1 2 (134956066559620) true).map Grid.toRows)
private def box30597_5_gram15_right : Option (Grid 12) := box30597_5_gram15_rightRows.map Grid.ofRows
private theorem box30597_5_gram15_right_eq : splitChild? row30597Orientation.signs box30597_5_gram15_run0 0 0 1 2 (134956066559620) true = box30597_5_gram15_right := by decide +kernel

private def box30597_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram15_left.bind (run row30597Orientation.signs 24 0xa0b6b094904191b74076a675647597b4b4a2b1a2a471b761b061a061a751a265a4b2b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_5_gram16_run0 : Option (Grid 12) := box30597_5_gram16_run0Rows.map Grid.ofRows
private theorem box30597_5_gram16_run0_eq : (box30597_5_gram15_left.bind (run row30597Orientation.signs 24 0xa0b6b094904191b74076a675647597b4b4a2b1a2a471b761b061a061a751a265a4b2b1a27152615270526052a6215021)) = box30597_5_gram16_run0 := by decide +kernel

private theorem box30597_5_gram16_run : box30597_5_gram15_left.bind (run row30597Orientation.signs 24 0xa0b6b094904191b74076a675647597b4b4a2b1a2a471b761b061a061a751a265a4b2b1a27152615270526052a6215021) = box30597_5_gram16_run0 :=
  box30597_5_gram16_run0_eq

def box30597_5_gram16 : Tree 12 := .close 24 0xa0b6b094904191b74076a675647597b4b4a2b1a2a471b761b061a061a751a265a4b2b1a27152615270526052a6215021
private theorem box30597_5_gram16_checked : box30597_5_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram16_run (by decide +kernel)

private def box30597_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram15_right.bind (run row30597Orientation.signs 28 0xa0b6b093b342904143b991b79174a061b3213120427597b4b4a2a47154714071b761b061a75132704075b1a2715261527052605250213210))).map Grid.toRows)
private def box30597_5_gram17_run0 : Option (Grid 12) := box30597_5_gram17_run0Rows.map Grid.ofRows
private theorem box30597_5_gram17_run0_eq : (box30597_5_gram15_right.bind (run row30597Orientation.signs 28 0xa0b6b093b342904143b991b79174a061b3213120427597b4b4a2a47154714071b761b061a75132704075b1a2715261527052605250213210)) = box30597_5_gram17_run0 := by decide +kernel

private theorem box30597_5_gram17_run : box30597_5_gram15_right.bind (run row30597Orientation.signs 28 0xa0b6b093b342904143b991b79174a061b3213120427597b4b4a2a47154714071b761b061a75132704075b1a2715261527052605250213210) = box30597_5_gram17_run0 :=
  box30597_5_gram17_run0_eq

def box30597_5_gram17 : Tree 12 := .close 28 0xa0b6b093b342904143b991b79174a061b3213120427597b4b4a2a47154714071b761b061a75132704075b1a2715261527052605250213210
private theorem box30597_5_gram17_checked : box30597_5_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram17_run (by decide +kernel)

def box30597_5_gram15 : Tree 12 := .split 5 0xa265a675a751a451a621 1 2 (134956066559620) box30597_5_gram16 box30597_5_gram17
private theorem box30597_5_gram15_checked : box30597_5_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram15_run box30597_5_gram15_left_eq box30597_5_gram15_right_eq box30597_5_gram16_checked box30597_5_gram17_checked

private def box30597_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram14_right.bind (run row30597Orientation.signs 1 0xa451))).map Grid.toRows)
private def box30597_5_gram18_run0 : Option (Grid 12) := box30597_5_gram18_run0Rows.map Grid.ofRows
private theorem box30597_5_gram18_run0_eq : (box30597_5_gram14_right.bind (run row30597Orientation.signs 1 0xa451)) = box30597_5_gram18_run0 := by decide +kernel

private theorem box30597_5_gram18_run : box30597_5_gram14_right.bind (run row30597Orientation.signs 1 0xa451) = box30597_5_gram18_run0 :=
  box30597_5_gram18_run0_eq

private def box30597_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram18_run0 0 0 1 2 (134956066559620) false).map Grid.toRows)
private def box30597_5_gram18_left : Option (Grid 12) := box30597_5_gram18_leftRows.map Grid.ofRows
private theorem box30597_5_gram18_left_eq : splitChild? row30597Orientation.signs box30597_5_gram18_run0 0 0 1 2 (134956066559620) false = box30597_5_gram18_left := by decide +kernel

private def box30597_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram18_run0 0 0 1 2 (134956066559620) true).map Grid.toRows)
private def box30597_5_gram18_right : Option (Grid 12) := box30597_5_gram18_rightRows.map Grid.ofRows
private theorem box30597_5_gram18_right_eq : splitChild? row30597Orientation.signs box30597_5_gram18_run0 0 0 1 2 (134956066559620) true = box30597_5_gram18_right := by decide +kernel

private def box30597_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79764b4a2b761b3213120407664754275b1a2a4715471a75132707152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_5_gram19_run0 : Option (Grid 12) := box30597_5_gram19_run0Rows.map Grid.ofRows
private theorem box30597_5_gram19_run0_eq : (box30597_5_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79764b4a2b761b3213120407664754275b1a2a4715471a75132707152615270526052a251a051a6215021)) = box30597_5_gram19_run0 := by decide +kernel

private theorem box30597_5_gram19_run : box30597_5_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79764b4a2b761b3213120407664754275b1a2a4715471a75132707152615270526052a251a051a6215021) = box30597_5_gram19_run0 :=
  box30597_5_gram19_run0_eq

def box30597_5_gram19 : Tree 12 := .close 27 0xa0b6b093b342904143b991b79764b4a2b761b3213120407664754275b1a2a4715471a75132707152615270526052a251a051a6215021
private theorem box30597_5_gram19_checked : box30597_5_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram19_run (by decide +kernel)

private def box30597_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram18_right.bind (run row30597Orientation.signs 32 0x51a0a120a0b6b093b342904143b991b79764b4a2a061b3213120a67564754275a47154714071b761a751a62132704075b1a27152615270526052a25150213210))).map Grid.toRows)
private def box30597_5_gram20_run0 : Option (Grid 12) := box30597_5_gram20_run0Rows.map Grid.ofRows
private theorem box30597_5_gram20_run0_eq : (box30597_5_gram18_right.bind (run row30597Orientation.signs 32 0x51a0a120a0b6b093b342904143b991b79764b4a2a061b3213120a67564754275a47154714071b761a751a62132704075b1a27152615270526052a25150213210)) = box30597_5_gram20_run0 := by decide +kernel

private theorem box30597_5_gram20_run : box30597_5_gram18_right.bind (run row30597Orientation.signs 32 0x51a0a120a0b6b093b342904143b991b79764b4a2a061b3213120a67564754275a47154714071b761a751a62132704075b1a27152615270526052a25150213210) = box30597_5_gram20_run0 :=
  box30597_5_gram20_run0_eq

def box30597_5_gram20 : Tree 12 := .close 32 0x51a0a120a0b6b093b342904143b991b79764b4a2a061b3213120a67564754275a47154714071b761a751a62132704075b1a27152615270526052a25150213210
private theorem box30597_5_gram20_checked : box30597_5_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram20_run (by decide +kernel)

def box30597_5_gram18 : Tree 12 := .split 1 0xa451 1 2 (134956066559620) box30597_5_gram19 box30597_5_gram20
private theorem box30597_5_gram18_checked : box30597_5_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram18_run box30597_5_gram18_left_eq box30597_5_gram18_right_eq box30597_5_gram19_checked box30597_5_gram20_checked

def box30597_5_gram14 : Tree 12 := .split 6 0x64525471b062715260525021 1 10 (110113620311671) box30597_5_gram15 box30597_5_gram18
private theorem box30597_5_gram14_checked : box30597_5_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram14_run box30597_5_gram14_left_eq box30597_5_gram14_right_eq box30597_5_gram15_checked box30597_5_gram18_checked

private def box30597_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram13_right.bind (run row30597Orientation.signs 6 0x312032106175b06271523120))).map Grid.toRows)
private def box30597_5_gram21_run0 : Option (Grid 12) := box30597_5_gram21_run0Rows.map Grid.ofRows
private theorem box30597_5_gram21_run0_eq : (box30597_5_gram13_right.bind (run row30597Orientation.signs 6 0x312032106175b06271523120)) = box30597_5_gram21_run0 := by decide +kernel

private theorem box30597_5_gram21_run : box30597_5_gram13_right.bind (run row30597Orientation.signs 6 0x312032106175b06271523120) = box30597_5_gram21_run0 :=
  box30597_5_gram21_run0_eq

private def box30597_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram21_run0 0 0 1 10 (110113620311671) false).map Grid.toRows)
private def box30597_5_gram21_left : Option (Grid 12) := box30597_5_gram21_leftRows.map Grid.ofRows
private theorem box30597_5_gram21_left_eq : splitChild? row30597Orientation.signs box30597_5_gram21_run0 0 0 1 10 (110113620311671) false = box30597_5_gram21_left := by decide +kernel

private def box30597_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram21_run0 0 0 1 10 (110113620311671) true).map Grid.toRows)
private def box30597_5_gram21_right : Option (Grid 12) := box30597_5_gram21_rightRows.map Grid.ofRows
private theorem box30597_5_gram21_right_eq : splitChild? row30597Orientation.signs box30597_5_gram21_run0 0 0 1 10 (110113620311671) true = box30597_5_gram21_right := by decide +kernel

private def box30597_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram21_left.bind (run row30597Orientation.signs 2 0xb761b1a2))).map Grid.toRows)
private def box30597_5_gram22_run0 : Option (Grid 12) := box30597_5_gram22_run0Rows.map Grid.ofRows
private theorem box30597_5_gram22_run0_eq : (box30597_5_gram21_left.bind (run row30597Orientation.signs 2 0xb761b1a2)) = box30597_5_gram22_run0 := by decide +kernel

private theorem box30597_5_gram22_run : box30597_5_gram21_left.bind (run row30597Orientation.signs 2 0xb761b1a2) = box30597_5_gram22_run0 :=
  box30597_5_gram22_run0_eq

private def box30597_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram22_run0 0 0 1 2 (163653485835336) false).map Grid.toRows)
private def box30597_5_gram22_left : Option (Grid 12) := box30597_5_gram22_leftRows.map Grid.ofRows
private theorem box30597_5_gram22_left_eq : splitChild? row30597Orientation.signs box30597_5_gram22_run0 0 0 1 2 (163653485835336) false = box30597_5_gram22_left := by decide +kernel

private def box30597_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram22_run0 0 0 1 2 (163653485835336) true).map Grid.toRows)
private def box30597_5_gram22_right : Option (Grid 12) := box30597_5_gram22_rightRows.map Grid.ofRows
private theorem box30597_5_gram22_right_eq : splitChild? row30597Orientation.signs box30597_5_gram22_run0 0 0 1 2 (163653485835336) true = box30597_5_gram22_right := by decide +kernel

private def box30597_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram22_left.bind (run row30597Orientation.signs 32 0x70b6b0939043b371b061b731312032ba43b973a8b4a2b1a2b371a370317073a8a265a471a061a4514051a370a67573545471b761a061a751a651537073205310b1a2b0727152615270526052a251a051a3215021))).map Grid.toRows)
private def box30597_5_gram23_run0 : Option (Grid 12) := box30597_5_gram23_run0Rows.map Grid.ofRows
private theorem box30597_5_gram23_run0_eq : (box30597_5_gram22_left.bind (run row30597Orientation.signs 32 0x70b6b0939043b371b061b731312032ba43b973a8b4a2b1a2b371a370317073a8a265a471a061a4514051a370a67573545471b761a061a751a651537073205310b1a2b0727152615270526052a251a051a3215021)) = box30597_5_gram23_run0 := by decide +kernel

private def box30597_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram23_run0.bind (run row30597Orientation.signs 10 0x70b6b0939043b371b061b731312032ba43b973a8))).map Grid.toRows)
private def box30597_5_gram23_run32 : Option (Grid 12) := box30597_5_gram23_run32Rows.map Grid.ofRows
private theorem box30597_5_gram23_run32_eq : (box30597_5_gram23_run0.bind (run row30597Orientation.signs 10 0x70b6b0939043b371b061b731312032ba43b973a8)) = box30597_5_gram23_run32 := by decide +kernel

private theorem box30597_5_gram23_run : box30597_5_gram22_left.bind (run row30597Orientation.signs 42 0x70b6b0939043b371b061b731312032ba43b973a8b4a2b1a2b371a370317073a8a265a471a061a4514051a370a67573545471b761a061a751a651537073205310b1a2b0727152615270526052a251a051a3215021) = box30597_5_gram23_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0x70b6b0939043b371b061b731312032ba43b973a8b4a2b1a2b371a370317073a8a265a471a061a4514051a370a67573545471b761a061a751a651537073205310b1a2b0727152615270526052a251a051a3215021 box30597_5_gram23_run0_eq (box30597_5_gram23_run32_eq)

def box30597_5_gram23 : Tree 12 := .close 42 0x70b6b0939043b371b061b731312032ba43b973a8b4a2b1a2b371a370317073a8a265a471a061a4514051a370a67573545471b761a061a751a651537073205310b1a2b0727152615270526052a251a051a3215021
private theorem box30597_5_gram23_checked : box30597_5_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram23_run (by decide +kernel)

private def box30597_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram22_right.bind (run row30597Orientation.signs 26 0xa0b6a675b083b871b371317073a881758075a37073a885a7b761a061a751a651a32132106175b1a2b072715270526052a2515021))).map Grid.toRows)
private def box30597_5_gram24_run0 : Option (Grid 12) := box30597_5_gram24_run0Rows.map Grid.ofRows
private theorem box30597_5_gram24_run0_eq : (box30597_5_gram22_right.bind (run row30597Orientation.signs 26 0xa0b6a675b083b871b371317073a881758075a37073a885a7b761a061a751a651a32132106175b1a2b072715270526052a2515021)) = box30597_5_gram24_run0 := by decide +kernel

private theorem box30597_5_gram24_run : box30597_5_gram22_right.bind (run row30597Orientation.signs 26 0xa0b6a675b083b871b371317073a881758075a37073a885a7b761a061a751a651a32132106175b1a2b072715270526052a2515021) = box30597_5_gram24_run0 :=
  box30597_5_gram24_run0_eq

def box30597_5_gram24 : Tree 12 := .close 26 0xa0b6a675b083b871b371317073a881758075a37073a885a7b761a061a751a651a32132106175b1a2b072715270526052a2515021
private theorem box30597_5_gram24_checked : box30597_5_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram24_run (by decide +kernel)

def box30597_5_gram22 : Tree 12 := .split 2 0xb761b1a2 1 2 (163653485835336) box30597_5_gram23 box30597_5_gram24
private theorem box30597_5_gram22_checked : box30597_5_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram22_run box30597_5_gram22_left_eq box30597_5_gram22_right_eq box30597_5_gram23_checked box30597_5_gram24_checked

private def box30597_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram21_right.bind (run row30597Orientation.signs 2 0xb7a2a751))).map Grid.toRows)
private def box30597_5_gram25_run0 : Option (Grid 12) := box30597_5_gram25_run0Rows.map Grid.ofRows
private theorem box30597_5_gram25_run0_eq : (box30597_5_gram21_right.bind (run row30597Orientation.signs 2 0xb7a2a751)) = box30597_5_gram25_run0 := by decide +kernel

private theorem box30597_5_gram25_run : box30597_5_gram21_right.bind (run row30597Orientation.signs 2 0xb7a2a751) = box30597_5_gram25_run0 :=
  box30597_5_gram25_run0_eq

private def box30597_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram25_run0 0 0 1 2 (163653485835336) false).map Grid.toRows)
private def box30597_5_gram25_left : Option (Grid 12) := box30597_5_gram25_leftRows.map Grid.ofRows
private theorem box30597_5_gram25_left_eq : splitChild? row30597Orientation.signs box30597_5_gram25_run0 0 0 1 2 (163653485835336) false = box30597_5_gram25_left := by decide +kernel

private def box30597_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_5_gram25_run0 0 0 1 2 (163653485835336) true).map Grid.toRows)
private def box30597_5_gram25_right : Option (Grid 12) := box30597_5_gram25_rightRows.map Grid.ofRows
private theorem box30597_5_gram25_right_eq : splitChild? row30597Orientation.signs box30597_5_gram25_run0 0 0 1 2 (163653485835336) true = box30597_5_gram25_right := by decide +kernel

private def box30597_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram25_left.bind (run row30597Orientation.signs 31 0xa0b6b083b871b3718061317073a881a78175a061a37085a7a67573545471b761a061a751a6515370531073a8b1a2b0727152615270526052a251a3215021))).map Grid.toRows)
private def box30597_5_gram26_run0 : Option (Grid 12) := box30597_5_gram26_run0Rows.map Grid.ofRows
private theorem box30597_5_gram26_run0_eq : (box30597_5_gram25_left.bind (run row30597Orientation.signs 31 0xa0b6b083b871b3718061317073a881a78175a061a37085a7a67573545471b761a061a751a6515370531073a8b1a2b0727152615270526052a251a3215021)) = box30597_5_gram26_run0 := by decide +kernel

private theorem box30597_5_gram26_run : box30597_5_gram25_left.bind (run row30597Orientation.signs 31 0xa0b6b083b871b3718061317073a881a78175a061a37085a7a67573545471b761a061a751a6515370531073a8b1a2b0727152615270526052a251a3215021) = box30597_5_gram26_run0 :=
  box30597_5_gram26_run0_eq

def box30597_5_gram26 : Tree 12 := .close 31 0xa0b6b083b871b3718061317073a881a78175a061a37085a7a67573545471b761a061a751a6515370531073a8b1a2b0727152615270526052a251a3215021
private theorem box30597_5_gram26_checked : box30597_5_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box30597_5_gram26_run (by decide +kernel)

private def box30597_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_5_gram25_right.bind (run row30597Orientation.signs 31 0xb2313170321031b7b17373b173813170816081a7a78581757354537085a77354705260525471b7615061a7515370532031206175b1a271527052a2515021))).map Grid.toRows)
private def box30597_5_gram27_run0 : Option (Grid 12) := box30597_5_gram27_run0Rows.map Grid.ofRows
private theorem box30597_5_gram27_run0_eq : (box30597_5_gram25_right.bind (run row30597Orientation.signs 31 0xb2313170321031b7b17373b173813170816081a7a78581757354537085a77354705260525471b7615061a7515370532031206175b1a271527052a2515021)) = box30597_5_gram27_run0 := by decide +kernel

private theorem box30597_5_gram27_run : box30597_5_gram25_right.bind (run row30597Orientation.signs 31 0xb2313170321031b7b17373b173813170816081a7a78581757354537085a77354705260525471b7615061a7515370532031206175b1a271527052a2515021) = box30597_5_gram27_run0 :=
  box30597_5_gram27_run0_eq

def box30597_5_gram27 : Tree 12 := .close 31 0xb2313170321031b7b17373b173813170816081a7a78581757354537085a77354705260525471b7615061a7515370532031206175b1a271527052a2515021
private theorem box30597_5_gram27_checked : box30597_5_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box30597_5_gram27_run (by decide +kernel)

def box30597_5_gram25 : Tree 12 := .split 2 0xb7a2a751 1 2 (163653485835336) box30597_5_gram26 box30597_5_gram27
private theorem box30597_5_gram25_checked : box30597_5_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram25_run box30597_5_gram25_left_eq box30597_5_gram25_right_eq box30597_5_gram26_checked box30597_5_gram27_checked

def box30597_5_gram21 : Tree 12 := .split 6 0x312032106175b06271523120 1 10 (110113620311671) box30597_5_gram22 box30597_5_gram25
private theorem box30597_5_gram21_checked : box30597_5_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram21_run box30597_5_gram21_left_eq box30597_5_gram21_right_eq box30597_5_gram22_checked box30597_5_gram25_checked

def box30597_5_gram13 : Tree 12 := .split 0 0x0 1 2 (149304776197478) box30597_5_gram14 box30597_5_gram21
private theorem box30597_5_gram13_checked : box30597_5_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram13_run box30597_5_gram13_left_eq box30597_5_gram13_right_eq box30597_5_gram14_checked box30597_5_gram21_checked

def box30597_5_gram3 : Tree 12 := .split 1 0x3210 1 10 (90935444657984) box30597_5_gram4 box30597_5_gram13
private theorem box30597_5_gram3_checked : box30597_5_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_5_gram3_run box30597_5_gram3_left_eq box30597_5_gram3_right_eq box30597_5_gram4_checked box30597_5_gram13_checked

def box30597_5_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (120607356921762) box30597_5_gram2 box30597_5_gram3
theorem box30597_5_gram1_checked : box30597_5_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_5_gram1_run box30597_5_gram1_left_eq box30597_5_gram1_right_eq box30597_5_gram2_checked box30597_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
