module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21980_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21980_5_start : Option (Grid 12) := box21980_5_startRows.map Grid.ofRows
private theorem box21980_5_start_eq : (some (angleStart row21980Pattern row21980Cuts (206743370393976, 207112806300908))) = box21980_5_start := by decide +kernel

private def box21980_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_start.bind (run row21980Orientation.signs 7 0x2153738561857490946021303210))).map Grid.toRows)
private def box21980_5_gram0_run0 : Option (Grid 12) := box21980_5_gram0_run0Rows.map Grid.ofRows
private theorem box21980_5_gram0_run0_eq : (box21980_5_start.bind (run row21980Orientation.signs 7 0x2153738561857490946021303210)) = box21980_5_gram0_run0 := by decide +kernel

private theorem box21980_5_gram0_run : box21980_5_start.bind (run row21980Orientation.signs 7 0x2153738561857490946021303210) = box21980_5_gram0_run0 :=
  box21980_5_gram0_run0_eq

private def box21980_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram0_run0 0 0 1 6 (-97788117377892) false).map Grid.toRows)
private def box21980_5_gram0_left : Option (Grid 12) := box21980_5_gram0_leftRows.map Grid.ofRows
private theorem box21980_5_gram0_left_eq : splitChild? row21980Orientation.signs box21980_5_gram0_run0 0 0 1 6 (-97788117377892) false = box21980_5_gram0_left := by decide +kernel

private def box21980_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram0_run0 0 0 1 6 (-97788117377892) true).map Grid.toRows)
private def box21980_5_gram0_right : Option (Grid 12) := box21980_5_gram0_rightRows.map Grid.ofRows
private theorem box21980_5_gram0_right_eq : splitChild? row21980Orientation.signs box21980_5_gram0_run0 0 0 1 6 (-97788117377892) true = box21980_5_gram0_right := by decide +kernel

private def box21980_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram0_left.bind (run row21980Orientation.signs 7 0x2130321021532130321021533210))).map Grid.toRows)
private def box21980_5_gram1_run0 : Option (Grid 12) := box21980_5_gram1_run0Rows.map Grid.ofRows
private theorem box21980_5_gram1_run0_eq : (box21980_5_gram0_left.bind (run row21980Orientation.signs 7 0x2130321021532130321021533210)) = box21980_5_gram1_run0 := by decide +kernel

private theorem box21980_5_gram1_run : box21980_5_gram0_left.bind (run row21980Orientation.signs 7 0x2130321021532130321021533210) = box21980_5_gram1_run0 :=
  box21980_5_gram1_run0_eq

private def box21980_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram1_run0 0 0 1 6 (-135566658867792) false).map Grid.toRows)
private def box21980_5_gram1_left : Option (Grid 12) := box21980_5_gram1_leftRows.map Grid.ofRows
private theorem box21980_5_gram1_left_eq : splitChild? row21980Orientation.signs box21980_5_gram1_run0 0 0 1 6 (-135566658867792) false = box21980_5_gram1_left := by decide +kernel

private def box21980_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram1_run0 0 0 1 6 (-135566658867792) true).map Grid.toRows)
private def box21980_5_gram1_right : Option (Grid 12) := box21980_5_gram1_rightRows.map Grid.ofRows
private theorem box21980_5_gram1_right_eq : splitChild? row21980Orientation.signs box21980_5_gram1_run0 0 0 1 6 (-135566658867792) true = box21980_5_gram1_right := by decide +kernel

private def box21980_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram1_left.bind (run row21980Orientation.signs 23 0x63b9b365b693b35253616531321063b9b396b26521536372b352b6413210b1a5b265a1652165a16465816351b641))).map Grid.toRows)
private def box21980_5_gram2_run0 : Option (Grid 12) := box21980_5_gram2_run0Rows.map Grid.ofRows
private theorem box21980_5_gram2_run0_eq : (box21980_5_gram1_left.bind (run row21980Orientation.signs 23 0x63b9b365b693b35253616531321063b9b396b26521536372b352b6413210b1a5b265a1652165a16465816351b641)) = box21980_5_gram2_run0 := by decide +kernel

private theorem box21980_5_gram2_run : box21980_5_gram1_left.bind (run row21980Orientation.signs 23 0x63b9b365b693b35253616531321063b9b396b26521536372b352b6413210b1a5b265a1652165a16465816351b641) = box21980_5_gram2_run0 :=
  box21980_5_gram2_run0_eq

def box21980_5_gram2 : Tree 12 := .close 23 0x63b9b365b693b35253616531321063b9b396b26521536372b352b6413210b1a5b265a1652165a16465816351b641
private theorem box21980_5_gram2_checked : box21980_5_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box21980_5_gram2_run (by decide +kernel)

private def box21980_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram1_right.bind (run row21980Orientation.signs 1 0xb641))).map Grid.toRows)
private def box21980_5_gram3_run0 : Option (Grid 12) := box21980_5_gram3_run0Rows.map Grid.ofRows
private theorem box21980_5_gram3_run0_eq : (box21980_5_gram1_right.bind (run row21980Orientation.signs 1 0xb641)) = box21980_5_gram3_run0 := by decide +kernel

private theorem box21980_5_gram3_run : box21980_5_gram1_right.bind (run row21980Orientation.signs 1 0xb641) = box21980_5_gram3_run0 :=
  box21980_5_gram3_run0_eq

private def box21980_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram3_run0 0 0 1 2 (82735117237516) false).map Grid.toRows)
private def box21980_5_gram3_left : Option (Grid 12) := box21980_5_gram3_leftRows.map Grid.ofRows
private theorem box21980_5_gram3_left_eq : splitChild? row21980Orientation.signs box21980_5_gram3_run0 0 0 1 2 (82735117237516) false = box21980_5_gram3_left := by decide +kernel

private def box21980_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram3_run0 0 0 1 2 (82735117237516) true).map Grid.toRows)
private def box21980_5_gram3_right : Option (Grid 12) := box21980_5_gram3_rightRows.map Grid.ofRows
private theorem box21980_5_gram3_right_eq : splitChild? row21980Orientation.signs box21980_5_gram3_run0 0 0 1 2 (82735117237516) true = box21980_5_gram3_right := by decide +kernel

private def box21980_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram3_left.bind (run row21980Orientation.signs 21 0x63b97362b352b251603163b9b1a5b352a152b052a2b56372b251b641532150213210b1a521a5a152a142))).map Grid.toRows)
private def box21980_5_gram4_run0 : Option (Grid 12) := box21980_5_gram4_run0Rows.map Grid.ofRows
private theorem box21980_5_gram4_run0_eq : (box21980_5_gram3_left.bind (run row21980Orientation.signs 21 0x63b97362b352b251603163b9b1a5b352a152b052a2b56372b251b641532150213210b1a521a5a152a142)) = box21980_5_gram4_run0 := by decide +kernel

private theorem box21980_5_gram4_run : box21980_5_gram3_left.bind (run row21980Orientation.signs 21 0x63b97362b352b251603163b9b1a5b352a152b052a2b56372b251b641532150213210b1a521a5a152a142) = box21980_5_gram4_run0 :=
  box21980_5_gram4_run0_eq

private def box21980_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram4_run0 0 0 1 6 (-116677388122842) false).map Grid.toRows)
private def box21980_5_gram4_left : Option (Grid 12) := box21980_5_gram4_leftRows.map Grid.ofRows
private theorem box21980_5_gram4_left_eq : splitChild? row21980Orientation.signs box21980_5_gram4_run0 0 0 1 6 (-116677388122842) false = box21980_5_gram4_left := by decide +kernel

private def box21980_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram4_run0 0 0 1 6 (-116677388122842) true).map Grid.toRows)
private def box21980_5_gram4_right : Option (Grid 12) := box21980_5_gram4_rightRows.map Grid.ofRows
private theorem box21980_5_gram4_right_eq : splitChild? row21980Orientation.signs box21980_5_gram4_run0 0 0 1 6 (-116677388122842) true = box21980_5_gram4_right := by decide +kernel

private def box21980_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram4_left.bind (run row21980Orientation.signs 32 0x804384a243a2a3824360a24063b9b3a8a0868276b8a58675b86580658563426380638653a34253614361a0514051a641653154316031b690436063b98675753240b1546143616351b6416531))).map Grid.toRows)
private def box21980_5_gram5_run0 : Option (Grid 12) := box21980_5_gram5_run0Rows.map Grid.ofRows
private theorem box21980_5_gram5_run0_eq : (box21980_5_gram4_left.bind (run row21980Orientation.signs 32 0x804384a243a2a3824360a24063b9b3a8a0868276b8a58675b86580658563426380638653a34253614361a0514051a641653154316031b690436063b98675753240b1546143616351b6416531)) = box21980_5_gram5_run0 := by decide +kernel

private def box21980_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram5_run0.bind (run row21980Orientation.signs 6 0x804384a243a2a3824360a240))).map Grid.toRows)
private def box21980_5_gram5_run32 : Option (Grid 12) := box21980_5_gram5_run32Rows.map Grid.ofRows
private theorem box21980_5_gram5_run32_eq : (box21980_5_gram5_run0.bind (run row21980Orientation.signs 6 0x804384a243a2a3824360a240)) = box21980_5_gram5_run32 := by decide +kernel

private theorem box21980_5_gram5_run : box21980_5_gram4_left.bind (run row21980Orientation.signs 38 0x804384a243a2a3824360a24063b9b3a8a0868276b8a58675b86580658563426380638653a34253614361a0514051a641653154316031b690436063b98675753240b1546143616351b6416531) = box21980_5_gram5_run32 :=
  run_from_eq row21980Orientation.signs 32 6 0x804384a243a2a3824360a24063b9b3a8a0868276b8a58675b86580658563426380638653a34253614361a0514051a641653154316031b690436063b98675753240b1546143616351b6416531 box21980_5_gram5_run0_eq (box21980_5_gram5_run32_eq)

def box21980_5_gram5 : Tree 12 := .close 38 0x804384a243a2a3824360a24063b9b3a8a0868276b8a58675b86580658563426380638653a34253614361a0514051a641653154316031b690436063b98675753240b1546143616351b6416531
private theorem box21980_5_gram5_checked : box21980_5_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box21980_5_gram5_run (by decide +kernel)

private def box21980_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram4_right.bind (run row21980Orientation.signs 5 0x61b9b6939163b6416310))).map Grid.toRows)
private def box21980_5_gram6_run0 : Option (Grid 12) := box21980_5_gram6_run0Rows.map Grid.ofRows
private theorem box21980_5_gram6_run0_eq : (box21980_5_gram4_right.bind (run row21980Orientation.signs 5 0x61b9b6939163b6416310)) = box21980_5_gram6_run0 := by decide +kernel

private theorem box21980_5_gram6_run : box21980_5_gram4_right.bind (run row21980Orientation.signs 5 0x61b9b6939163b6416310) = box21980_5_gram6_run0 :=
  box21980_5_gram6_run0_eq

def box21980_5_gram6 : Tree 12 := .close 5 0x61b9b6939163b6416310
private theorem box21980_5_gram6_checked : box21980_5_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box21980_5_gram6_run (by decide +kernel)

def box21980_5_gram4 : Tree 12 := .split 21 0x63b97362b352b251603163b9b1a5b352a152b052a2b56372b251b641532150213210b1a521a5a152a142 1 6 (-116677388122842) box21980_5_gram5 box21980_5_gram6
private theorem box21980_5_gram4_checked : box21980_5_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box21980_5_gram4_run box21980_5_gram4_left_eq box21980_5_gram4_right_eq box21980_5_gram5_checked box21980_5_gram6_checked

private def box21980_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram3_right.bind (run row21980Orientation.signs 32 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b35265325432436140516031542153214321502194b0b6909460b640b240213074207120321063b95476b094b352b0526532405154219460b640b24021307420321063b95476b09471646372b35265324051b24154215321b0215021946021307420321063b9b096b352b052703240516541b24154215021213032105431432121303210))).map Grid.toRows)
private def box21980_5_gram7_run0 : Option (Grid 12) := box21980_5_gram7_run0Rows.map Grid.ofRows
private theorem box21980_5_gram7_run0_eq : (box21980_5_gram3_right.bind (run row21980Orientation.signs 32 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b35265325432436140516031542153214321502194b0b6909460b640b240213074207120321063b95476b094b352b0526532405154219460b640b24021307420321063b95476b09471646372b35265324051b24154215321b0215021946021307420321063b9b096b352b052703240516541b24154215021213032105431432121303210)) = box21980_5_gram7_run0 := by decide +kernel

private def box21980_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram7_run0.bind (run row21980Orientation.signs 32 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b35265325432436140516031542153214321502194b0b6909460b640b240213074207120321063b95476b094b352b0526532405154219460b640b24021307420321063b9))).map Grid.toRows)
private def box21980_5_gram7_run32 : Option (Grid 12) := box21980_5_gram7_run32Rows.map Grid.ofRows
private theorem box21980_5_gram7_run32_eq : (box21980_5_gram7_run0.bind (run row21980Orientation.signs 32 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b35265325432436140516031542153214321502194b0b6909460b640b240213074207120321063b95476b094b352b0526532405154219460b640b24021307420321063b9)) = box21980_5_gram7_run32 := by decide +kernel

private def box21980_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram7_run32.bind (run row21980Orientation.signs 32 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b3526532))).map Grid.toRows)
private def box21980_5_gram7_run64 : Option (Grid 12) := box21980_5_gram7_run64Rows.map Grid.ofRows
private theorem box21980_5_gram7_run64_eq : (box21980_5_gram7_run32.bind (run row21980Orientation.signs 32 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b3526532)) = box21980_5_gram7_run64 := by decide +kernel

private def box21980_5_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram7_run64.bind (run row21980Orientation.signs 32 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765))).map Grid.toRows)
private def box21980_5_gram7_run96 : Option (Grid 12) := box21980_5_gram7_run96Rows.map Grid.ofRows
private theorem box21980_5_gram7_run96_eq : (box21980_5_gram7_run64.bind (run row21980Orientation.signs 32 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765)) = box21980_5_gram7_run96 := by decide +kernel

private def box21980_5_gram7_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram7_run96.bind (run row21980Orientation.signs 10 0xb094b0649064904343a2a382405194b0b690b490))).map Grid.toRows)
private def box21980_5_gram7_run128 : Option (Grid 12) := box21980_5_gram7_run128Rows.map Grid.ofRows
private theorem box21980_5_gram7_run128_eq : (box21980_5_gram7_run96.bind (run row21980Orientation.signs 10 0xb094b0649064904343a2a382405194b0b690b490)) = box21980_5_gram7_run128 := by decide +kernel

private theorem box21980_5_gram7_run : box21980_5_gram3_right.bind (run row21980Orientation.signs 138 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b35265325432436140516031542153214321502194b0b6909460b640b240213074207120321063b95476b094b352b0526532405154219460b640b24021307420321063b95476b09471646372b35265324051b24154215321b0215021946021307420321063b9b096b352b052703240516541b24154215021213032105431432121303210) = box21980_5_gram7_run128 :=
  run_from_eq row21980Orientation.signs 32 106 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b35265325432436140516031542153214321502194b0b6909460b640b240213074207120321063b95476b094b352b0526532405154219460b640b24021307420321063b95476b09471646372b35265324051b24154215321b0215021946021307420321063b9b096b352b052703240516541b24154215021213032105431432121303210 box21980_5_gram7_run0_eq (run_from_eq row21980Orientation.signs 32 74 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b35265325432436140516031542153214321502194b0b6909460b640b240213074207120321063b95476b094b352b0526532405154219460b640b24021307420321063b9 box21980_5_gram7_run32_eq (run_from_eq row21980Orientation.signs 32 42 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b3526532 box21980_5_gram7_run64_eq (run_from_eq row21980Orientation.signs 32 10 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765 box21980_5_gram7_run96_eq (box21980_5_gram7_run128_eq))))

def box21980_5_gram7 : Tree 12 := .close 138 0xb094b0649064904343a2a382405194b0b690b4909460436054ba63b95476b065b0948273426390437362b3527532653274b1537140514321502194b0b690b49094604360b64021307120b210321063b95476b765b065b094904363727362b352753265325432713274b140516031502194b0b69094604360b640b2402130321063b95476b765b065b0949043b7627362b35265325432436140516031542153214321502194b0b6909460b640b240213074207120321063b95476b094b352b0526532405154219460b640b24021307420321063b95476b09471646372b35265324051b24154215321b0215021946021307420321063b9b096b352b052703240516541b24154215021213032105431432121303210
private theorem box21980_5_gram7_checked : box21980_5_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box21980_5_gram7_run (by decide +kernel)

def box21980_5_gram3 : Tree 12 := .split 1 0xb641 1 2 (82735117237516) box21980_5_gram4 box21980_5_gram7
private theorem box21980_5_gram3_checked : box21980_5_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_5_gram3_run box21980_5_gram3_left_eq box21980_5_gram3_right_eq box21980_5_gram4_checked box21980_5_gram7_checked

def box21980_5_gram1 : Tree 12 := .split 7 0x2130321021532130321021533210 1 6 (-135566658867792) box21980_5_gram2 box21980_5_gram3
private theorem box21980_5_gram1_checked : box21980_5_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_5_gram1_run box21980_5_gram1_left_eq box21980_5_gram1_right_eq box21980_5_gram2_checked box21980_5_gram3_checked

private def box21980_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21980_5_gram8_run0 : Option (Grid 12) := box21980_5_gram8_run0Rows.map Grid.ofRows
private theorem box21980_5_gram8_run0_eq : (box21980_5_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box21980_5_gram8_run0 := by decide +kernel

private theorem box21980_5_gram8_run : box21980_5_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box21980_5_gram8_run0 :=
  box21980_5_gram8_run0_eq

private def box21980_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram8_run0 0 0 1 6 (-60009575887992) false).map Grid.toRows)
private def box21980_5_gram8_left : Option (Grid 12) := box21980_5_gram8_leftRows.map Grid.ofRows
private theorem box21980_5_gram8_left_eq : splitChild? row21980Orientation.signs box21980_5_gram8_run0 0 0 1 6 (-60009575887992) false = box21980_5_gram8_left := by decide +kernel

private def box21980_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram8_run0 0 0 1 6 (-60009575887992) true).map Grid.toRows)
private def box21980_5_gram8_right : Option (Grid 12) := box21980_5_gram8_rightRows.map Grid.ofRows
private theorem box21980_5_gram8_right_eq : splitChild? row21980Orientation.signs box21980_5_gram8_run0 0 0 1 6 (-60009575887992) true = box21980_5_gram8_right := by decide +kernel

private def box21980_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram8_left.bind (run row21980Orientation.signs 2 0x71646310))).map Grid.toRows)
private def box21980_5_gram9_run0 : Option (Grid 12) := box21980_5_gram9_run0Rows.map Grid.ofRows
private theorem box21980_5_gram9_run0_eq : (box21980_5_gram8_left.bind (run row21980Orientation.signs 2 0x71646310)) = box21980_5_gram9_run0 := by decide +kernel

private theorem box21980_5_gram9_run : box21980_5_gram8_left.bind (run row21980Orientation.signs 2 0x71646310) = box21980_5_gram9_run0 :=
  box21980_5_gram9_run0_eq

private def box21980_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram9_run0 0 0 1 2 (82735117237516) false).map Grid.toRows)
private def box21980_5_gram9_left : Option (Grid 12) := box21980_5_gram9_leftRows.map Grid.ofRows
private theorem box21980_5_gram9_left_eq : splitChild? row21980Orientation.signs box21980_5_gram9_run0 0 0 1 2 (82735117237516) false = box21980_5_gram9_left := by decide +kernel

private def box21980_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram9_run0 0 0 1 2 (82735117237516) true).map Grid.toRows)
private def box21980_5_gram9_right : Option (Grid 12) := box21980_5_gram9_rightRows.map Grid.ofRows
private theorem box21980_5_gram9_right_eq : splitChild? row21980Orientation.signs box21980_5_gram9_run0 0 0 1 2 (82735117237516) true = box21980_5_gram9_right := by decide +kernel

private def box21980_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram9_left.bind (run row21980Orientation.signs 8 0x71627132613232613251634143217120))).map Grid.toRows)
private def box21980_5_gram10_run0 : Option (Grid 12) := box21980_5_gram10_run0Rows.map Grid.ofRows
private theorem box21980_5_gram10_run0_eq : (box21980_5_gram9_left.bind (run row21980Orientation.signs 8 0x71627132613232613251634143217120)) = box21980_5_gram10_run0 := by decide +kernel

private theorem box21980_5_gram10_run : box21980_5_gram9_left.bind (run row21980Orientation.signs 8 0x71627132613232613251634143217120) = box21980_5_gram10_run0 :=
  box21980_5_gram10_run0_eq

def box21980_5_gram10 : Tree 12 := .close 8 0x71627132613232613251634143217120
private theorem box21980_5_gram10_checked : box21980_5_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box21980_5_gram10_run (by decide +kernel)

private def box21980_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram9_right.bind (run row21980Orientation.signs 23 0x9460b352b0524051b241603154214321502121303210213032106341432121303210213032105432432121303210))).map Grid.toRows)
private def box21980_5_gram11_run0 : Option (Grid 12) := box21980_5_gram11_run0Rows.map Grid.ofRows
private theorem box21980_5_gram11_run0_eq : (box21980_5_gram9_right.bind (run row21980Orientation.signs 23 0x9460b352b0524051b241603154214321502121303210213032106341432121303210213032105432432121303210)) = box21980_5_gram11_run0 := by decide +kernel

private theorem box21980_5_gram11_run : box21980_5_gram9_right.bind (run row21980Orientation.signs 23 0x9460b352b0524051b241603154214321502121303210213032106341432121303210213032105432432121303210) = box21980_5_gram11_run0 :=
  box21980_5_gram11_run0_eq

private def box21980_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram11_run0 0 0 1 6 (-78898846632942) false).map Grid.toRows)
private def box21980_5_gram11_left : Option (Grid 12) := box21980_5_gram11_leftRows.map Grid.ofRows
private theorem box21980_5_gram11_left_eq : splitChild? row21980Orientation.signs box21980_5_gram11_run0 0 0 1 6 (-78898846632942) false = box21980_5_gram11_left := by decide +kernel

private def box21980_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_5_gram11_run0 0 0 1 6 (-78898846632942) true).map Grid.toRows)
private def box21980_5_gram11_right : Option (Grid 12) := box21980_5_gram11_rightRows.map Grid.ofRows
private theorem box21980_5_gram11_right_eq : splitChild? row21980Orientation.signs box21980_5_gram11_run0 0 0 1 6 (-78898846632942) true = box21980_5_gram11_right := by decide +kernel

private def box21980_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram11_left.bind (run row21980Orientation.signs 17 0x63b9b352b640b2406310b094904360314031946063b9b09690434361b64160316310))).map Grid.toRows)
private def box21980_5_gram12_run0 : Option (Grid 12) := box21980_5_gram12_run0Rows.map Grid.ofRows
private theorem box21980_5_gram12_run0_eq : (box21980_5_gram11_left.bind (run row21980Orientation.signs 17 0x63b9b352b640b2406310b094904360314031946063b9b09690434361b64160316310)) = box21980_5_gram12_run0 := by decide +kernel

private theorem box21980_5_gram12_run : box21980_5_gram11_left.bind (run row21980Orientation.signs 17 0x63b9b352b640b2406310b094904360314031946063b9b09690434361b64160316310) = box21980_5_gram12_run0 :=
  box21980_5_gram12_run0_eq

def box21980_5_gram12 : Tree 12 := .close 17 0x63b9b352b640b2406310b094904360314031946063b9b09690434361b64160316310
private theorem box21980_5_gram12_checked : box21980_5_gram12.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box21980_5_gram12_run (by decide +kernel)

private def box21980_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram11_right.bind (run row21980Orientation.signs 2 0x64316321))).map Grid.toRows)
private def box21980_5_gram13_run0 : Option (Grid 12) := box21980_5_gram13_run0Rows.map Grid.ofRows
private theorem box21980_5_gram13_run0_eq : (box21980_5_gram11_right.bind (run row21980Orientation.signs 2 0x64316321)) = box21980_5_gram13_run0 := by decide +kernel

private theorem box21980_5_gram13_run : box21980_5_gram11_right.bind (run row21980Orientation.signs 2 0x64316321) = box21980_5_gram13_run0 :=
  box21980_5_gram13_run0_eq

def box21980_5_gram13 : Tree 12 := .close 2 0x64316321
private theorem box21980_5_gram13_checked : box21980_5_gram13.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box21980_5_gram13_run (by decide +kernel)

def box21980_5_gram11 : Tree 12 := .split 23 0x9460b352b0524051b241603154214321502121303210213032106341432121303210213032105432432121303210 1 6 (-78898846632942) box21980_5_gram12 box21980_5_gram13
private theorem box21980_5_gram11_checked : box21980_5_gram11.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box21980_5_gram11_run box21980_5_gram11_left_eq box21980_5_gram11_right_eq box21980_5_gram12_checked box21980_5_gram13_checked

def box21980_5_gram9 : Tree 12 := .split 2 0x71646310 1 2 (82735117237516) box21980_5_gram10 box21980_5_gram11
private theorem box21980_5_gram9_checked : box21980_5_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box21980_5_gram9_run box21980_5_gram9_left_eq box21980_5_gram9_right_eq box21980_5_gram10_checked box21980_5_gram11_checked

private def box21980_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_5_gram8_right.bind (run row21980Orientation.signs 4 0x6287826186316310))).map Grid.toRows)
private def box21980_5_gram14_run0 : Option (Grid 12) := box21980_5_gram14_run0Rows.map Grid.ofRows
private theorem box21980_5_gram14_run0_eq : (box21980_5_gram8_right.bind (run row21980Orientation.signs 4 0x6287826186316310)) = box21980_5_gram14_run0 := by decide +kernel

private theorem box21980_5_gram14_run : box21980_5_gram8_right.bind (run row21980Orientation.signs 4 0x6287826186316310) = box21980_5_gram14_run0 :=
  box21980_5_gram14_run0_eq

def box21980_5_gram14 : Tree 12 := .close 4 0x6287826186316310
private theorem box21980_5_gram14_checked : box21980_5_gram14.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box21980_5_gram14_run (by decide +kernel)

def box21980_5_gram8 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 1 6 (-60009575887992) box21980_5_gram9 box21980_5_gram14
private theorem box21980_5_gram8_checked : box21980_5_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_5_gram8_run box21980_5_gram8_left_eq box21980_5_gram8_right_eq box21980_5_gram9_checked box21980_5_gram14_checked

def box21980_5_gram0 : Tree 12 := .split 7 0x2153738561857490946021303210 1 6 (-97788117377892) box21980_5_gram1 box21980_5_gram8
private theorem box21980_5_gram0_checked : box21980_5_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_5_start = true :=
  Tree.checkToFrom_split_eq box21980_5_gram0_run box21980_5_gram0_left_eq box21980_5_gram0_right_eq box21980_5_gram1_checked box21980_5_gram8_checked

def box21980_5 : CoherenceTree 12 := .box box21980_5_gram0

theorem box21980_5_checked : box21980_5.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21980_5_gram0)
    box21980_5_start_eq box21980_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
