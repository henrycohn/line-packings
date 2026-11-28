module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box21897_2_start : Option (Grid 12) := box21897_2_startRows.map Grid.ofRows
private theorem box21897_2_start_eq : (some (angleStart row21897Pattern row21897Cuts (204526754952379, 204896190859312))) = box21897_2_start := by decide +kernel

private def box21897_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_start.bind (run row21897Orientation.signs 17 0x21303210215321303210738521532130321021532130321080515021946021303210))).map Grid.toRows)
private def box21897_2_gram0_run0 : Option (Grid 12) := box21897_2_gram0_run0Rows.map Grid.ofRows
private theorem box21897_2_gram0_run0_eq : (box21897_2_start.bind (run row21897Orientation.signs 17 0x21303210215321303210738521532130321021532130321080515021946021303210)) = box21897_2_gram0_run0 := by decide +kernel

private theorem box21897_2_gram0_run : box21897_2_start.bind (run row21897Orientation.signs 17 0x21303210215321303210738521532130321021532130321080515021946021303210) = box21897_2_gram0_run0 :=
  box21897_2_gram0_run0_eq

private def box21897_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_2_gram0_run0 0 0 3 10 (-104912912225087) false).map Grid.toRows)
private def box21897_2_gram0_left : Option (Grid 12) := box21897_2_gram0_leftRows.map Grid.ofRows
private theorem box21897_2_gram0_left_eq : splitChild? row21897Orientation.signs box21897_2_gram0_run0 0 0 3 10 (-104912912225087) false = box21897_2_gram0_left := by decide +kernel

private def box21897_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_2_gram0_run0 0 0 3 10 (-104912912225087) true).map Grid.toRows)
private def box21897_2_gram0_right : Option (Grid 12) := box21897_2_gram0_rightRows.map Grid.ofRows
private theorem box21897_2_gram0_right_eq : splitChild? row21897Orientation.signs box21897_2_gram0_run0 0 0 3 10 (-104912912225087) true = box21897_2_gram0_right := by decide +kernel

private def box21897_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram0_left.bind (run row21897Orientation.signs 32 0x30a6a396a096a9b563959563637276526532321095ba63b9a9b521a565a36372b352a352a132b2a1a960b6402130321095baa9b521a5a152b05276427532a132a032b2a15021a9602130321095ba73a821a5a08342734253a352a152a132a032a9602130321073a821a554a3a083a74343a2a132a03221303210))).map Grid.toRows)
private def box21897_2_gram1_run0 : Option (Grid 12) := box21897_2_gram1_run0Rows.map Grid.ofRows
private theorem box21897_2_gram1_run0_eq : (box21897_2_gram0_left.bind (run row21897Orientation.signs 32 0x30a6a396a096a9b563959563637276526532321095ba63b9a9b521a565a36372b352a352a132b2a1a960b6402130321095baa9b521a5a152b05276427532a132a032b2a15021a9602130321095ba73a821a5a08342734253a352a152a132a032a9602130321073a821a554a3a083a74343a2a132a03221303210)) = box21897_2_gram1_run0 := by decide +kernel

private def box21897_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram1_run0.bind (run row21897Orientation.signs 29 0x30a6a396a096a9b563959563637276526532321095ba63b9a9b521a565a36372b352a352a132b2a1a960b6402130321095baa9b521a5a152b052))).map Grid.toRows)
private def box21897_2_gram1_run32 : Option (Grid 12) := box21897_2_gram1_run32Rows.map Grid.ofRows
private theorem box21897_2_gram1_run32_eq : (box21897_2_gram1_run0.bind (run row21897Orientation.signs 29 0x30a6a396a096a9b563959563637276526532321095ba63b9a9b521a565a36372b352a352a132b2a1a960b6402130321095baa9b521a5a152b052)) = box21897_2_gram1_run32 := by decide +kernel

private theorem box21897_2_gram1_run : box21897_2_gram0_left.bind (run row21897Orientation.signs 61 0x30a6a396a096a9b563959563637276526532321095ba63b9a9b521a565a36372b352a352a132b2a1a960b6402130321095baa9b521a5a152b05276427532a132a032b2a15021a9602130321095ba73a821a5a08342734253a352a152a132a032a9602130321073a821a554a3a083a74343a2a132a03221303210) = box21897_2_gram1_run32 :=
  run_from_eq row21897Orientation.signs 32 29 0x30a6a396a096a9b563959563637276526532321095ba63b9a9b521a565a36372b352a352a132b2a1a960b6402130321095baa9b521a5a152b05276427532a132a032b2a15021a9602130321095ba73a821a5a08342734253a352a152a132a032a9602130321073a821a554a3a083a74343a2a132a03221303210 box21897_2_gram1_run0_eq (box21897_2_gram1_run32_eq)

def box21897_2_gram1 : Tree 12 := .close 61 0x30a6a396a096a9b563959563637276526532321095ba63b9a9b521a565a36372b352a352a132b2a1a960b6402130321095baa9b521a5a152b05276427532a132a032b2a15021a9602130321095ba73a821a5a08342734253a352a152a132a032a9602130321073a821a554a3a083a74343a2a132a03221303210
private theorem box21897_2_gram1_checked : box21897_2_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box21897_2_gram1_run (by decide +kernel)

private def box21897_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram0_right.bind (run row21897Orientation.signs 1 0x5021))).map Grid.toRows)
private def box21897_2_gram2_run0 : Option (Grid 12) := box21897_2_gram2_run0Rows.map Grid.ofRows
private theorem box21897_2_gram2_run0_eq : (box21897_2_gram0_right.bind (run row21897Orientation.signs 1 0x5021)) = box21897_2_gram2_run0 := by decide +kernel

private theorem box21897_2_gram2_run : box21897_2_gram0_right.bind (run row21897Orientation.signs 1 0x5021) = box21897_2_gram2_run0 :=
  box21897_2_gram2_run0_eq

private def box21897_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_2_gram2_run0 0 0 1 10 (127332089242079) false).map Grid.toRows)
private def box21897_2_gram2_left : Option (Grid 12) := box21897_2_gram2_leftRows.map Grid.ofRows
private theorem box21897_2_gram2_left_eq : splitChild? row21897Orientation.signs box21897_2_gram2_run0 0 0 1 10 (127332089242079) false = box21897_2_gram2_left := by decide +kernel

private def box21897_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_2_gram2_run0 0 0 1 10 (127332089242079) true).map Grid.toRows)
private def box21897_2_gram2_right : Option (Grid 12) := box21897_2_gram2_rightRows.map Grid.ofRows
private theorem box21897_2_gram2_right_eq : splitChild? row21897Orientation.signs box21897_2_gram2_run0 0 0 1 10 (127332089242079) true = box21897_2_gram2_right := by decide +kernel

private def box21897_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram2_left.bind (run row21897Orientation.signs 30 0xb064b69363727652b352653240b1654161b0b310b210321063b9b1a57385b094b352b0527532a132b2a1502194b0b6402130321021a5b05254a1b2a1))).map Grid.toRows)
private def box21897_2_gram3_run0 : Option (Grid 12) := box21897_2_gram3_run0Rows.map Grid.ofRows
private theorem box21897_2_gram3_run0_eq : (box21897_2_gram2_left.bind (run row21897Orientation.signs 30 0xb064b69363727652b352653240b1654161b0b310b210321063b9b1a57385b094b352b0527532a132b2a1502194b0b6402130321021a5b05254a1b2a1)) = box21897_2_gram3_run0 := by decide +kernel

private theorem box21897_2_gram3_run : box21897_2_gram2_left.bind (run row21897Orientation.signs 30 0xb064b69363727652b352653240b1654161b0b310b210321063b9b1a57385b094b352b0527532a132b2a1502194b0b6402130321021a5b05254a1b2a1) = box21897_2_gram3_run0 :=
  box21897_2_gram3_run0_eq

def box21897_2_gram3 : Tree 12 := .close 30 0xb064b69363727652b352653240b1654161b0b310b210321063b9b1a57385b094b352b0527532a132b2a1502194b0b6402130321021a5b05254a1b2a1
private theorem box21897_2_gram3_checked : box21897_2_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box21897_2_gram3_run (by decide +kernel)

private def box21897_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram2_right.bind (run row21897Orientation.signs 3 0x95baa960a051))).map Grid.toRows)
private def box21897_2_gram4_run0 : Option (Grid 12) := box21897_2_gram4_run0Rows.map Grid.ofRows
private theorem box21897_2_gram4_run0_eq : (box21897_2_gram2_right.bind (run row21897Orientation.signs 3 0x95baa960a051)) = box21897_2_gram4_run0 := by decide +kernel

private theorem box21897_2_gram4_run : box21897_2_gram2_right.bind (run row21897Orientation.signs 3 0x95baa960a051) = box21897_2_gram4_run0 :=
  box21897_2_gram4_run0_eq

private def box21897_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_2_gram4_run0 0 0 3 10 (-60333221074487) false).map Grid.toRows)
private def box21897_2_gram4_left : Option (Grid 12) := box21897_2_gram4_leftRows.map Grid.ofRows
private theorem box21897_2_gram4_left_eq : splitChild? row21897Orientation.signs box21897_2_gram4_run0 0 0 3 10 (-60333221074487) false = box21897_2_gram4_left := by decide +kernel

private def box21897_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_2_gram4_run0 0 0 3 10 (-60333221074487) true).map Grid.toRows)
private def box21897_2_gram4_right : Option (Grid 12) := box21897_2_gram4_rightRows.map Grid.ofRows
private theorem box21897_2_gram4_right_eq : splitChild? row21897Orientation.signs box21897_2_gram4_run0 0 0 3 10 (-60333221074487) true = box21897_2_gram4_right := by decide +kernel

private def box21897_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram4_left.bind (run row21897Orientation.signs 32 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095bab3a9a9b5738571a4b2a32153b052a7327532a132a0515021a9602130321095bab3a9a9b5a7957385b2a3975321537532a1325371a0512130321095bab3a9a9b5a9602130321095baa9b573859783985321537532a1325371a0512130321095baa9b5738571a4a7327532a132a9602130321095baa9b52153a05195baa9b5a132))).map Grid.toRows)
private def box21897_2_gram5_run0 : Option (Grid 12) := box21897_2_gram5_run0Rows.map Grid.ofRows
private theorem box21897_2_gram5_run0_eq : (box21897_2_gram4_left.bind (run row21897Orientation.signs 32 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095bab3a9a9b5738571a4b2a32153b052a7327532a132a0515021a9602130321095bab3a9a9b5a7957385b2a3975321537532a1325371a0512130321095bab3a9a9b5a9602130321095baa9b573859783985321537532a1325371a0512130321095baa9b5738571a4a7327532a132a9602130321095baa9b52153a05195baa9b5a132)) = box21897_2_gram5_run0 := by decide +kernel

private def box21897_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram5_run0.bind (run row21897Orientation.signs 32 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095bab3a9a9b5738571a4b2a32153b052a7327532a132a0515021a9602130321095bab3a9a9b5a7957385b2a3975321537532a1325371a0512130321095bab3a9a9b5))).map Grid.toRows)
private def box21897_2_gram5_run32 : Option (Grid 12) := box21897_2_gram5_run32Rows.map Grid.ofRows
private theorem box21897_2_gram5_run32_eq : (box21897_2_gram5_run0.bind (run row21897Orientation.signs 32 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095bab3a9a9b5738571a4b2a32153b052a7327532a132a0515021a9602130321095bab3a9a9b5a7957385b2a3975321537532a1325371a0512130321095bab3a9a9b5)) = box21897_2_gram5_run32 := by decide +kernel

private def box21897_2_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram5_run32.bind (run row21897Orientation.signs 32 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095ba))).map Grid.toRows)
private def box21897_2_gram5_run64 : Option (Grid 12) := box21897_2_gram5_run64Rows.map Grid.ofRows
private theorem box21897_2_gram5_run64_eq : (box21897_2_gram5_run32.bind (run row21897Orientation.signs 32 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095ba)) = box21897_2_gram5_run64 := by decide +kernel

private def box21897_2_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram5_run64.bind (run row21897Orientation.signs 32 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a49764))).map Grid.toRows)
private def box21897_2_gram5_run96 : Option (Grid 12) := box21897_2_gram5_run96Rows.map Grid.ofRows
private theorem box21897_2_gram5_run96_eq : (box21897_2_gram5_run64.bind (run row21897Orientation.signs 32 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a49764)) = box21897_2_gram5_run96 := by decide +kernel

private def box21897_2_gram5_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram5_run96.bind (run row21897Orientation.signs 10 0x73a8639565a36372a7325371321095ba63b973a8))).map Grid.toRows)
private def box21897_2_gram5_run128 : Option (Grid 12) := box21897_2_gram5_run128Rows.map Grid.ofRows
private theorem box21897_2_gram5_run128_eq : (box21897_2_gram5_run96.bind (run row21897Orientation.signs 10 0x73a8639565a36372a7325371321095ba63b973a8)) = box21897_2_gram5_run128 := by decide +kernel

private theorem box21897_2_gram5_run : box21897_2_gram4_left.bind (run row21897Orientation.signs 138 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095bab3a9a9b5738571a4b2a32153b052a7327532a132a0515021a9602130321095bab3a9a9b5a7957385b2a3975321537532a1325371a0512130321095bab3a9a9b5a9602130321095baa9b573859783985321537532a1325371a0512130321095baa9b5738571a4a7327532a132a9602130321095baa9b52153a05195baa9b5a132) = box21897_2_gram5_run128 :=
  run_from_eq row21897Orientation.signs 32 106 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095bab3a9a9b5738571a4b2a32153b052a7327532a132a0515021a9602130321095bab3a9a9b5a7957385b2a3975321537532a1325371a0512130321095bab3a9a9b5a9602130321095baa9b573859783985321537532a1325371a0512130321095baa9b5738571a4a7327532a132a9602130321095baa9b52153a05195baa9b5a132 box21897_2_gram5_run0_eq (run_from_eq row21897Orientation.signs 32 74 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095bab3a9a9b5738571a4b2a32153b052a7327532a132a0515021a9602130321095bab3a9a9b5a7957385b2a3975321537532a1325371a0512130321095bab3a9a9b5 box21897_2_gram5_run32_eq (run_from_eq row21897Orientation.signs 32 42 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095ba box21897_2_gram5_run64_eq (run_from_eq row21897Orientation.signs 32 10 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a49764 box21897_2_gram5_run96_eq (box21897_2_gram5_run128_eq))))

private def box21897_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_2_gram5_run128 0 0 1 10 (155015833484156) false).map Grid.toRows)
private def box21897_2_gram5_left : Option (Grid 12) := box21897_2_gram5_leftRows.map Grid.ofRows
private theorem box21897_2_gram5_left_eq : splitChild? row21897Orientation.signs box21897_2_gram5_run128 0 0 1 10 (155015833484156) false = box21897_2_gram5_left := by decide +kernel

private def box21897_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_2_gram5_run128 0 0 1 10 (155015833484156) true).map Grid.toRows)
private def box21897_2_gram5_right : Option (Grid 12) := box21897_2_gram5_rightRows.map Grid.ofRows
private theorem box21897_2_gram5_right_eq : splitChild? row21897Orientation.signs box21897_2_gram5_run128 0 0 1 10 (155015833484156) true = box21897_2_gram5_right := by decide +kernel

private def box21897_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram5_left.bind (run row21897Orientation.signs 7 0x9765659395639753637275326532))).map Grid.toRows)
private def box21897_2_gram6_run0 : Option (Grid 12) := box21897_2_gram6_run0Rows.map Grid.ofRows
private theorem box21897_2_gram6_run0_eq : (box21897_2_gram5_left.bind (run row21897Orientation.signs 7 0x9765659395639753637275326532)) = box21897_2_gram6_run0 := by decide +kernel

private theorem box21897_2_gram6_run : box21897_2_gram5_left.bind (run row21897Orientation.signs 7 0x9765659395639753637275326532) = box21897_2_gram6_run0 :=
  box21897_2_gram6_run0_eq

def box21897_2_gram6 : Tree 12 := .close 7 0x9765659395639753637275326532
private theorem box21897_2_gram6_checked : box21897_2_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box21897_2_gram6_run (by decide +kernel)

private def box21897_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram5_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_2_gram7_run0 : Option (Grid 12) := box21897_2_gram7_run0Rows.map Grid.ofRows
private theorem box21897_2_gram7_run0_eq : (box21897_2_gram5_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_2_gram7_run0 := by decide +kernel

private theorem box21897_2_gram7_run : box21897_2_gram5_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_2_gram7_run0 :=
  box21897_2_gram7_run0_eq

def box21897_2_gram7 : Tree 12 := .close 1 0xa031
private theorem box21897_2_gram7_checked : box21897_2_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box21897_2_gram7_run (by decide +kernel)

def box21897_2_gram5 : Tree 12 := .split 138 0x73a8639565a36372a7325371321095ba63b973a8a9b5b3a5739571a49764a732a132537194b0a960b6402130321095baa9b576957395738571a4976465a321536372b0525371a05194b0a960a795769571a4976476a3b2a39753b052a7327532502194b02130321095ba63b965a9b3a9a9b5b3a5a7957385b2a39753215363a2b0527532a1325371a051a960b6402130321095bab3a9a9b5738571a4b2a32153b052a7327532a132a0515021a9602130321095bab3a9a9b5a7957385b2a3975321537532a1325371a0512130321095bab3a9a9b5a9602130321095baa9b573859783985321537532a1325371a0512130321095baa9b5738571a4a7327532a132a9602130321095baa9b52153a05195baa9b5a132 1 10 (155015833484156) box21897_2_gram6 box21897_2_gram7
private theorem box21897_2_gram5_checked : box21897_2_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box21897_2_gram5_run box21897_2_gram5_left_eq box21897_2_gram5_right_eq box21897_2_gram6_checked box21897_2_gram7_checked

private def box21897_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_2_gram4_right.bind (run row21897Orientation.signs 4 0xa3b9b3a5a3b9b3a5))).map Grid.toRows)
private def box21897_2_gram8_run0 : Option (Grid 12) := box21897_2_gram8_run0Rows.map Grid.ofRows
private theorem box21897_2_gram8_run0_eq : (box21897_2_gram4_right.bind (run row21897Orientation.signs 4 0xa3b9b3a5a3b9b3a5)) = box21897_2_gram8_run0 := by decide +kernel

private theorem box21897_2_gram8_run : box21897_2_gram4_right.bind (run row21897Orientation.signs 4 0xa3b9b3a5a3b9b3a5) = box21897_2_gram8_run0 :=
  box21897_2_gram8_run0_eq

def box21897_2_gram8 : Tree 12 := .close 4 0xa3b9b3a5a3b9b3a5
private theorem box21897_2_gram8_checked : box21897_2_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box21897_2_gram8_run (by decide +kernel)

def box21897_2_gram4 : Tree 12 := .split 3 0x95baa960a051 3 10 (-60333221074487) box21897_2_gram5 box21897_2_gram8
private theorem box21897_2_gram4_checked : box21897_2_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box21897_2_gram4_run box21897_2_gram4_left_eq box21897_2_gram4_right_eq box21897_2_gram5_checked box21897_2_gram8_checked

def box21897_2_gram2 : Tree 12 := .split 1 0x5021 1 10 (127332089242079) box21897_2_gram3 box21897_2_gram4
private theorem box21897_2_gram2_checked : box21897_2_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_2_gram2_run box21897_2_gram2_left_eq box21897_2_gram2_right_eq box21897_2_gram3_checked box21897_2_gram4_checked

def box21897_2_gram0 : Tree 12 := .split 17 0x21303210215321303210738521532130321021532130321080515021946021303210 3 10 (-104912912225087) box21897_2_gram1 box21897_2_gram2
private theorem box21897_2_gram0_checked : box21897_2_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_2_start = true :=
  Tree.checkToFrom_split_eq box21897_2_gram0_run box21897_2_gram0_left_eq box21897_2_gram0_right_eq box21897_2_gram1_checked box21897_2_gram2_checked

def box21897_2 : CoherenceTree 12 := .box box21897_2_gram0

theorem box21897_2_checked : box21897_2.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box21897_2_gram0)
    box21897_2_start_eq box21897_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
