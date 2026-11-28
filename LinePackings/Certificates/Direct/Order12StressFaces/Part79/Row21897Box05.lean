module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box21897_5_start : Option (Grid 12) := box21897_5_startRows.map Grid.ofRows
private theorem box21897_5_start_eq : (some (angleStart row21897Pattern row21897Cuts (205635062673177, 206004498580110))) = box21897_5_start := by decide +kernel

private def box21897_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_start.bind (run row21897Orientation.signs 11 0x21535371805150212130321073852153735121303210))).map Grid.toRows)
private def box21897_5_gram0_run0 : Option (Grid 12) := box21897_5_gram0_run0Rows.map Grid.ofRows
private theorem box21897_5_gram0_run0_eq : (box21897_5_start.bind (run row21897Orientation.signs 11 0x21535371805150212130321073852153735121303210)) = box21897_5_gram0_run0 := by decide +kernel

private theorem box21897_5_gram0_run : box21897_5_start.bind (run row21897Orientation.signs 11 0x21535371805150212130321073852153735121303210) = box21897_5_gram0_run0 :=
  box21897_5_gram0_run0_eq

private def box21897_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram0_run0 0 0 3 10 (-103307692897577) false).map Grid.toRows)
private def box21897_5_gram0_left : Option (Grid 12) := box21897_5_gram0_leftRows.map Grid.ofRows
private theorem box21897_5_gram0_left_eq : splitChild? row21897Orientation.signs box21897_5_gram0_run0 0 0 3 10 (-103307692897577) false = box21897_5_gram0_left := by decide +kernel

private def box21897_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram0_run0 0 0 3 10 (-103307692897577) true).map Grid.toRows)
private def box21897_5_gram0_right : Option (Grid 12) := box21897_5_gram0_rightRows.map Grid.ofRows
private theorem box21897_5_gram0_right_eq : splitChild? row21897Orientation.signs box21897_5_gram0_run0 0 0 3 10 (-103307692897577) true = box21897_5_gram0_right := by decide +kernel

private def box21897_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram0_left.bind (run row21897Orientation.signs 32 0xb1a561a521a561a4b693a0836372b352a152a132a032b2a12130321063b921a5b352a152a132b2a1b6402130321021a5a1322130321021a5a152b052a132b2a150212130321021a5a152a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a542734253a1322130321073a821a554a3a74343a2a352a13221303210))).map Grid.toRows)
private def box21897_5_gram1_run0 : Option (Grid 12) := box21897_5_gram1_run0Rows.map Grid.ofRows
private theorem box21897_5_gram1_run0_eq : (box21897_5_gram0_left.bind (run row21897Orientation.signs 32 0xb1a561a521a561a4b693a0836372b352a152a132a032b2a12130321063b921a5b352a152a132b2a1b6402130321021a5a1322130321021a5a152b052a132b2a150212130321021a5a152a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a542734253a1322130321073a821a554a3a74343a2a352a13221303210)) = box21897_5_gram1_run0 := by decide +kernel

private def box21897_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram1_run0.bind (run row21897Orientation.signs 32 0xb1a561a521a561a4b693a0836372b352a152a132a032b2a12130321063b921a5b352a152a132b2a1b6402130321021a5a1322130321021a5a152b052a132b2a150212130321021a5))).map Grid.toRows)
private def box21897_5_gram1_run32 : Option (Grid 12) := box21897_5_gram1_run32Rows.map Grid.ofRows
private theorem box21897_5_gram1_run32_eq : (box21897_5_gram1_run0.bind (run row21897Orientation.signs 32 0xb1a561a521a561a4b693a0836372b352a152a132a032b2a12130321063b921a5b352a152a132b2a1b6402130321021a5a1322130321021a5a152b052a132b2a150212130321021a5)) = box21897_5_gram1_run32 := by decide +kernel

private def box21897_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram1_run32.bind (run row21897Orientation.signs 4 0xb1a561a521a561a4))).map Grid.toRows)
private def box21897_5_gram1_run64 : Option (Grid 12) := box21897_5_gram1_run64Rows.map Grid.ofRows
private theorem box21897_5_gram1_run64_eq : (box21897_5_gram1_run32.bind (run row21897Orientation.signs 4 0xb1a561a521a561a4)) = box21897_5_gram1_run64 := by decide +kernel

private theorem box21897_5_gram1_run : box21897_5_gram0_left.bind (run row21897Orientation.signs 68 0xb1a561a521a561a4b693a0836372b352a152a132a032b2a12130321063b921a5b352a152a132b2a1b6402130321021a5a1322130321021a5a152b052a132b2a150212130321021a5a152a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a542734253a1322130321073a821a554a3a74343a2a352a13221303210) = box21897_5_gram1_run64 :=
  run_from_eq row21897Orientation.signs 32 36 0xb1a561a521a561a4b693a0836372b352a152a132a032b2a12130321063b921a5b352a152a132b2a1b6402130321021a5a1322130321021a5a152b052a132b2a150212130321021a5a152a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a542734253a1322130321073a821a554a3a74343a2a352a13221303210 box21897_5_gram1_run0_eq (run_from_eq row21897Orientation.signs 32 4 0xb1a561a521a561a4b693a0836372b352a152a132a032b2a12130321063b921a5b352a152a132b2a1b6402130321021a5a1322130321021a5a152b052a132b2a150212130321021a5 box21897_5_gram1_run32_eq (box21897_5_gram1_run64_eq))

private def box21897_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram1_run64 0 0 1 10 (97176969894025) false).map Grid.toRows)
private def box21897_5_gram1_left : Option (Grid 12) := box21897_5_gram1_leftRows.map Grid.ofRows
private theorem box21897_5_gram1_left_eq : splitChild? row21897Orientation.signs box21897_5_gram1_run64 0 0 1 10 (97176969894025) false = box21897_5_gram1_left := by decide +kernel

private def box21897_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram1_run64 0 0 1 10 (97176969894025) true).map Grid.toRows)
private def box21897_5_gram1_right : Option (Grid 12) := box21897_5_gram1_rightRows.map Grid.ofRows
private theorem box21897_5_gram1_right_eq : splitChild? row21897Orientation.signs box21897_5_gram1_run64 0 0 1 10 (97176969894025) true = box21897_5_gram1_right := by decide +kernel

private def box21897_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram1_left.bind (run row21897Orientation.signs 24 0xb396b675b375b765b67465747654b69363a26372b762b3527532b7a1b6a176a154a1b2a1a781b751a251a74121303210))).map Grid.toRows)
private def box21897_5_gram2_run0 : Option (Grid 12) := box21897_5_gram2_run0Rows.map Grid.ofRows
private theorem box21897_5_gram2_run0_eq : (box21897_5_gram1_left.bind (run row21897Orientation.signs 24 0xb396b675b375b765b67465747654b69363a26372b762b3527532b7a1b6a176a154a1b2a1a781b751a251a74121303210)) = box21897_5_gram2_run0 := by decide +kernel

private theorem box21897_5_gram2_run : box21897_5_gram1_left.bind (run row21897Orientation.signs 24 0xb396b675b375b765b67465747654b69363a26372b762b3527532b7a1b6a176a154a1b2a1a781b751a251a74121303210) = box21897_5_gram2_run0 :=
  box21897_5_gram2_run0_eq

def box21897_5_gram2 : Tree 12 := .close 24 0xb396b675b375b765b67465747654b69363a26372b762b3527532b7a1b6a176a154a1b2a1a781b751a251a74121303210
private theorem box21897_5_gram2_checked : box21897_5_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box21897_5_gram2_run (by decide +kernel)

private def box21897_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram1_right.bind (run row21897Orientation.signs 27 0x65939563637295ba63b973a8a9b5956363727652a7327532a960b64095ba63b973a865a3b352b052a732b2a1a051a031a321a9603210))).map Grid.toRows)
private def box21897_5_gram3_run0 : Option (Grid 12) := box21897_5_gram3_run0Rows.map Grid.ofRows
private theorem box21897_5_gram3_run0_eq : (box21897_5_gram1_right.bind (run row21897Orientation.signs 27 0x65939563637295ba63b973a8a9b5956363727652a7327532a960b64095ba63b973a865a3b352b052a732b2a1a051a031a321a9603210)) = box21897_5_gram3_run0 := by decide +kernel

private theorem box21897_5_gram3_run : box21897_5_gram1_right.bind (run row21897Orientation.signs 27 0x65939563637295ba63b973a8a9b5956363727652a7327532a960b64095ba63b973a865a3b352b052a732b2a1a051a031a321a9603210) = box21897_5_gram3_run0 :=
  box21897_5_gram3_run0_eq

def box21897_5_gram3 : Tree 12 := .close 27 0x65939563637295ba63b973a8a9b5956363727652a7327532a960b64095ba63b973a865a3b352b052a732b2a1a051a031a321a9603210
private theorem box21897_5_gram3_checked : box21897_5_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box21897_5_gram3_run (by decide +kernel)

def box21897_5_gram1 : Tree 12 := .split 68 0xb1a561a521a561a4b693a0836372b352a152a132a032b2a12130321063b921a5b352a152a132b2a1b6402130321021a5a1322130321021a5a152b052a132b2a150212130321021a5a152a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a542734253a1322130321073a821a554a3a74343a2a352a13221303210 1 10 (97176969894025) box21897_5_gram2 box21897_5_gram3
private theorem box21897_5_gram1_checked : box21897_5_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box21897_5_gram1_run box21897_5_gram1_left_eq box21897_5_gram1_right_eq box21897_5_gram2_checked box21897_5_gram3_checked

private def box21897_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram0_right.bind (run row21897Orientation.signs 9 0x213032102153a15221303210215321303210))).map Grid.toRows)
private def box21897_5_gram4_run0 : Option (Grid 12) := box21897_5_gram4_run0Rows.map Grid.ofRows
private theorem box21897_5_gram4_run0_eq : (box21897_5_gram0_right.bind (run row21897Orientation.signs 9 0x213032102153a15221303210215321303210)) = box21897_5_gram4_run0 := by decide +kernel

private theorem box21897_5_gram4_run : box21897_5_gram0_right.bind (run row21897Orientation.signs 9 0x213032102153a15221303210215321303210) = box21897_5_gram4_run0 :=
  box21897_5_gram4_run0_eq

private def box21897_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram4_run0 0 0 1 10 (127555309738312) false).map Grid.toRows)
private def box21897_5_gram4_left : Option (Grid 12) := box21897_5_gram4_leftRows.map Grid.ofRows
private theorem box21897_5_gram4_left_eq : splitChild? row21897Orientation.signs box21897_5_gram4_run0 0 0 1 10 (127555309738312) false = box21897_5_gram4_left := by decide +kernel

private def box21897_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram4_run0 0 0 1 10 (127555309738312) true).map Grid.toRows)
private def box21897_5_gram4_right : Option (Grid 12) := box21897_5_gram4_rightRows.map Grid.ofRows
private theorem box21897_5_gram4_right_eq : splitChild? row21897Orientation.signs box21897_5_gram4_run0 0 0 1 10 (127555309738312) true = box21897_5_gram4_right := by decide +kernel

private def box21897_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram4_left.bind (run row21897Orientation.signs 32 0x63b9b6a5a674b6936372a762b35276326532b2a1321063b9b6a5a6747653b352a7326532a1322130321063b9b352b2a1b64021303210b052a132b2a150212130321021a565a454a1a751))).map Grid.toRows)
private def box21897_5_gram5_run0 : Option (Grid 12) := box21897_5_gram5_run0Rows.map Grid.ofRows
private theorem box21897_5_gram5_run0_eq : (box21897_5_gram4_left.bind (run row21897Orientation.signs 32 0x63b9b6a5a674b6936372a762b35276326532b2a1321063b9b6a5a6747653b352a7326532a1322130321063b9b352b2a1b64021303210b052a132b2a150212130321021a565a454a1a751)) = box21897_5_gram5_run0 := by decide +kernel

private def box21897_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram5_run0.bind (run row21897Orientation.signs 5 0x63b9b6a5a674b6936372))).map Grid.toRows)
private def box21897_5_gram5_run32 : Option (Grid 12) := box21897_5_gram5_run32Rows.map Grid.ofRows
private theorem box21897_5_gram5_run32_eq : (box21897_5_gram5_run0.bind (run row21897Orientation.signs 5 0x63b9b6a5a674b6936372)) = box21897_5_gram5_run32 := by decide +kernel

private theorem box21897_5_gram5_run : box21897_5_gram4_left.bind (run row21897Orientation.signs 37 0x63b9b6a5a674b6936372a762b35276326532b2a1321063b9b6a5a6747653b352a7326532a1322130321063b9b352b2a1b64021303210b052a132b2a150212130321021a565a454a1a751) = box21897_5_gram5_run32 :=
  run_from_eq row21897Orientation.signs 32 5 0x63b9b6a5a674b6936372a762b35276326532b2a1321063b9b6a5a6747653b352a7326532a1322130321063b9b352b2a1b64021303210b052a132b2a150212130321021a565a454a1a751 box21897_5_gram5_run0_eq (box21897_5_gram5_run32_eq)

def box21897_5_gram5 : Tree 12 := .close 37 0x63b9b6a5a674b6936372a762b35276326532b2a1321063b9b6a5a6747653b352a7326532a1322130321063b9b352b2a1b64021303210b052a132b2a150212130321021a565a454a1a751
private theorem box21897_5_gram5_checked : box21897_5_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box21897_5_gram5_run (by decide +kernel)

private def box21897_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram4_right.bind (run row21897Orientation.signs 1 0xa781))).map Grid.toRows)
private def box21897_5_gram6_run0 : Option (Grid 12) := box21897_5_gram6_run0Rows.map Grid.ofRows
private theorem box21897_5_gram6_run0_eq : (box21897_5_gram4_right.bind (run row21897Orientation.signs 1 0xa781)) = box21897_5_gram6_run0 := by decide +kernel

private theorem box21897_5_gram6_run : box21897_5_gram4_right.bind (run row21897Orientation.signs 1 0xa781) = box21897_5_gram6_run0 :=
  box21897_5_gram6_run0_eq

private def box21897_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram6_run0 0 0 3 10 (-61145623567632) false).map Grid.toRows)
private def box21897_5_gram6_left : Option (Grid 12) := box21897_5_gram6_leftRows.map Grid.ofRows
private theorem box21897_5_gram6_left_eq : splitChild? row21897Orientation.signs box21897_5_gram6_run0 0 0 3 10 (-61145623567632) false = box21897_5_gram6_left := by decide +kernel

private def box21897_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram6_run0 0 0 3 10 (-61145623567632) true).map Grid.toRows)
private def box21897_5_gram6_right : Option (Grid 12) := box21897_5_gram6_rightRows.map Grid.ofRows
private theorem box21897_5_gram6_right_eq : splitChild? row21897Orientation.signs box21897_5_gram6_run0 0 0 3 10 (-61145623567632) true = box21897_5_gram6_right := by decide +kernel

private def box21897_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram6_left.bind (run row21897Orientation.signs 6 0x95baa9605371a05171a4a132))).map Grid.toRows)
private def box21897_5_gram7_run0 : Option (Grid 12) := box21897_5_gram7_run0Rows.map Grid.ofRows
private theorem box21897_5_gram7_run0_eq : (box21897_5_gram6_left.bind (run row21897Orientation.signs 6 0x95baa9605371a05171a4a132)) = box21897_5_gram7_run0 := by decide +kernel

private theorem box21897_5_gram7_run : box21897_5_gram6_left.bind (run row21897Orientation.signs 6 0x95baa9605371a05171a4a132) = box21897_5_gram7_run0 :=
  box21897_5_gram7_run0_eq

private def box21897_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram7_run0 0 0 1 10 (155368004290887) false).map Grid.toRows)
private def box21897_5_gram7_left : Option (Grid 12) := box21897_5_gram7_leftRows.map Grid.ofRows
private theorem box21897_5_gram7_left_eq : splitChild? row21897Orientation.signs box21897_5_gram7_run0 0 0 1 10 (155368004290887) false = box21897_5_gram7_left := by decide +kernel

private def box21897_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram7_run0 0 0 1 10 (155368004290887) true).map Grid.toRows)
private def box21897_5_gram7_right : Option (Grid 12) := box21897_5_gram7_rightRows.map Grid.ofRows
private theorem box21897_5_gram7_right_eq : splitChild? row21897Orientation.signs box21897_5_gram7_run0 0 0 1 10 (155368004290887) true = box21897_5_gram7_right := by decide +kernel

private def box21897_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram7_left.bind (run row21897Orientation.signs 32 0x43b5b3945493945343b1946095bab3a9a9b5954340515031946095baa9b553714051b341503195baa9b5b4a5738554b153714351a96095baa9b5b1a571a454a143a1a0515031))).map Grid.toRows)
private def box21897_5_gram8_run0 : Option (Grid 12) := box21897_5_gram8_run0Rows.map Grid.ofRows
private theorem box21897_5_gram8_run0_eq : (box21897_5_gram7_left.bind (run row21897Orientation.signs 32 0x43b5b3945493945343b1946095bab3a9a9b5954340515031946095baa9b553714051b341503195baa9b5b4a5738554b153714351a96095baa9b5b1a571a454a143a1a0515031)) = box21897_5_gram8_run0 := by decide +kernel

private def box21897_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram8_run0.bind (run row21897Orientation.signs 3 0x43b5b3945493))).map Grid.toRows)
private def box21897_5_gram8_run32 : Option (Grid 12) := box21897_5_gram8_run32Rows.map Grid.ofRows
private theorem box21897_5_gram8_run32_eq : (box21897_5_gram8_run0.bind (run row21897Orientation.signs 3 0x43b5b3945493)) = box21897_5_gram8_run32 := by decide +kernel

private theorem box21897_5_gram8_run : box21897_5_gram7_left.bind (run row21897Orientation.signs 35 0x43b5b3945493945343b1946095bab3a9a9b5954340515031946095baa9b553714051b341503195baa9b5b4a5738554b153714351a96095baa9b5b1a571a454a143a1a0515031) = box21897_5_gram8_run32 :=
  run_from_eq row21897Orientation.signs 32 3 0x43b5b3945493945343b1946095bab3a9a9b5954340515031946095baa9b553714051b341503195baa9b5b4a5738554b153714351a96095baa9b5b1a571a454a143a1a0515031 box21897_5_gram8_run0_eq (box21897_5_gram8_run32_eq)

def box21897_5_gram8 : Tree 12 := .close 35 0x43b5b3945493945343b1946095bab3a9a9b5954340515031946095baa9b553714051b341503195baa9b5b4a5738554b153714351a96095baa9b5b1a571a454a143a1a0515031
private theorem box21897_5_gram8_checked : box21897_5_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box21897_5_gram8_run (by decide +kernel)

private def box21897_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram7_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_5_gram9_run0 : Option (Grid 12) := box21897_5_gram9_run0Rows.map Grid.ofRows
private theorem box21897_5_gram9_run0_eq : (box21897_5_gram7_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_5_gram9_run0 := by decide +kernel

private theorem box21897_5_gram9_run : box21897_5_gram7_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_5_gram9_run0 :=
  box21897_5_gram9_run0_eq

def box21897_5_gram9 : Tree 12 := .close 1 0xa031
private theorem box21897_5_gram9_checked : box21897_5_gram9.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box21897_5_gram9_run (by decide +kernel)

def box21897_5_gram7 : Tree 12 := .split 6 0x95baa9605371a05171a4a132 1 10 (155368004290887) box21897_5_gram8 box21897_5_gram9
private theorem box21897_5_gram7_checked : box21897_5_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box21897_5_gram7_run box21897_5_gram7_left_eq box21897_5_gram7_right_eq box21897_5_gram8_checked box21897_5_gram9_checked

private def box21897_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram6_right.bind (run row21897Orientation.signs 1 0xb3a5))).map Grid.toRows)
private def box21897_5_gram10_run0 : Option (Grid 12) := box21897_5_gram10_run0Rows.map Grid.ofRows
private theorem box21897_5_gram10_run0_eq : (box21897_5_gram6_right.bind (run row21897Orientation.signs 1 0xb3a5)) = box21897_5_gram10_run0 := by decide +kernel

private theorem box21897_5_gram10_run : box21897_5_gram6_right.bind (run row21897Orientation.signs 1 0xb3a5) = box21897_5_gram10_run0 :=
  box21897_5_gram10_run0_eq

private def box21897_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram10_run0 0 0 1 10 (166779904159211) false).map Grid.toRows)
private def box21897_5_gram10_left : Option (Grid 12) := box21897_5_gram10_leftRows.map Grid.ofRows
private theorem box21897_5_gram10_left_eq : splitChild? row21897Orientation.signs box21897_5_gram10_run0 0 0 1 10 (166779904159211) false = box21897_5_gram10_left := by decide +kernel

private def box21897_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_5_gram10_run0 0 0 1 10 (166779904159211) true).map Grid.toRows)
private def box21897_5_gram10_right : Option (Grid 12) := box21897_5_gram10_rightRows.map Grid.ofRows
private theorem box21897_5_gram10_right_eq : splitChild? row21897Orientation.signs box21897_5_gram10_run0 0 0 1 10 (166779904159211) true = box21897_5_gram10_right := by decide +kernel

private def box21897_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram10_left.bind (run row21897Orientation.signs 6 0xa3b9b3a55371a96071a4a051))).map Grid.toRows)
private def box21897_5_gram11_run0 : Option (Grid 12) := box21897_5_gram11_run0Rows.map Grid.ofRows
private theorem box21897_5_gram11_run0_eq : (box21897_5_gram10_left.bind (run row21897Orientation.signs 6 0xa3b9b3a55371a96071a4a051)) = box21897_5_gram11_run0 := by decide +kernel

private theorem box21897_5_gram11_run : box21897_5_gram10_left.bind (run row21897Orientation.signs 6 0xa3b9b3a55371a96071a4a051) = box21897_5_gram11_run0 :=
  box21897_5_gram11_run0_eq

def box21897_5_gram11 : Tree 12 := .close 6 0xa3b9b3a55371a96071a4a051
private theorem box21897_5_gram11_checked : box21897_5_gram11.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box21897_5_gram11_run (by decide +kernel)

private def box21897_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_5_gram10_right.bind (run row21897Orientation.signs 5 0xa531a3b9b3a9a960a051))).map Grid.toRows)
private def box21897_5_gram12_run0 : Option (Grid 12) := box21897_5_gram12_run0Rows.map Grid.ofRows
private theorem box21897_5_gram12_run0_eq : (box21897_5_gram10_right.bind (run row21897Orientation.signs 5 0xa531a3b9b3a9a960a051)) = box21897_5_gram12_run0 := by decide +kernel

private theorem box21897_5_gram12_run : box21897_5_gram10_right.bind (run row21897Orientation.signs 5 0xa531a3b9b3a9a960a051) = box21897_5_gram12_run0 :=
  box21897_5_gram12_run0_eq

def box21897_5_gram12 : Tree 12 := .close 5 0xa531a3b9b3a9a960a051
private theorem box21897_5_gram12_checked : box21897_5_gram12.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box21897_5_gram12_run (by decide +kernel)

def box21897_5_gram10 : Tree 12 := .split 1 0xb3a5 1 10 (166779904159211) box21897_5_gram11 box21897_5_gram12
private theorem box21897_5_gram10_checked : box21897_5_gram10.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box21897_5_gram10_run box21897_5_gram10_left_eq box21897_5_gram10_right_eq box21897_5_gram11_checked box21897_5_gram12_checked

def box21897_5_gram6 : Tree 12 := .split 1 0xa781 3 10 (-61145623567632) box21897_5_gram7 box21897_5_gram10
private theorem box21897_5_gram6_checked : box21897_5_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box21897_5_gram6_run box21897_5_gram6_left_eq box21897_5_gram6_right_eq box21897_5_gram7_checked box21897_5_gram10_checked

def box21897_5_gram4 : Tree 12 := .split 9 0x213032102153a15221303210215321303210 1 10 (127555309738312) box21897_5_gram5 box21897_5_gram6
private theorem box21897_5_gram4_checked : box21897_5_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_5_gram4_run box21897_5_gram4_left_eq box21897_5_gram4_right_eq box21897_5_gram5_checked box21897_5_gram6_checked

def box21897_5_gram0 : Tree 12 := .split 11 0x21535371805150212130321073852153735121303210 3 10 (-103307692897577) box21897_5_gram1 box21897_5_gram4
private theorem box21897_5_gram0_checked : box21897_5_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_5_start = true :=
  Tree.checkToFrom_split_eq box21897_5_gram0_run box21897_5_gram0_left_eq box21897_5_gram0_right_eq box21897_5_gram1_checked box21897_5_gram4_checked

def box21897_5 : CoherenceTree 12 := .box box21897_5_gram0

theorem box21897_5_checked : box21897_5.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21897_5_gram0)
    box21897_5_start_eq box21897_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
