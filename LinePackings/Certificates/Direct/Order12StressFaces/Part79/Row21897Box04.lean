module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box21897_4_start : Option (Grid 12) := box21897_4_startRows.map Grid.ofRows
private theorem box21897_4_start_eq : (some (angleStart row21897Pattern row21897Cuts (205265626766245, 205635062673177))) = box21897_4_start := by decide +kernel

private def box21897_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_start.bind (run row21897Orientation.signs 16 0x2130321073852130321021535371805150212130321073852153735121303210))).map Grid.toRows)
private def box21897_4_gram0_run0 : Option (Grid 12) := box21897_4_gram0_run0Rows.map Grid.ofRows
private theorem box21897_4_gram0_run0_eq : (box21897_4_start.bind (run row21897Orientation.signs 16 0x2130321073852130321021535371805150212130321073852153735121303210)) = box21897_4_gram0_run0 := by decide +kernel

private theorem box21897_4_gram0_run : box21897_4_start.bind (run row21897Orientation.signs 16 0x2130321073852130321021535371805150212130321073852153735121303210) = box21897_4_gram0_run0 :=
  box21897_4_gram0_run0_eq

private def box21897_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_4_gram0_run0 0 0 3 10 (-104001997246263) false).map Grid.toRows)
private def box21897_4_gram0_left : Option (Grid 12) := box21897_4_gram0_leftRows.map Grid.ofRows
private theorem box21897_4_gram0_left_eq : splitChild? row21897Orientation.signs box21897_4_gram0_run0 0 0 3 10 (-104001997246263) false = box21897_4_gram0_left := by decide +kernel

private def box21897_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_4_gram0_run0 0 0 3 10 (-104001997246263) true).map Grid.toRows)
private def box21897_4_gram0_right : Option (Grid 12) := box21897_4_gram0_rightRows.map Grid.ofRows
private theorem box21897_4_gram0_right_eq : splitChild? row21897Orientation.signs box21897_4_gram0_run0 0 0 3 10 (-104001997246263) true = box21897_4_gram0_right := by decide +kernel

private def box21897_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram0_left.bind (run row21897Orientation.signs 32 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba63b9a9b521a565a3a0836372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b052a132a032b2a15021a9602130321095baa9b521a5a152a132a032a9602130321095ba21a57642a132a032a9602130321021a5a08342734253a132a0322130321073a821a554a3a74343a2a352a13221303210))).map Grid.toRows)
private def box21897_4_gram1_run0 : Option (Grid 12) := box21897_4_gram1_run0Rows.map Grid.ofRows
private theorem box21897_4_gram1_run0_eq : (box21897_4_gram0_left.bind (run row21897Orientation.signs 32 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba63b9a9b521a565a3a0836372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b052a132a032b2a15021a9602130321095baa9b521a5a152a132a032a9602130321095ba21a57642a132a032a9602130321021a5a08342734253a132a0322130321073a821a554a3a74343a2a352a13221303210)) = box21897_4_gram1_run0 := by decide +kernel

private def box21897_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram1_run0.bind (run row21897Orientation.signs 32 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba63b9a9b521a565a3a0836372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b052a132a032b2a15021a9602130321095baa9b5))).map Grid.toRows)
private def box21897_4_gram1_run32 : Option (Grid 12) := box21897_4_gram1_run32Rows.map Grid.ofRows
private theorem box21897_4_gram1_run32_eq : (box21897_4_gram1_run0.bind (run row21897Orientation.signs 32 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba63b9a9b521a565a3a0836372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b052a132a032b2a15021a9602130321095baa9b5)) = box21897_4_gram1_run32 := by decide +kernel

private def box21897_4_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram1_run32.bind (run row21897Orientation.signs 32 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba))).map Grid.toRows)
private def box21897_4_gram1_run64 : Option (Grid 12) := box21897_4_gram1_run64Rows.map Grid.ofRows
private theorem box21897_4_gram1_run64_eq : (box21897_4_gram1_run32.bind (run row21897Orientation.signs 32 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba)) = box21897_4_gram1_run64 := by decide +kernel

private def box21897_4_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram1_run64.bind (run row21897Orientation.signs 7 0x6054659395636372321095ba63b9))).map Grid.toRows)
private def box21897_4_gram1_run96 : Option (Grid 12) := box21897_4_gram1_run96Rows.map Grid.ofRows
private theorem box21897_4_gram1_run96_eq : (box21897_4_gram1_run64.bind (run row21897Orientation.signs 7 0x6054659395636372321095ba63b9)) = box21897_4_gram1_run96 := by decide +kernel

private theorem box21897_4_gram1_run : box21897_4_gram0_left.bind (run row21897Orientation.signs 103 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba63b9a9b521a565a3a0836372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b052a132a032b2a15021a9602130321095baa9b521a5a152a132a032a9602130321095ba21a57642a132a032a9602130321021a5a08342734253a132a0322130321073a821a554a3a74343a2a352a13221303210) = box21897_4_gram1_run96 :=
  run_from_eq row21897Orientation.signs 32 71 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba63b9a9b521a565a3a0836372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b052a132a032b2a15021a9602130321095baa9b521a5a152a132a032a9602130321095ba21a57642a132a032a9602130321021a5a08342734253a132a0322130321073a821a554a3a74343a2a352a13221303210 box21897_4_gram1_run0_eq (run_from_eq row21897Orientation.signs 32 39 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba63b9a9b521a565a3a0836372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b052a132a032b2a15021a9602130321095baa9b5 box21897_4_gram1_run32_eq (run_from_eq row21897Orientation.signs 32 7 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba box21897_4_gram1_run64_eq (box21897_4_gram1_run96_eq)))

def box21897_4_gram1 : Tree 12 := .close 103 0x6054659395636372321095ba63b973a8a9b521a595636372b352a7326532a132b2a1a960b640321095ba63b973a8a9b521a57653b352a352b0527532a132a032b2a15021a960b6402130321095ba63b9a9b521a565a3a0836372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b052a132a032b2a15021a9602130321095baa9b521a5a152a132a032a9602130321095ba21a57642a132a032a9602130321021a5a08342734253a132a0322130321073a821a554a3a74343a2a352a13221303210
private theorem box21897_4_gram1_checked : box21897_4_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21897_4_gram1_run (by decide +kernel)

private def box21897_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram0_right.bind (run row21897Orientation.signs 9 0x21303210215321303210213032102153a152))).map Grid.toRows)
private def box21897_4_gram2_run0 : Option (Grid 12) := box21897_4_gram2_run0Rows.map Grid.ofRows
private theorem box21897_4_gram2_run0_eq : (box21897_4_gram0_right.bind (run row21897Orientation.signs 9 0x21303210215321303210213032102153a152)) = box21897_4_gram2_run0 := by decide +kernel

private theorem box21897_4_gram2_run : box21897_4_gram0_right.bind (run row21897Orientation.signs 9 0x21303210215321303210213032102153a152) = box21897_4_gram2_run0 :=
  box21897_4_gram2_run0_eq

private def box21897_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_4_gram2_run0 0 0 1 10 (127186476598006) false).map Grid.toRows)
private def box21897_4_gram2_left : Option (Grid 12) := box21897_4_gram2_leftRows.map Grid.ofRows
private theorem box21897_4_gram2_left_eq : splitChild? row21897Orientation.signs box21897_4_gram2_run0 0 0 1 10 (127186476598006) false = box21897_4_gram2_left := by decide +kernel

private def box21897_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_4_gram2_run0 0 0 1 10 (127186476598006) true).map Grid.toRows)
private def box21897_4_gram2_right : Option (Grid 12) := box21897_4_gram2_rightRows.map Grid.ofRows
private theorem box21897_4_gram2_right_eq : splitChild? row21897Orientation.signs box21897_4_gram2_run0 0 0 1 10 (127186476598006) true = box21897_4_gram2_right := by decide +kernel

private def box21897_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram2_left.bind (run row21897Orientation.signs 31 0x726363727362763263b9b6a5a674a73276326532321063b9b35276a1b2a1a781b64021303210b052a132b2a150212130321061a521a565a461a454a1a751))).map Grid.toRows)
private def box21897_4_gram3_run0 : Option (Grid 12) := box21897_4_gram3_run0Rows.map Grid.ofRows
private theorem box21897_4_gram3_run0_eq : (box21897_4_gram2_left.bind (run row21897Orientation.signs 31 0x726363727362763263b9b6a5a674a73276326532321063b9b35276a1b2a1a781b64021303210b052a132b2a150212130321061a521a565a461a454a1a751)) = box21897_4_gram3_run0 := by decide +kernel

private theorem box21897_4_gram3_run : box21897_4_gram2_left.bind (run row21897Orientation.signs 31 0x726363727362763263b9b6a5a674a73276326532321063b9b35276a1b2a1a781b64021303210b052a132b2a150212130321061a521a565a461a454a1a751) = box21897_4_gram3_run0 :=
  box21897_4_gram3_run0_eq

def box21897_4_gram3 : Tree 12 := .close 31 0x726363727362763263b9b6a5a674a73276326532321063b9b35276a1b2a1a781b64021303210b052a132b2a150212130321061a521a565a461a454a1a751
private theorem box21897_4_gram3_checked : box21897_4_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box21897_4_gram3_run (by decide +kernel)

private def box21897_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram2_right.bind (run row21897Orientation.signs 16 0x95baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa960a781a051))).map Grid.toRows)
private def box21897_4_gram4_run0 : Option (Grid 12) := box21897_4_gram4_run0Rows.map Grid.ofRows
private theorem box21897_4_gram4_run0_eq : (box21897_4_gram2_right.bind (run row21897Orientation.signs 16 0x95baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa960a781a051)) = box21897_4_gram4_run0 := by decide +kernel

private theorem box21897_4_gram4_run : box21897_4_gram2_right.bind (run row21897Orientation.signs 16 0x95baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa960a781a051) = box21897_4_gram4_run0 :=
  box21897_4_gram4_run0_eq

private def box21897_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_4_gram4_run0 0 0 3 10 (-60953468587087) false).map Grid.toRows)
private def box21897_4_gram4_left : Option (Grid 12) := box21897_4_gram4_leftRows.map Grid.ofRows
private theorem box21897_4_gram4_left_eq : splitChild? row21897Orientation.signs box21897_4_gram4_run0 0 0 3 10 (-60953468587087) false = box21897_4_gram4_left := by decide +kernel

private def box21897_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_4_gram4_run0 0 0 3 10 (-60953468587087) true).map Grid.toRows)
private def box21897_4_gram4_right : Option (Grid 12) := box21897_4_gram4_rightRows.map Grid.ofRows
private theorem box21897_4_gram4_right_eq : splitChild? row21897Orientation.signs box21897_4_gram4_run0 0 0 3 10 (-60953468587087) true = box21897_4_gram4_right := by decide +kernel

private def box21897_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram4_left.bind (run row21897Orientation.signs 32 0xa0512130321095baa9b5738598a32153a1325371a9602130321095baa9b5738571a42153a132a0512130321095baa9b52153a13253712130321095baa9b5a960a05195baa9b571a4a083a132))).map Grid.toRows)
private def box21897_4_gram5_run0 : Option (Grid 12) := box21897_4_gram5_run0Rows.map Grid.ofRows
private theorem box21897_4_gram5_run0_eq : (box21897_4_gram4_left.bind (run row21897Orientation.signs 32 0xa0512130321095baa9b5738598a32153a1325371a9602130321095baa9b5738571a42153a132a0512130321095baa9b52153a13253712130321095baa9b5a960a05195baa9b571a4a083a132)) = box21897_4_gram5_run0 := by decide +kernel

private def box21897_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram5_run0.bind (run row21897Orientation.signs 6 0xa0512130321095baa9b57385))).map Grid.toRows)
private def box21897_4_gram5_run32 : Option (Grid 12) := box21897_4_gram5_run32Rows.map Grid.ofRows
private theorem box21897_4_gram5_run32_eq : (box21897_4_gram5_run0.bind (run row21897Orientation.signs 6 0xa0512130321095baa9b57385)) = box21897_4_gram5_run32 := by decide +kernel

private theorem box21897_4_gram5_run : box21897_4_gram4_left.bind (run row21897Orientation.signs 38 0xa0512130321095baa9b5738598a32153a1325371a9602130321095baa9b5738571a42153a132a0512130321095baa9b52153a13253712130321095baa9b5a960a05195baa9b571a4a083a132) = box21897_4_gram5_run32 :=
  run_from_eq row21897Orientation.signs 32 6 0xa0512130321095baa9b5738598a32153a1325371a9602130321095baa9b5738571a42153a132a0512130321095baa9b52153a13253712130321095baa9b5a960a05195baa9b571a4a083a132 box21897_4_gram5_run0_eq (box21897_4_gram5_run32_eq)

private def box21897_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_4_gram5_run32 0 0 1 10 (155174394765529) false).map Grid.toRows)
private def box21897_4_gram5_left : Option (Grid 12) := box21897_4_gram5_leftRows.map Grid.ofRows
private theorem box21897_4_gram5_left_eq : splitChild? row21897Orientation.signs box21897_4_gram5_run32 0 0 1 10 (155174394765529) false = box21897_4_gram5_left := by decide +kernel

private def box21897_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_4_gram5_run32 0 0 1 10 (155174394765529) true).map Grid.toRows)
private def box21897_4_gram5_right : Option (Grid 12) := box21897_4_gram5_rightRows.map Grid.ofRows
private theorem box21897_4_gram5_right_eq : splitChild? row21897Orientation.signs box21897_4_gram5_run32 0 0 1 10 (155174394765529) true = box21897_4_gram5_right := by decide +kernel

private def box21897_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram5_left.bind (run row21897Orientation.signs 32 0x32b5b3945394b2a35493945343b153719460321095bab3a9a9b5739597649753945321539543764253714051502194602130321095baa9b5b4a57385215354b153714351405142a0a96095baa9b5b1a571a49783985354a143a1a0515021a96021303210))).map Grid.toRows)
private def box21897_4_gram6_run0 : Option (Grid 12) := box21897_4_gram6_run0Rows.map Grid.ofRows
private theorem box21897_4_gram6_run0_eq : (box21897_4_gram5_left.bind (run row21897Orientation.signs 32 0x32b5b3945394b2a35493945343b153719460321095bab3a9a9b5739597649753945321539543764253714051502194602130321095baa9b5b4a57385215354b153714351405142a0a96095baa9b5b1a571a49783985354a143a1a0515021a96021303210)) = box21897_4_gram6_run0 := by decide +kernel

private def box21897_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram6_run0.bind (run row21897Orientation.signs 18 0x32b5b3945394b2a35493945343b153719460321095bab3a9a9b573959764975394532153))).map Grid.toRows)
private def box21897_4_gram6_run32 : Option (Grid 12) := box21897_4_gram6_run32Rows.map Grid.ofRows
private theorem box21897_4_gram6_run32_eq : (box21897_4_gram6_run0.bind (run row21897Orientation.signs 18 0x32b5b3945394b2a35493945343b153719460321095bab3a9a9b573959764975394532153)) = box21897_4_gram6_run32 := by decide +kernel

private theorem box21897_4_gram6_run : box21897_4_gram5_left.bind (run row21897Orientation.signs 50 0x32b5b3945394b2a35493945343b153719460321095bab3a9a9b5739597649753945321539543764253714051502194602130321095baa9b5b4a57385215354b153714351405142a0a96095baa9b5b1a571a49783985354a143a1a0515021a96021303210) = box21897_4_gram6_run32 :=
  run_from_eq row21897Orientation.signs 32 18 0x32b5b3945394b2a35493945343b153719460321095bab3a9a9b5739597649753945321539543764253714051502194602130321095baa9b5b4a57385215354b153714351405142a0a96095baa9b5b1a571a49783985354a143a1a0515021a96021303210 box21897_4_gram6_run0_eq (box21897_4_gram6_run32_eq)

def box21897_4_gram6 : Tree 12 := .close 50 0x32b5b3945394b2a35493945343b153719460321095bab3a9a9b5739597649753945321539543764253714051502194602130321095baa9b5b4a57385215354b153714351405142a0a96095baa9b5b1a571a49783985354a143a1a0515021a96021303210
private theorem box21897_4_gram6_checked : box21897_4_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box21897_4_gram6_run (by decide +kernel)

private def box21897_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram5_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_4_gram7_run0 : Option (Grid 12) := box21897_4_gram7_run0Rows.map Grid.ofRows
private theorem box21897_4_gram7_run0_eq : (box21897_4_gram5_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_4_gram7_run0 := by decide +kernel

private theorem box21897_4_gram7_run : box21897_4_gram5_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_4_gram7_run0 :=
  box21897_4_gram7_run0_eq

def box21897_4_gram7 : Tree 12 := .close 1 0xa031
private theorem box21897_4_gram7_checked : box21897_4_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box21897_4_gram7_run (by decide +kernel)

def box21897_4_gram5 : Tree 12 := .split 38 0xa0512130321095baa9b5738598a32153a1325371a9602130321095baa9b5738571a42153a132a0512130321095baa9b52153a13253712130321095baa9b5a960a05195baa9b571a4a083a132 1 10 (155174394765529) box21897_4_gram6 box21897_4_gram7
private theorem box21897_4_gram5_checked : box21897_4_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box21897_4_gram5_run box21897_4_gram5_left_eq box21897_4_gram5_right_eq box21897_4_gram6_checked box21897_4_gram7_checked

private def box21897_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram4_right.bind (run row21897Orientation.signs 32 0xa932325121303210a3b932a992a6a9b5b3a595a392a3a25321535371a96095baa3b9b3a571a4a9b3a732a132a051a3b9b3a9b3a5a9b3a253a132a3b9b3a9b3a5a9b3a253a3b9b3a9a9b5b3a5))).map Grid.toRows)
private def box21897_4_gram8_run0 : Option (Grid 12) := box21897_4_gram8_run0Rows.map Grid.ofRows
private theorem box21897_4_gram8_run0_eq : (box21897_4_gram4_right.bind (run row21897Orientation.signs 32 0xa932325121303210a3b932a992a6a9b5b3a595a392a3a25321535371a96095baa3b9b3a571a4a9b3a732a132a051a3b9b3a9b3a5a9b3a253a132a3b9b3a9b3a5a9b3a253a3b9b3a9a9b5b3a5)) = box21897_4_gram8_run0 := by decide +kernel

private def box21897_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_4_gram8_run0.bind (run row21897Orientation.signs 6 0xa932325121303210a3b932a9))).map Grid.toRows)
private def box21897_4_gram8_run32 : Option (Grid 12) := box21897_4_gram8_run32Rows.map Grid.ofRows
private theorem box21897_4_gram8_run32_eq : (box21897_4_gram8_run0.bind (run row21897Orientation.signs 6 0xa932325121303210a3b932a9)) = box21897_4_gram8_run32 := by decide +kernel

private theorem box21897_4_gram8_run : box21897_4_gram4_right.bind (run row21897Orientation.signs 38 0xa932325121303210a3b932a992a6a9b5b3a595a392a3a25321535371a96095baa3b9b3a571a4a9b3a732a132a051a3b9b3a9b3a5a9b3a253a132a3b9b3a9b3a5a9b3a253a3b9b3a9a9b5b3a5) = box21897_4_gram8_run32 :=
  run_from_eq row21897Orientation.signs 32 6 0xa932325121303210a3b932a992a6a9b5b3a595a392a3a25321535371a96095baa3b9b3a571a4a9b3a732a132a051a3b9b3a9b3a5a9b3a253a132a3b9b3a9b3a5a9b3a253a3b9b3a9a9b5b3a5 box21897_4_gram8_run0_eq (box21897_4_gram8_run32_eq)

def box21897_4_gram8 : Tree 12 := .close 38 0xa932325121303210a3b932a992a6a9b5b3a595a392a3a25321535371a96095baa3b9b3a571a4a9b3a732a132a051a3b9b3a9b3a5a9b3a253a132a3b9b3a9b3a5a9b3a253a3b9b3a9a9b5b3a5
private theorem box21897_4_gram8_checked : box21897_4_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box21897_4_gram8_run (by decide +kernel)

def box21897_4_gram4 : Tree 12 := .split 16 0x95baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa960a781a051 3 10 (-60953468587087) box21897_4_gram5 box21897_4_gram8
private theorem box21897_4_gram4_checked : box21897_4_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box21897_4_gram4_run box21897_4_gram4_left_eq box21897_4_gram4_right_eq box21897_4_gram5_checked box21897_4_gram8_checked

def box21897_4_gram2 : Tree 12 := .split 9 0x21303210215321303210213032102153a152 1 10 (127186476598006) box21897_4_gram3 box21897_4_gram4
private theorem box21897_4_gram2_checked : box21897_4_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_4_gram2_run box21897_4_gram2_left_eq box21897_4_gram2_right_eq box21897_4_gram3_checked box21897_4_gram4_checked

def box21897_4_gram0 : Tree 12 := .split 16 0x2130321073852130321021535371805150212130321073852153735121303210 3 10 (-104001997246263) box21897_4_gram1 box21897_4_gram2
private theorem box21897_4_gram0_checked : box21897_4_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_4_start = true :=
  Tree.checkToFrom_split_eq box21897_4_gram0_run box21897_4_gram0_left_eq box21897_4_gram0_right_eq box21897_4_gram1_checked box21897_4_gram2_checked

def box21897_4 : CoherenceTree 12 := .box box21897_4_gram0

theorem box21897_4_checked : box21897_4.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21897_4_gram0)
    box21897_4_start_eq box21897_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
