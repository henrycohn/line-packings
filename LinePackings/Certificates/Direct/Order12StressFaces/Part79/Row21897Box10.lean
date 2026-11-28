module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box21897_10_start : Option (Grid 12) := box21897_10_startRows.map Grid.ofRows
private theorem box21897_10_start_eq : (some (angleStart row21897Pattern row21897Cuts (207482242207841, 207851678114774))) = box21897_10_start := by decide +kernel

private def box21897_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_start.bind (run row21897Orientation.signs 18 0x5031213073852153537132107385215353715021213032107385a1855371735121303210))).map Grid.toRows)
private def box21897_10_gram0_run0 : Option (Grid 12) := box21897_10_gram0_run0Rows.map Grid.ofRows
private theorem box21897_10_gram0_run0_eq : (box21897_10_start.bind (run row21897Orientation.signs 18 0x5031213073852153537132107385215353715021213032107385a1855371735121303210)) = box21897_10_gram0_run0 := by decide +kernel

private theorem box21897_10_gram0_run : box21897_10_start.bind (run row21897Orientation.signs 18 0x5031213073852153537132107385215353715021213032107385a1855371735121303210) = box21897_10_gram0_run0 :=
  box21897_10_gram0_run0_eq

private def box21897_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram0_run0 0 0 1 10 (129477731668083) false).map Grid.toRows)
private def box21897_10_gram0_left : Option (Grid 12) := box21897_10_gram0_leftRows.map Grid.ofRows
private theorem box21897_10_gram0_left_eq : splitChild? row21897Orientation.signs box21897_10_gram0_run0 0 0 1 10 (129477731668083) false = box21897_10_gram0_left := by decide +kernel

private def box21897_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram0_run0 0 0 1 10 (129477731668083) true).map Grid.toRows)
private def box21897_10_gram0_right : Option (Grid 12) := box21897_10_gram0_rightRows.map Grid.ofRows
private theorem box21897_10_gram0_right_eq : splitChild? row21897Orientation.signs box21897_10_gram0_run0 0 0 1 10 (129477731668083) true = box21897_10_gram0_right := by decide +kernel

private def box21897_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram0_left.bind (run row21897Orientation.signs 25 0x321063728032703276a1b2a1a05121303210825321303210a152213032102130321082712130321061a521a5a75121303210))).map Grid.toRows)
private def box21897_10_gram1_run0 : Option (Grid 12) := box21897_10_gram1_run0Rows.map Grid.ofRows
private theorem box21897_10_gram1_run0_eq : (box21897_10_gram0_left.bind (run row21897Orientation.signs 25 0x321063728032703276a1b2a1a05121303210825321303210a152213032102130321082712130321061a521a5a75121303210)) = box21897_10_gram1_run0 := by decide +kernel

private theorem box21897_10_gram1_run : box21897_10_gram0_left.bind (run row21897Orientation.signs 25 0x321063728032703276a1b2a1a05121303210825321303210a152213032102130321082712130321061a521a5a75121303210) = box21897_10_gram1_run0 :=
  box21897_10_gram1_run0_eq

private def box21897_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram1_run0 0 0 3 10 (-91419351503754) false).map Grid.toRows)
private def box21897_10_gram1_left : Option (Grid 12) := box21897_10_gram1_leftRows.map Grid.ofRows
private theorem box21897_10_gram1_left_eq : splitChild? row21897Orientation.signs box21897_10_gram1_run0 0 0 3 10 (-91419351503754) false = box21897_10_gram1_left := by decide +kernel

private def box21897_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram1_run0 0 0 3 10 (-91419351503754) true).map Grid.toRows)
private def box21897_10_gram1_right : Option (Grid 12) := box21897_10_gram1_rightRows.map Grid.ofRows
private theorem box21897_10_gram1_right_eq : splitChild? row21897Orientation.signs box21897_10_gram1_run0 0 0 3 10 (-91419351503754) true = box21897_10_gram1_right := by decide +kernel

private def box21897_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram1_left.bind (run row21897Orientation.signs 32 0x73a861a470a4a6746072a732763263b973a8a73273a8a732b64073a870a46072a732a94073a870a4a73240b1946073a8b1a5b352a352a152b0527642a732a02173a8b2a5a083a253425343a2a352a152a73254a1a253a35273a8a743))).map Grid.toRows)
private def box21897_10_gram2_run0 : Option (Grid 12) := box21897_10_gram2_run0Rows.map Grid.ofRows
private theorem box21897_10_gram2_run0_eq : (box21897_10_gram1_left.bind (run row21897Orientation.signs 32 0x73a861a470a4a6746072a732763263b973a8a73273a8a732b64073a870a46072a732a94073a870a4a73240b1946073a8b1a5b352a352a152b0527642a732a02173a8b2a5a083a253425343a2a352a152a73254a1a253a35273a8a743)) = box21897_10_gram2_run0 := by decide +kernel

private def box21897_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram2_run0.bind (run row21897Orientation.signs 14 0x73a861a470a4a6746072a732763263b973a8a73273a8a732b64073a8))).map Grid.toRows)
private def box21897_10_gram2_run32 : Option (Grid 12) := box21897_10_gram2_run32Rows.map Grid.ofRows
private theorem box21897_10_gram2_run32_eq : (box21897_10_gram2_run0.bind (run row21897Orientation.signs 14 0x73a861a470a4a6746072a732763263b973a8a73273a8a732b64073a8)) = box21897_10_gram2_run32 := by decide +kernel

private theorem box21897_10_gram2_run : box21897_10_gram1_left.bind (run row21897Orientation.signs 46 0x73a861a470a4a6746072a732763263b973a8a73273a8a732b64073a870a46072a732a94073a870a4a73240b1946073a8b1a5b352a352a152b0527642a732a02173a8b2a5a083a253425343a2a352a152a73254a1a253a35273a8a743) = box21897_10_gram2_run32 :=
  run_from_eq row21897Orientation.signs 32 14 0x73a861a470a4a6746072a732763263b973a8a73273a8a732b64073a870a46072a732a94073a870a4a73240b1946073a8b1a5b352a352a152b0527642a732a02173a8b2a5a083a253425343a2a352a152a73254a1a253a35273a8a743 box21897_10_gram2_run0_eq (box21897_10_gram2_run32_eq)

private def box21897_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram2_run32 0 0 1 10 (97612008071501) false).map Grid.toRows)
private def box21897_10_gram2_left : Option (Grid 12) := box21897_10_gram2_leftRows.map Grid.ofRows
private theorem box21897_10_gram2_left_eq : splitChild? row21897Orientation.signs box21897_10_gram2_run32 0 0 1 10 (97612008071501) false = box21897_10_gram2_left := by decide +kernel

private def box21897_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram2_run32 0 0 1 10 (97612008071501) true).map Grid.toRows)
private def box21897_10_gram2_right : Option (Grid 12) := box21897_10_gram2_rightRows.map Grid.ofRows
private theorem box21897_10_gram2_right_eq : splitChild? row21897Orientation.signs box21897_10_gram2_run32 0 0 1 10 (97612008071501) true = box21897_10_gram2_right := by decide +kernel

private def box21897_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram2_left.bind (run row21897Orientation.signs 2 0x765454a1))).map Grid.toRows)
private def box21897_10_gram3_run0 : Option (Grid 12) := box21897_10_gram3_run0Rows.map Grid.ofRows
private theorem box21897_10_gram3_run0_eq : (box21897_10_gram2_left.bind (run row21897Orientation.signs 2 0x765454a1)) = box21897_10_gram3_run0 := by decide +kernel

private theorem box21897_10_gram3_run : box21897_10_gram2_left.bind (run row21897Orientation.signs 2 0x765454a1) = box21897_10_gram3_run0 :=
  box21897_10_gram3_run0_eq

def box21897_10_gram3 : Tree 12 := .close 2 0x765454a1
private theorem box21897_10_gram3_checked : box21897_10_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box21897_10_gram3_run (by decide +kernel)

private def box21897_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram2_right.bind (run row21897Orientation.signs 32 0xa396a9b5a674a783a963956363727362a7326532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a67465a3a25363726072a732b6a1a051a321a960))).map Grid.toRows)
private def box21897_10_gram4_run0 : Option (Grid 12) := box21897_10_gram4_run0Rows.map Grid.ofRows
private theorem box21897_10_gram4_run0_eq : (box21897_10_gram2_right.bind (run row21897Orientation.signs 32 0xa396a9b5a674a783a963956363727362a7326532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a67465a3a25363726072a732b6a1a051a321a960)) = box21897_10_gram4_run0 := by decide +kernel

private def box21897_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram4_run0.bind (run row21897Orientation.signs 8 0xa396a9b5a674a783a963956363727362))).map Grid.toRows)
private def box21897_10_gram4_run32 : Option (Grid 12) := box21897_10_gram4_run32Rows.map Grid.ofRows
private theorem box21897_10_gram4_run32_eq : (box21897_10_gram4_run0.bind (run row21897Orientation.signs 8 0xa396a9b5a674a783a963956363727362)) = box21897_10_gram4_run32 := by decide +kernel

private theorem box21897_10_gram4_run : box21897_10_gram2_right.bind (run row21897Orientation.signs 40 0xa396a9b5a674a783a963956363727362a7326532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a67465a3a25363726072a732b6a1a051a321a960) = box21897_10_gram4_run32 :=
  run_from_eq row21897Orientation.signs 32 8 0xa396a9b5a674a783a963956363727362a7326532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a67465a3a25363726072a732b6a1a051a321a960 box21897_10_gram4_run0_eq (box21897_10_gram4_run32_eq)

def box21897_10_gram4 : Tree 12 := .close 40 0xa396a9b5a674a783a963956363727362a7326532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a67465a3a25363726072a732b6a1a051a321a960
private theorem box21897_10_gram4_checked : box21897_10_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box21897_10_gram4_run (by decide +kernel)

def box21897_10_gram2 : Tree 12 := .split 46 0x73a861a470a4a6746072a732763263b973a8a73273a8a732b64073a870a46072a732a94073a870a4a73240b1946073a8b1a5b352a352a152b0527642a732a02173a8b2a5a083a253425343a2a352a152a73254a1a253a35273a8a743 1 10 (97612008071501) box21897_10_gram3 box21897_10_gram4
private theorem box21897_10_gram2_checked : box21897_10_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box21897_10_gram2_run box21897_10_gram2_left_eq box21897_10_gram2_right_eq box21897_10_gram3_checked box21897_10_gram4_checked

private def box21897_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram1_right.bind (run row21897Orientation.signs 32 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751a0515031a96095ba63b9a9b5b3a5738561a470a4a67471646072b6a15371a751a0515031738561a470a4a674716476325371a75195ba63b9b3a571647632b6a15371a96063b961a4a67460727632b6a1654163b961a470a4a674764240b1b6a14251a674b352b052a73276a154a1b2a1a051a321a021b1a561a4a674a732a132))).map Grid.toRows)
private def box21897_10_gram5_run0 : Option (Grid 12) := box21897_10_gram5_run0Rows.map Grid.ofRows
private theorem box21897_10_gram5_run0_eq : (box21897_10_gram1_right.bind (run row21897Orientation.signs 32 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751a0515031a96095ba63b9a9b5b3a5738561a470a4a67471646072b6a15371a751a0515031738561a470a4a674716476325371a75195ba63b9b3a571647632b6a15371a96063b961a4a67460727632b6a1654163b961a470a4a674764240b1b6a14251a674b352b052a73276a154a1b2a1a051a321a021b1a561a4a674a732a132)) = box21897_10_gram5_run0 := by decide +kernel

private def box21897_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram5_run0.bind (run row21897Orientation.signs 32 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751a0515031a96095ba63b9a9b5b3a5738561a470a4a67471646072b6a15371a751a0515031738561a470a4a674716476325371a75195ba63b9b3a571647632b6a1))).map Grid.toRows)
private def box21897_10_gram5_run32 : Option (Grid 12) := box21897_10_gram5_run32Rows.map Grid.ofRows
private theorem box21897_10_gram5_run32_eq : (box21897_10_gram5_run0.bind (run row21897Orientation.signs 32 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751a0515031a96095ba63b9a9b5b3a5738561a470a4a67471646072b6a15371a751a0515031738561a470a4a674716476325371a75195ba63b9b3a571647632b6a1)) = box21897_10_gram5_run32 := by decide +kernel

private def box21897_10_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram5_run32.bind (run row21897Orientation.signs 32 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751))).map Grid.toRows)
private def box21897_10_gram5_run64 : Option (Grid 12) := box21897_10_gram5_run64Rows.map Grid.ofRows
private theorem box21897_10_gram5_run64_eq : (box21897_10_gram5_run32.bind (run row21897Orientation.signs 32 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751)) = box21897_10_gram5_run64 := by decide +kernel

private def box21897_10_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram5_run64.bind (run row21897Orientation.signs 24 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba))).map Grid.toRows)
private def box21897_10_gram5_run96 : Option (Grid 12) := box21897_10_gram5_run96Rows.map Grid.ofRows
private theorem box21897_10_gram5_run96_eq : (box21897_10_gram5_run64.bind (run row21897Orientation.signs 24 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba)) = box21897_10_gram5_run96 := by decide +kernel

private theorem box21897_10_gram5_run : box21897_10_gram1_right.bind (run row21897Orientation.signs 120 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751a0515031a96095ba63b9a9b5b3a5738561a470a4a67471646072b6a15371a751a0515031738561a470a4a674716476325371a75195ba63b9b3a571647632b6a15371a96063b961a4a67460727632b6a1654163b961a470a4a674764240b1b6a14251a674b352b052a73276a154a1b2a1a051a321a021b1a561a4a674a732a132) = box21897_10_gram5_run96 :=
  run_from_eq row21897Orientation.signs 32 88 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751a0515031a96095ba63b9a9b5b3a5738561a470a4a67471646072b6a15371a751a0515031738561a470a4a674716476325371a75195ba63b9b3a571647632b6a15371a96063b961a4a67460727632b6a1654163b961a470a4a674764240b1b6a14251a674b352b052a73276a154a1b2a1a051a321a021b1a561a4a674a732a132 box21897_10_gram5_run0_eq (run_from_eq row21897Orientation.signs 32 56 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751a0515031a96095ba63b9a9b5b3a5738561a470a4a67471646072b6a15371a751a0515031738561a470a4a674716476325371a75195ba63b9b3a571647632b6a1 box21897_10_gram5_run32_eq (run_from_eq row21897Orientation.signs 32 24 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751 box21897_10_gram5_run64_eq (box21897_10_gram5_run96_eq)))

def box21897_10_gram5 : Tree 12 := .close 120 0xa396a9b5a6749563a73265325371a75195ba63b9a9b5b6a5b3a57385a67471649563a732763265325371a751a96095ba63b9a9b5b6a5b3a5738561a4a674716495636072a732763265325371a751a96095ba63b9a9b5b3a5738561a470a4a67471646072a73276327032b6a15371a751a0515031a96095ba63b9a9b5b3a5738561a470a4a67471646072b6a15371a751a0515031738561a470a4a674716476325371a75195ba63b9b3a571647632b6a15371a96063b961a4a67460727632b6a1654163b961a470a4a674764240b1b6a14251a674b352b052a73276a154a1b2a1a051a321a021b1a561a4a674a732a132
private theorem box21897_10_gram5_checked : box21897_10_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box21897_10_gram5_run (by decide +kernel)

def box21897_10_gram1 : Tree 12 := .split 25 0x321063728032703276a1b2a1a05121303210825321303210a152213032102130321082712130321061a521a5a75121303210 3 10 (-91419351503754) box21897_10_gram2 box21897_10_gram5
private theorem box21897_10_gram1_checked : box21897_10_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box21897_10_gram1_run box21897_10_gram1_left_eq box21897_10_gram1_right_eq box21897_10_gram2_checked box21897_10_gram5_checked

private def box21897_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram0_right.bind (run row21897Orientation.signs 15 0x3210215321303210215321303210215321303210b1a52153a78121303210))).map Grid.toRows)
private def box21897_10_gram6_run0 : Option (Grid 12) := box21897_10_gram6_run0Rows.map Grid.ofRows
private theorem box21897_10_gram6_run0_eq : (box21897_10_gram0_right.bind (run row21897Orientation.signs 15 0x3210215321303210215321303210215321303210b1a52153a78121303210)) = box21897_10_gram6_run0 := by decide +kernel

private theorem box21897_10_gram6_run : box21897_10_gram0_right.bind (run row21897Orientation.signs 15 0x3210215321303210215321303210215321303210b1a52153a78121303210) = box21897_10_gram6_run0 :=
  box21897_10_gram6_run0_eq

private def box21897_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram6_run0 0 0 3 10 (-66025893261771) false).map Grid.toRows)
private def box21897_10_gram6_left : Option (Grid 12) := box21897_10_gram6_leftRows.map Grid.ofRows
private theorem box21897_10_gram6_left_eq : splitChild? row21897Orientation.signs box21897_10_gram6_run0 0 0 3 10 (-66025893261771) false = box21897_10_gram6_left := by decide +kernel

private def box21897_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram6_run0 0 0 3 10 (-66025893261771) true).map Grid.toRows)
private def box21897_10_gram6_right : Option (Grid 12) := box21897_10_gram6_rightRows.map Grid.ofRows
private theorem box21897_10_gram6_right_eq : splitChild? row21897Orientation.signs box21897_10_gram6_run0 0 0 3 10 (-66025893261771) true = box21897_10_gram6_right := by decide +kernel

private def box21897_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram6_left.bind (run row21897Orientation.signs 20 0x40515031215354b154a15371b1a57385a153537121303210738571a4a1532153a351537171a4a132))).map Grid.toRows)
private def box21897_10_gram7_run0 : Option (Grid 12) := box21897_10_gram7_run0Rows.map Grid.ofRows
private theorem box21897_10_gram7_run0_eq : (box21897_10_gram6_left.bind (run row21897Orientation.signs 20 0x40515031215354b154a15371b1a57385a153537121303210738571a4a1532153a351537171a4a132)) = box21897_10_gram7_run0 := by decide +kernel

private theorem box21897_10_gram7_run : box21897_10_gram6_left.bind (run row21897Orientation.signs 20 0x40515031215354b154a15371b1a57385a153537121303210738571a4a1532153a351537171a4a132) = box21897_10_gram7_run0 :=
  box21897_10_gram7_run0_eq

private def box21897_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram7_run0 0 0 1 10 (152713491211100) false).map Grid.toRows)
private def box21897_10_gram7_left : Option (Grid 12) := box21897_10_gram7_leftRows.map Grid.ofRows
private theorem box21897_10_gram7_left_eq : splitChild? row21897Orientation.signs box21897_10_gram7_run0 0 0 1 10 (152713491211100) false = box21897_10_gram7_left := by decide +kernel

private def box21897_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram7_run0 0 0 1 10 (152713491211100) true).map Grid.toRows)
private def box21897_10_gram7_right : Option (Grid 12) := box21897_10_gram7_rightRows.map Grid.ofRows
private theorem box21897_10_gram7_right_eq : splitChild? row21897Orientation.signs box21897_10_gram7_run0 0 0 1 10 (152713491211100) true = box21897_10_gram7_right := by decide +kernel

private def box21897_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram7_left.bind (run row21897Orientation.signs 32 0xb1a4b493945353419460436095ba63b9b396a9b595439043637260727632705194b0b690a96094604360b640321095ba63b9a9b570a4b0949543904363726072b05276427532b25170514051b34142a0a9609460b6402130321095bab4a570a4a6746072b0527642753254b14351b251b0517051405142a0a96021303210b1a521a570a4753254a143a1a751a05121303210))).map Grid.toRows)
private def box21897_10_gram8_run0 : Option (Grid 12) := box21897_10_gram8_run0Rows.map Grid.ofRows
private theorem box21897_10_gram8_run0_eq : (box21897_10_gram7_left.bind (run row21897Orientation.signs 32 0xb1a4b493945353419460436095ba63b9b396a9b595439043637260727632705194b0b690a96094604360b640321095ba63b9a9b570a4b0949543904363726072b05276427532b25170514051b34142a0a9609460b6402130321095bab4a570a4a6746072b0527642753254b14351b251b0517051405142a0a96021303210b1a521a570a4753254a143a1a751a05121303210)) = box21897_10_gram8_run0 := by decide +kernel

private def box21897_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram8_run0.bind (run row21897Orientation.signs 32 0xb1a4b493945353419460436095ba63b9b396a9b595439043637260727632705194b0b690a96094604360b640321095ba63b9a9b570a4b0949543904363726072b05276427532b25170514051b34142a0a960))).map Grid.toRows)
private def box21897_10_gram8_run32 : Option (Grid 12) := box21897_10_gram8_run32Rows.map Grid.ofRows
private theorem box21897_10_gram8_run32_eq : (box21897_10_gram8_run0.bind (run row21897Orientation.signs 32 0xb1a4b493945353419460436095ba63b9b396a9b595439043637260727632705194b0b690a96094604360b640321095ba63b9a9b570a4b0949543904363726072b05276427532b25170514051b34142a0a960)) = box21897_10_gram8_run32 := by decide +kernel

private def box21897_10_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram8_run32.bind (run row21897Orientation.signs 9 0xb1a4b493945353419460436095ba63b9b396))).map Grid.toRows)
private def box21897_10_gram8_run64 : Option (Grid 12) := box21897_10_gram8_run64Rows.map Grid.ofRows
private theorem box21897_10_gram8_run64_eq : (box21897_10_gram8_run32.bind (run row21897Orientation.signs 9 0xb1a4b493945353419460436095ba63b9b396)) = box21897_10_gram8_run64 := by decide +kernel

private theorem box21897_10_gram8_run : box21897_10_gram7_left.bind (run row21897Orientation.signs 73 0xb1a4b493945353419460436095ba63b9b396a9b595439043637260727632705194b0b690a96094604360b640321095ba63b9a9b570a4b0949543904363726072b05276427532b25170514051b34142a0a9609460b6402130321095bab4a570a4a6746072b0527642753254b14351b251b0517051405142a0a96021303210b1a521a570a4753254a143a1a751a05121303210) = box21897_10_gram8_run64 :=
  run_from_eq row21897Orientation.signs 32 41 0xb1a4b493945353419460436095ba63b9b396a9b595439043637260727632705194b0b690a96094604360b640321095ba63b9a9b570a4b0949543904363726072b05276427532b25170514051b34142a0a9609460b6402130321095bab4a570a4a6746072b0527642753254b14351b251b0517051405142a0a96021303210b1a521a570a4753254a143a1a751a05121303210 box21897_10_gram8_run0_eq (run_from_eq row21897Orientation.signs 32 9 0xb1a4b493945353419460436095ba63b9b396a9b595439043637260727632705194b0b690a96094604360b640321095ba63b9a9b570a4b0949543904363726072b05276427532b25170514051b34142a0a960 box21897_10_gram8_run32_eq (box21897_10_gram8_run64_eq))

def box21897_10_gram8 : Tree 12 := .close 73 0xb1a4b493945353419460436095ba63b9b396a9b595439043637260727632705194b0b690a96094604360b640321095ba63b9a9b570a4b0949543904363726072b05276427532b25170514051b34142a0a9609460b6402130321095bab4a570a4a6746072b0527642753254b14351b251b0517051405142a0a96021303210b1a521a570a4753254a143a1a751a05121303210
private theorem box21897_10_gram8_checked : box21897_10_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box21897_10_gram8_run (by decide +kernel)

private def box21897_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram7_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_10_gram9_run0 : Option (Grid 12) := box21897_10_gram9_run0Rows.map Grid.ofRows
private theorem box21897_10_gram9_run0_eq : (box21897_10_gram7_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_10_gram9_run0 := by decide +kernel

private theorem box21897_10_gram9_run : box21897_10_gram7_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_10_gram9_run0 :=
  box21897_10_gram9_run0_eq

def box21897_10_gram9 : Tree 12 := .close 1 0xa031
private theorem box21897_10_gram9_checked : box21897_10_gram9.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box21897_10_gram9_run (by decide +kernel)

def box21897_10_gram7 : Tree 12 := .split 20 0x40515031215354b154a15371b1a57385a153537121303210738571a4a1532153a351537171a4a132 1 10 (152713491211100) box21897_10_gram8 box21897_10_gram9
private theorem box21897_10_gram7_checked : box21897_10_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box21897_10_gram7_run box21897_10_gram7_left_eq box21897_10_gram7_right_eq box21897_10_gram8_checked box21897_10_gram9_checked

private def box21897_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram6_right.bind (run row21897Orientation.signs 4 0xb7a8b8a3b031b3a5))).map Grid.toRows)
private def box21897_10_gram10_run0 : Option (Grid 12) := box21897_10_gram10_run0Rows.map Grid.ofRows
private theorem box21897_10_gram10_run0_eq : (box21897_10_gram6_right.bind (run row21897Orientation.signs 4 0xb7a8b8a3b031b3a5)) = box21897_10_gram10_run0 := by decide +kernel

private theorem box21897_10_gram10_run : box21897_10_gram6_right.bind (run row21897Orientation.signs 4 0xb7a8b8a3b031b3a5) = box21897_10_gram10_run0 :=
  box21897_10_gram10_run0_eq

private def box21897_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram10_run0 0 0 1 10 (167501189343929) false).map Grid.toRows)
private def box21897_10_gram10_left : Option (Grid 12) := box21897_10_gram10_leftRows.map Grid.ofRows
private theorem box21897_10_gram10_left_eq : splitChild? row21897Orientation.signs box21897_10_gram10_run0 0 0 1 10 (167501189343929) false = box21897_10_gram10_left := by decide +kernel

private def box21897_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram10_run0 0 0 1 10 (167501189343929) true).map Grid.toRows)
private def box21897_10_gram10_right : Option (Grid 12) := box21897_10_gram10_rightRows.map Grid.ofRows
private theorem box21897_10_gram10_right_eq : splitChild? row21897Orientation.signs box21897_10_gram10_run0 0 0 1 10 (167501189343929) true = box21897_10_gram10_right := by decide +kernel

private def box21897_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram10_left.bind (run row21897Orientation.signs 32 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a521536072753270513210a3b9a960213032102153607270a4a6747653753265325371a05163b9b3a5738570515031b6402130321021536072b05275325371b251b051705150313210738570a476a363b95371b64021303210738565a3215363726072b05276427532b251b05140517031503142a054b15371a751b1a571a454a1a051))).map Grid.toRows)
private def box21897_10_gram11_run0 : Option (Grid 12) := box21897_10_gram11_run0Rows.map Grid.ofRows
private theorem box21897_10_gram11_run0_eq : (box21897_10_gram10_left.bind (run row21897Orientation.signs 32 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a521536072753270513210a3b9a960213032102153607270a4a6747653753265325371a05163b9b3a5738570515031b6402130321021536072b05275325371b251b051705150313210738570a476a363b95371b64021303210738565a3215363726072b05276427532b251b05140517031503142a054b15371a751b1a571a454a1a051)) = box21897_10_gram11_run0 := by decide +kernel

private def box21897_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram11_run0.bind (run row21897Orientation.signs 32 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a521536072753270513210a3b9a960213032102153607270a4a6747653753265325371a05163b9b3a5738570515031b6402130321021536072b05275325371b251b051))).map Grid.toRows)
private def box21897_10_gram11_run32 : Option (Grid 12) := box21897_10_gram11_run32Rows.map Grid.ofRows
private theorem box21897_10_gram11_run32_eq : (box21897_10_gram11_run0.bind (run row21897Orientation.signs 32 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a521536072753270513210a3b9a960213032102153607270a4a6747653753265325371a05163b9b3a5738570515031b6402130321021536072b05275325371b251b051)) = box21897_10_gram11_run32 := by decide +kernel

private def box21897_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram11_run32.bind (run row21897Orientation.signs 13 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a52153))).map Grid.toRows)
private def box21897_10_gram11_run64 : Option (Grid 12) := box21897_10_gram11_run64Rows.map Grid.ofRows
private theorem box21897_10_gram11_run64_eq : (box21897_10_gram11_run32.bind (run row21897Orientation.signs 13 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a52153)) = box21897_10_gram11_run64 := by decide +kernel

private theorem box21897_10_gram11_run : box21897_10_gram10_left.bind (run row21897Orientation.signs 77 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a521536072753270513210a3b9a960213032102153607270a4a6747653753265325371a05163b9b3a5738570515031b6402130321021536072b05275325371b251b051705150313210738570a476a363b95371b64021303210738565a3215363726072b05276427532b251b05140517031503142a054b15371a751b1a571a454a1a051) = box21897_10_gram11_run64 :=
  run_from_eq row21897Orientation.signs 32 45 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a521536072753270513210a3b9a960213032102153607270a4a6747653753265325371a05163b9b3a5738570515031b6402130321021536072b05275325371b251b051705150313210738570a476a363b95371b64021303210738565a3215363726072b05276427532b251b05140517031503142a054b15371a751b1a571a454a1a051 box21897_10_gram11_run0_eq (run_from_eq row21897Orientation.signs 32 13 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a521536072753270513210a3b9a960213032102153607270a4a6747653753265325371a05163b9b3a5738570515031b6402130321021536072b05275325371b251b051 box21897_10_gram11_run32_eq (box21897_10_gram11_run64_eq))

private def box21897_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram11_run64 0 0 1 10 (148489460506006) false).map Grid.toRows)
private def box21897_10_gram11_left : Option (Grid 12) := box21897_10_gram11_leftRows.map Grid.ofRows
private theorem box21897_10_gram11_left_eq : splitChild? row21897Orientation.signs box21897_10_gram11_run64 0 0 1 10 (148489460506006) false = box21897_10_gram11_left := by decide +kernel

private def box21897_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_10_gram11_run64 0 0 1 10 (148489460506006) true).map Grid.toRows)
private def box21897_10_gram11_right : Option (Grid 12) := box21897_10_gram11_rightRows.map Grid.ofRows
private theorem box21897_10_gram11_right_eq : splitChild? row21897Orientation.signs box21897_10_gram11_run64 0 0 1 10 (148489460506006) true = box21897_10_gram11_right := by decide +kernel

private def box21897_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram11_left.bind (run row21897Orientation.signs 24 0xa63063b9b3a560727051b640a3b9b4a5b3a570a4b094a674b05276327532b4a154a1b2a1a751a051a960946021303210))).map Grid.toRows)
private def box21897_10_gram12_run0 : Option (Grid 12) := box21897_10_gram12_run0Rows.map Grid.ofRows
private theorem box21897_10_gram12_run0_eq : (box21897_10_gram11_left.bind (run row21897Orientation.signs 24 0xa63063b9b3a560727051b640a3b9b4a5b3a570a4b094a674b05276327532b4a154a1b2a1a751a051a960946021303210)) = box21897_10_gram12_run0 := by decide +kernel

private theorem box21897_10_gram12_run : box21897_10_gram11_left.bind (run row21897Orientation.signs 24 0xa63063b9b3a560727051b640a3b9b4a5b3a570a4b094a674b05276327532b4a154a1b2a1a751a051a960946021303210) = box21897_10_gram12_run0 :=
  box21897_10_gram12_run0_eq

def box21897_10_gram12 : Tree 12 := .close 24 0xa63063b9b3a560727051b640a3b9b4a5b3a570a4b094a674b05276327532b4a154a1b2a1a751a051a960946021303210
private theorem box21897_10_gram12_checked : box21897_10_gram12.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box21897_10_gram12_run (by decide +kernel)

private def box21897_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram11_right.bind (run row21897Orientation.signs 31 0x643063b943b9b396b4a5b3a5b693607254b170b140b15371b751435194b063a0b640b4a5b1a571a470a4b094a674b054b7a1b4a154a143a1a781a0519460))).map Grid.toRows)
private def box21897_10_gram13_run0 : Option (Grid 12) := box21897_10_gram13_run0Rows.map Grid.ofRows
private theorem box21897_10_gram13_run0_eq : (box21897_10_gram11_right.bind (run row21897Orientation.signs 31 0x643063b943b9b396b4a5b3a5b693607254b170b140b15371b751435194b063a0b640b4a5b1a571a470a4b094a674b054b7a1b4a154a143a1a781a0519460)) = box21897_10_gram13_run0 := by decide +kernel

private theorem box21897_10_gram13_run : box21897_10_gram11_right.bind (run row21897Orientation.signs 31 0x643063b943b9b396b4a5b3a5b693607254b170b140b15371b751435194b063a0b640b4a5b1a571a470a4b094a674b054b7a1b4a154a143a1a781a0519460) = box21897_10_gram13_run0 :=
  box21897_10_gram13_run0_eq

def box21897_10_gram13 : Tree 12 := .close 31 0x643063b943b9b396b4a5b3a5b693607254b170b140b15371b751435194b063a0b640b4a5b1a571a470a4b094a674b054b7a1b4a154a143a1a781a0519460
private theorem box21897_10_gram13_checked : box21897_10_gram13.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box21897_10_gram13_run (by decide +kernel)

def box21897_10_gram11 : Tree 12 := .split 77 0xa3b963b9b3a5215360727051a960b64021303210a3b9b3a521536072753270513210a3b9a960213032102153607270a4a6747653753265325371a05163b9b3a5738570515031b6402130321021536072b05275325371b251b051705150313210738570a476a363b95371b64021303210738565a3215363726072b05276427532b251b05140517031503142a054b15371a751b1a571a454a1a051 1 10 (148489460506006) box21897_10_gram12 box21897_10_gram13
private theorem box21897_10_gram11_checked : box21897_10_gram11.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box21897_10_gram11_run box21897_10_gram11_left_eq box21897_10_gram11_right_eq box21897_10_gram12_checked box21897_10_gram13_checked

private def box21897_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram10_right.bind (run row21897Orientation.signs 32 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5a1857365b06571b470a4b674a67465a3b693a063a25321536372a73276327532653240b15371a35150312130321085ba63b9b7a8b096b3a5b1a57385a18571b471a4b674a674b69321536372a732b8a1a78153717351b051a03185ba63b9b7a8b3a5b1a571a4b674b054b7a365a381a3a25376a2a732b8a154a143a1a781a351))).map Grid.toRows)
private def box21897_10_gram14_run0 : Option (Grid 12) := box21897_10_gram14_run0Rows.map Grid.ofRows
private theorem box21897_10_gram14_run0_eq : (box21897_10_gram10_right.bind (run row21897Orientation.signs 32 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5a1857365b06571b470a4b674a67465a3b693a063a25321536372a73276327532653240b15371a35150312130321085ba63b9b7a8b096b3a5b1a57385a18571b471a4b674a674b69321536372a732b8a1a78153717351b051a03185ba63b9b7a8b3a5b1a571a4b674b054b7a365a381a3a25376a2a732b8a154a143a1a781a351)) = box21897_10_gram14_run0 := by decide +kernel

private def box21897_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram14_run0.bind (run row21897Orientation.signs 32 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5a1857365b06571b470a4b674a67465a3b693a063a25321536372a73276327532653240b15371a35150312130321085ba63b9b7a8b096b3a5b1a57385a18571b4))).map Grid.toRows)
private def box21897_10_gram14_run32 : Option (Grid 12) := box21897_10_gram14_run32Rows.map Grid.ofRows
private theorem box21897_10_gram14_run32_eq : (box21897_10_gram14_run0.bind (run row21897Orientation.signs 32 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5a1857365b06571b470a4b674a67465a3b693a063a25321536372a73276327532653240b15371a35150312130321085ba63b9b7a8b096b3a5b1a57385a18571b4)) = box21897_10_gram14_run32 := by decide +kernel

private def box21897_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram14_run32.bind (run row21897Orientation.signs 32 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5))).map Grid.toRows)
private def box21897_10_gram14_run64 : Option (Grid 12) := box21897_10_gram14_run64Rows.map Grid.ofRows
private theorem box21897_10_gram14_run64_eq : (box21897_10_gram14_run32.bind (run row21897Orientation.signs 32 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5)) = box21897_10_gram14_run64 := by decide +kernel

private def box21897_10_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_10_gram14_run64.bind (run row21897Orientation.signs 2 0xa164a154))).map Grid.toRows)
private def box21897_10_gram14_run96 : Option (Grid 12) := box21897_10_gram14_run96Rows.map Grid.ofRows
private theorem box21897_10_gram14_run96_eq : (box21897_10_gram14_run64.bind (run row21897Orientation.signs 2 0xa164a154)) = box21897_10_gram14_run96 := by decide +kernel

private theorem box21897_10_gram14_run : box21897_10_gram10_right.bind (run row21897Orientation.signs 98 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5a1857365b06571b470a4b674a67465a3b693a063a25321536372a73276327532653240b15371a35150312130321085ba63b9b7a8b096b3a5b1a57385a18571b471a4b674a674b69321536372a732b8a1a78153717351b051a03185ba63b9b7a8b3a5b1a571a4b674b054b7a365a381a3a25376a2a732b8a154a143a1a781a351) = box21897_10_gram14_run96 :=
  run_from_eq row21897Orientation.signs 32 66 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5a1857365b06571b470a4b674a67465a3b693a063a25321536372a73276327532653240b15371a35150312130321085ba63b9b7a8b096b3a5b1a57385a18571b471a4b674a674b69321536372a732b8a1a78153717351b051a03185ba63b9b7a8b3a5b1a571a4b674b054b7a365a381a3a25376a2a732b8a154a143a1a781a351 box21897_10_gram14_run0_eq (run_from_eq row21897Orientation.signs 32 34 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5a1857365b06571b470a4b674a67465a3b693a063a25321536372a73276327532653240b15371a35150312130321085ba63b9b7a8b096b3a5b1a57385a18571b4 box21897_10_gram14_run32_eq (run_from_eq row21897Orientation.signs 32 2 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5 box21897_10_gram14_run64_eq (box21897_10_gram14_run96_eq)))

def box21897_10_gram14 : Tree 12 := .close 98 0xa164a154a6536532a3515341543143606130321063b9b6a5b3a5a67465a36153215363726072a732653240b154a15371a3517351705150312130321063b9b096b3a5b1a5a1857365b06571b470a4b674a67465a3b693a063a25321536372a73276327532653240b15371a35150312130321085ba63b9b7a8b096b3a5b1a57385a18571b471a4b674a674b69321536372a732b8a1a78153717351b051a03185ba63b9b7a8b3a5b1a571a4b674b054b7a365a381a3a25376a2a732b8a154a143a1a781a351
private theorem box21897_10_gram14_checked : box21897_10_gram14.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box21897_10_gram14_run (by decide +kernel)

def box21897_10_gram10 : Tree 12 := .split 4 0xb7a8b8a3b031b3a5 1 10 (167501189343929) box21897_10_gram11 box21897_10_gram14
private theorem box21897_10_gram10_checked : box21897_10_gram10.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box21897_10_gram10_run box21897_10_gram10_left_eq box21897_10_gram10_right_eq box21897_10_gram11_checked box21897_10_gram14_checked

def box21897_10_gram6 : Tree 12 := .split 15 0x3210215321303210215321303210215321303210b1a52153a78121303210 3 10 (-66025893261771) box21897_10_gram7 box21897_10_gram10
private theorem box21897_10_gram6_checked : box21897_10_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_10_gram6_run box21897_10_gram6_left_eq box21897_10_gram6_right_eq box21897_10_gram7_checked box21897_10_gram10_checked

def box21897_10_gram0 : Tree 12 := .split 18 0x5031213073852153537132107385215353715021213032107385a1855371735121303210 1 10 (129477731668083) box21897_10_gram1 box21897_10_gram6
private theorem box21897_10_gram0_checked : box21897_10_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_10_start = true :=
  Tree.checkToFrom_split_eq box21897_10_gram0_run box21897_10_gram0_left_eq box21897_10_gram0_right_eq box21897_10_gram1_checked box21897_10_gram6_checked

def box21897_10 : CoherenceTree 12 := .box box21897_10_gram0

theorem box21897_10_checked : box21897_10.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21897_10_gram0)
    box21897_10_start_eq box21897_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
