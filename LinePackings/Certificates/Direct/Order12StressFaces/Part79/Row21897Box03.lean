module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box21897_3_start : Option (Grid 12) := box21897_3_startRows.map Grid.ofRows
private theorem box21897_3_start_eq : (some (angleStart row21897Pattern row21897Cuts (204896190859312, 205265626766245))) = box21897_3_start := by decide +kernel

private def box21897_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_start.bind (run row21897Orientation.signs 24 0x537121303210215321303210738521535371213032107385215321303210215380515021213032102153946021303210))).map Grid.toRows)
private def box21897_3_gram0_run0 : Option (Grid 12) := box21897_3_gram0_run0Rows.map Grid.ofRows
private theorem box21897_3_gram0_run0_eq : (box21897_3_start.bind (run row21897Orientation.signs 24 0x537121303210215321303210738521535371213032107385215321303210215380515021213032102153946021303210)) = box21897_3_gram0_run0 := by decide +kernel

private theorem box21897_3_gram0_run : box21897_3_start.bind (run row21897Orientation.signs 24 0x537121303210215321303210738521535371213032107385215321303210215380515021213032102153946021303210) = box21897_3_gram0_run0 :=
  box21897_3_gram0_run0_eq

private def box21897_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_3_gram0_run0 0 0 3 10 (-104556805737412) false).map Grid.toRows)
private def box21897_3_gram0_left : Option (Grid 12) := box21897_3_gram0_leftRows.map Grid.ofRows
private theorem box21897_3_gram0_left_eq : splitChild? row21897Orientation.signs box21897_3_gram0_run0 0 0 3 10 (-104556805737412) false = box21897_3_gram0_left := by decide +kernel

private def box21897_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_3_gram0_run0 0 0 3 10 (-104556805737412) true).map Grid.toRows)
private def box21897_3_gram0_right : Option (Grid 12) := box21897_3_gram0_rightRows.map Grid.ofRows
private theorem box21897_3_gram0_right_eq : splitChild? row21897Orientation.signs box21897_3_gram0_run0 0 0 3 10 (-104556805737412) true = box21897_3_gram0_right := by decide +kernel

private def box21897_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram0_left.bind (run row21897Orientation.signs 32 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a57653b352a73275326532a132a032b2a1a960b6402130321095ba63b9a9b521a598a365a36372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b0527642a132a032b2a15021a9602130321095ba21a54273a132a0324231a9602130321073a821a5a083a74343a2a352a152a132a03221303210))).map Grid.toRows)
private def box21897_3_gram1_run0 : Option (Grid 12) := box21897_3_gram1_run0Rows.map Grid.ofRows
private theorem box21897_3_gram1_run0_eq : (box21897_3_gram0_left.bind (run row21897Orientation.signs 32 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a57653b352a73275326532a132a032b2a1a960b6402130321095ba63b9a9b521a598a365a36372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b0527642a132a032b2a15021a9602130321095ba21a54273a132a0324231a9602130321073a821a5a083a74343a2a352a152a132a03221303210)) = box21897_3_gram1_run0 := by decide +kernel

private def box21897_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram1_run0.bind (run row21897Orientation.signs 32 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a57653b352a73275326532a132a032b2a1a960b6402130321095ba63b9a9b521a598a365a36372b352a352a152b052a132a032b2a15021a960b6402130321095ba))).map Grid.toRows)
private def box21897_3_gram1_run32 : Option (Grid 12) := box21897_3_gram1_run32Rows.map Grid.ofRows
private theorem box21897_3_gram1_run32_eq : (box21897_3_gram1_run0.bind (run row21897Orientation.signs 32 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a57653b352a73275326532a132a032b2a1a960b6402130321095ba63b9a9b521a598a365a36372b352a352a152b052a132a032b2a15021a960b6402130321095ba)) = box21897_3_gram1_run32 := by decide +kernel

private def box21897_3_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram1_run32.bind (run row21897Orientation.signs 25 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a5))).map Grid.toRows)
private def box21897_3_gram1_run64 : Option (Grid 12) := box21897_3_gram1_run64Rows.map Grid.ofRows
private theorem box21897_3_gram1_run64_eq : (box21897_3_gram1_run32.bind (run row21897Orientation.signs 25 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a5)) = box21897_3_gram1_run64 := by decide +kernel

private theorem box21897_3_gram1_run : box21897_3_gram0_left.bind (run row21897Orientation.signs 89 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a57653b352a73275326532a132a032b2a1a960b6402130321095ba63b9a9b521a598a365a36372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b0527642a132a032b2a15021a9602130321095ba21a54273a132a0324231a9602130321073a821a5a083a74343a2a352a152a132a03221303210) = box21897_3_gram1_run64 :=
  run_from_eq row21897Orientation.signs 32 57 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a57653b352a73275326532a132a032b2a1a960b6402130321095ba63b9a9b521a598a365a36372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b0527642a132a032b2a15021a9602130321095ba21a54273a132a0324231a9602130321073a821a5a083a74343a2a352a152a132a03221303210 box21897_3_gram1_run0_eq (run_from_eq row21897Orientation.signs 32 25 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a57653b352a73275326532a132a032b2a1a960b6402130321095ba63b9a9b521a598a365a36372b352a352a152b052a132a032b2a15021a960b6402130321095ba box21897_3_gram1_run32_eq (box21897_3_gram1_run64_eq))

def box21897_3_gram1 : Tree 12 := .close 89 0x63a9a39898a6a9b586956395987586759765976497839563985386536372763275326532a960321095ba63b973a8a9b521a57653b352a73275326532a132a032b2a1a960b6402130321095ba63b9a9b521a598a365a36372b352a352a152b052a132a032b2a15021a960b6402130321095baa9b521a5a152b0527642a132a032b2a15021a9602130321095ba21a54273a132a0324231a9602130321073a821a5a083a74343a2a352a152a132a03221303210
private theorem box21897_3_gram1_checked : box21897_3_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box21897_3_gram1_run (by decide +kernel)

private def box21897_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram0_right.bind (run row21897Orientation.signs 2 0xa1325021))).map Grid.toRows)
private def box21897_3_gram2_run0 : Option (Grid 12) := box21897_3_gram2_run0Rows.map Grid.ofRows
private theorem box21897_3_gram2_run0_eq : (box21897_3_gram0_right.bind (run row21897Orientation.signs 2 0xa1325021)) = box21897_3_gram2_run0 := by decide +kernel

private theorem box21897_3_gram2_run : box21897_3_gram0_right.bind (run row21897Orientation.signs 2 0xa1325021) = box21897_3_gram2_run0 :=
  box21897_3_gram2_run0_eq

private def box21897_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_3_gram2_run0 0 0 1 10 (127103398689433) false).map Grid.toRows)
private def box21897_3_gram2_left : Option (Grid 12) := box21897_3_gram2_leftRows.map Grid.ofRows
private theorem box21897_3_gram2_left_eq : splitChild? row21897Orientation.signs box21897_3_gram2_run0 0 0 1 10 (127103398689433) false = box21897_3_gram2_left := by decide +kernel

private def box21897_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_3_gram2_run0 0 0 1 10 (127103398689433) true).map Grid.toRows)
private def box21897_3_gram2_right : Option (Grid 12) := box21897_3_gram2_rightRows.map Grid.ofRows
private theorem box21897_3_gram2_right_eq : splitChild? row21897Orientation.signs box21897_3_gram2_run0 0 0 1 10 (127103398689433) true = box21897_3_gram2_right := by decide +kernel

private def box21897_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram2_left.bind (run row21897Orientation.signs 32 0xb064b6936372b352b210321063b9b396b6a5b1a57385b094a674b69376536372b352b052a73275326532a13276a1b2a1a78150212130321063b97385b3527532a132b2a1b6402130321061a521a565a461a4b05254a1b2a1a751))).map Grid.toRows)
private def box21897_3_gram3_run0 : Option (Grid 12) := box21897_3_gram3_run0Rows.map Grid.ofRows
private theorem box21897_3_gram3_run0_eq : (box21897_3_gram2_left.bind (run row21897Orientation.signs 32 0xb064b6936372b352b210321063b9b396b6a5b1a57385b094a674b69376536372b352b052a73275326532a13276a1b2a1a78150212130321063b97385b3527532a132b2a1b6402130321061a521a565a461a4b05254a1b2a1a751)) = box21897_3_gram3_run0 := by decide +kernel

private def box21897_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram3_run0.bind (run row21897Orientation.signs 13 0xb064b6936372b352b210321063b9b396b6a5b1a57385b094a674))).map Grid.toRows)
private def box21897_3_gram3_run32 : Option (Grid 12) := box21897_3_gram3_run32Rows.map Grid.ofRows
private theorem box21897_3_gram3_run32_eq : (box21897_3_gram3_run0.bind (run row21897Orientation.signs 13 0xb064b6936372b352b210321063b9b396b6a5b1a57385b094a674)) = box21897_3_gram3_run32 := by decide +kernel

private theorem box21897_3_gram3_run : box21897_3_gram2_left.bind (run row21897Orientation.signs 45 0xb064b6936372b352b210321063b9b396b6a5b1a57385b094a674b69376536372b352b052a73275326532a13276a1b2a1a78150212130321063b97385b3527532a132b2a1b6402130321061a521a565a461a4b05254a1b2a1a751) = box21897_3_gram3_run32 :=
  run_from_eq row21897Orientation.signs 32 13 0xb064b6936372b352b210321063b9b396b6a5b1a57385b094a674b69376536372b352b052a73275326532a13276a1b2a1a78150212130321063b97385b3527532a132b2a1b6402130321061a521a565a461a4b05254a1b2a1a751 box21897_3_gram3_run0_eq (box21897_3_gram3_run32_eq)

def box21897_3_gram3 : Tree 12 := .close 45 0xb064b6936372b352b210321063b9b396b6a5b1a57385b094a674b69376536372b352b052a73275326532a13276a1b2a1a78150212130321063b97385b3527532a132b2a1b6402130321061a521a565a461a4b05254a1b2a1a751
private theorem box21897_3_gram3_checked : box21897_3_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box21897_3_gram3_run (by decide +kernel)

private def box21897_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram2_right.bind (run row21897Orientation.signs 7 0x95baa9b595baa9b595baa960a051))).map Grid.toRows)
private def box21897_3_gram4_run0 : Option (Grid 12) := box21897_3_gram4_run0Rows.map Grid.ofRows
private theorem box21897_3_gram4_run0_eq : (box21897_3_gram2_right.bind (run row21897Orientation.signs 7 0x95baa9b595baa9b595baa960a051)) = box21897_3_gram4_run0 := by decide +kernel

private theorem box21897_3_gram4_run : box21897_3_gram2_right.bind (run row21897Orientation.signs 7 0x95baa9b595baa9b595baa960a051) = box21897_3_gram4_run0 :=
  box21897_3_gram4_run0_eq

private def box21897_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_3_gram4_run0 0 0 3 10 (-60692535447027) false).map Grid.toRows)
private def box21897_3_gram4_left : Option (Grid 12) := box21897_3_gram4_leftRows.map Grid.ofRows
private theorem box21897_3_gram4_left_eq : splitChild? row21897Orientation.signs box21897_3_gram4_run0 0 0 3 10 (-60692535447027) false = box21897_3_gram4_left := by decide +kernel

private def box21897_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_3_gram4_run0 0 0 3 10 (-60692535447027) true).map Grid.toRows)
private def box21897_3_gram4_right : Option (Grid 12) := box21897_3_gram4_rightRows.map Grid.ofRows
private theorem box21897_3_gram4_right_eq : splitChild? row21897Orientation.signs box21897_3_gram4_run0 0 0 3 10 (-60692535447027) true = box21897_3_gram4_right := by decide +kernel

private def box21897_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram4_left.bind (run row21897Orientation.signs 12 0x95baa9b595baa9b595baa9b595baa9b5a960a051a083a132))).map Grid.toRows)
private def box21897_3_gram5_run0 : Option (Grid 12) := box21897_3_gram5_run0Rows.map Grid.ofRows
private theorem box21897_3_gram5_run0_eq : (box21897_3_gram4_left.bind (run row21897Orientation.signs 12 0x95baa9b595baa9b595baa9b595baa9b5a960a051a083a132)) = box21897_3_gram5_run0 := by decide +kernel

private theorem box21897_3_gram5_run : box21897_3_gram4_left.bind (run row21897Orientation.signs 12 0x95baa9b595baa9b595baa9b595baa9b5a960a051a083a132) = box21897_3_gram5_run0 :=
  box21897_3_gram5_run0_eq

private def box21897_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_3_gram5_run0 0 0 1 10 (155108340969434) false).map Grid.toRows)
private def box21897_3_gram5_left : Option (Grid 12) := box21897_3_gram5_leftRows.map Grid.ofRows
private theorem box21897_3_gram5_left_eq : splitChild? row21897Orientation.signs box21897_3_gram5_run0 0 0 1 10 (155108340969434) false = box21897_3_gram5_left := by decide +kernel

private def box21897_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_3_gram5_run0 0 0 1 10 (155108340969434) true).map Grid.toRows)
private def box21897_3_gram5_right : Option (Grid 12) := box21897_3_gram5_rightRows.map Grid.ofRows
private theorem box21897_3_gram5_right_eq : splitChild? row21897Orientation.signs box21897_3_gram5_run0 0 0 1 10 (155108340969434) true = box21897_3_gram5_right := by decide +kernel

private def box21897_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram5_left.bind (run row21897Orientation.signs 23 0x5493945343b1946095ba53baa3b9b3a9a9b5b3a59543537143514051a96095baa9b5b1a571a4a73254a143a1a051))).map Grid.toRows)
private def box21897_3_gram6_run0 : Option (Grid 12) := box21897_3_gram6_run0Rows.map Grid.ofRows
private theorem box21897_3_gram6_run0_eq : (box21897_3_gram5_left.bind (run row21897Orientation.signs 23 0x5493945343b1946095ba53baa3b9b3a9a9b5b3a59543537143514051a96095baa9b5b1a571a4a73254a143a1a051)) = box21897_3_gram6_run0 := by decide +kernel

private theorem box21897_3_gram6_run : box21897_3_gram5_left.bind (run row21897Orientation.signs 23 0x5493945343b1946095ba53baa3b9b3a9a9b5b3a59543537143514051a96095baa9b5b1a571a4a73254a143a1a051) = box21897_3_gram6_run0 :=
  box21897_3_gram6_run0_eq

def box21897_3_gram6 : Tree 12 := .close 23 0x5493945343b1946095ba53baa3b9b3a9a9b5b3a59543537143514051a96095baa9b5b1a571a4a73254a143a1a051
private theorem box21897_3_gram6_checked : box21897_3_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box21897_3_gram6_run (by decide +kernel)

private def box21897_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram5_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_3_gram7_run0 : Option (Grid 12) := box21897_3_gram7_run0Rows.map Grid.ofRows
private theorem box21897_3_gram7_run0_eq : (box21897_3_gram5_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_3_gram7_run0 := by decide +kernel

private theorem box21897_3_gram7_run : box21897_3_gram5_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_3_gram7_run0 :=
  box21897_3_gram7_run0_eq

def box21897_3_gram7 : Tree 12 := .close 1 0xa031
private theorem box21897_3_gram7_checked : box21897_3_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box21897_3_gram7_run (by decide +kernel)

def box21897_3_gram5 : Tree 12 := .split 12 0x95baa9b595baa9b595baa9b595baa9b5a960a051a083a132 1 10 (155108340969434) box21897_3_gram6 box21897_3_gram7
private theorem box21897_3_gram5_checked : box21897_3_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box21897_3_gram5_run box21897_3_gram5_left_eq box21897_3_gram5_right_eq box21897_3_gram6_checked box21897_3_gram7_checked

private def box21897_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_3_gram4_right.bind (run row21897Orientation.signs 13 0xa396a9b595a363a295baa3b9b3a5a9b3a253a3b9b3a9a9b5b3a5))).map Grid.toRows)
private def box21897_3_gram8_run0 : Option (Grid 12) := box21897_3_gram8_run0Rows.map Grid.ofRows
private theorem box21897_3_gram8_run0_eq : (box21897_3_gram4_right.bind (run row21897Orientation.signs 13 0xa396a9b595a363a295baa3b9b3a5a9b3a253a3b9b3a9a9b5b3a5)) = box21897_3_gram8_run0 := by decide +kernel

private theorem box21897_3_gram8_run : box21897_3_gram4_right.bind (run row21897Orientation.signs 13 0xa396a9b595a363a295baa3b9b3a5a9b3a253a3b9b3a9a9b5b3a5) = box21897_3_gram8_run0 :=
  box21897_3_gram8_run0_eq

def box21897_3_gram8 : Tree 12 := .close 13 0xa396a9b595a363a295baa3b9b3a5a9b3a253a3b9b3a9a9b5b3a5
private theorem box21897_3_gram8_checked : box21897_3_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box21897_3_gram8_run (by decide +kernel)

def box21897_3_gram4 : Tree 12 := .split 7 0x95baa9b595baa9b595baa960a051 3 10 (-60692535447027) box21897_3_gram5 box21897_3_gram8
private theorem box21897_3_gram4_checked : box21897_3_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box21897_3_gram4_run box21897_3_gram4_left_eq box21897_3_gram4_right_eq box21897_3_gram5_checked box21897_3_gram8_checked

def box21897_3_gram2 : Tree 12 := .split 2 0xa1325021 1 10 (127103398689433) box21897_3_gram3 box21897_3_gram4
private theorem box21897_3_gram2_checked : box21897_3_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_3_gram2_run box21897_3_gram2_left_eq box21897_3_gram2_right_eq box21897_3_gram3_checked box21897_3_gram4_checked

def box21897_3_gram0 : Tree 12 := .split 24 0x537121303210215321303210738521535371213032107385215321303210215380515021213032102153946021303210 3 10 (-104556805737412) box21897_3_gram1 box21897_3_gram2
private theorem box21897_3_gram0_checked : box21897_3_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_3_start = true :=
  Tree.checkToFrom_split_eq box21897_3_gram0_run box21897_3_gram0_left_eq box21897_3_gram0_right_eq box21897_3_gram1_checked box21897_3_gram2_checked

def box21897_3 : CoherenceTree 12 := .box box21897_3_gram0

theorem box21897_3_checked : box21897_3.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21897_3_gram0)
    box21897_3_start_eq box21897_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
