module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21897_7_start : Option (Grid 12) := box21897_7_startRows.map Grid.ofRows
private theorem box21897_7_start_eq : (some (angleStart row21897Pattern row21897Cuts (206373934487043, 206743370393976))) = box21897_7_start := by decide +kernel

private def box21897_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_start.bind (run row21897Orientation.signs 14 0x21535371503173855371502121303210738521535371735121303210))).map Grid.toRows)
private def box21897_7_gram0_run0 : Option (Grid 12) := box21897_7_gram0_run0Rows.map Grid.ofRows
private theorem box21897_7_gram0_run0_eq : (box21897_7_start.bind (run row21897Orientation.signs 14 0x21535371503173855371502121303210738521535371735121303210)) = box21897_7_gram0_run0 := by decide +kernel

private theorem box21897_7_gram0_run : box21897_7_start.bind (run row21897Orientation.signs 14 0x21535371503173855371502121303210738521535371735121303210) = box21897_7_gram0_run0 :=
  box21897_7_gram0_run0_eq

private def box21897_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram0_run0 0 0 3 10 (-101429428155215) false).map Grid.toRows)
private def box21897_7_gram0_left : Option (Grid 12) := box21897_7_gram0_leftRows.map Grid.ofRows
private theorem box21897_7_gram0_left_eq : splitChild? row21897Orientation.signs box21897_7_gram0_run0 0 0 3 10 (-101429428155215) false = box21897_7_gram0_left := by decide +kernel

private def box21897_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram0_run0 0 0 3 10 (-101429428155215) true).map Grid.toRows)
private def box21897_7_gram0_right : Option (Grid 12) := box21897_7_gram0_rightRows.map Grid.ofRows
private theorem box21897_7_gram0_right_eq : splitChild? row21897Orientation.signs box21897_7_gram0_run0 0 0 3 10 (-101429428155215) true = box21897_7_gram0_right := by decide +kernel

private def box21897_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram0_left.bind (run row21897Orientation.signs 32 0x21a5a152a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a54253a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321073a821a554a3a74343a2a352a13221303210))).map Grid.toRows)
private def box21897_7_gram1_run0 : Option (Grid 12) := box21897_7_gram1_run0Rows.map Grid.ofRows
private theorem box21897_7_gram1_run0_eq : (box21897_7_gram0_left.bind (run row21897Orientation.signs 32 0x21a5a152a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a54253a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321073a821a554a3a74343a2a352a13221303210)) = box21897_7_gram1_run0 := by decide +kernel

private def box21897_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram1_run0.bind (run row21897Orientation.signs 24 0x21a5a152a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a57642a132))).map Grid.toRows)
private def box21897_7_gram1_run32 : Option (Grid 12) := box21897_7_gram1_run32Rows.map Grid.ofRows
private theorem box21897_7_gram1_run32_eq : (box21897_7_gram1_run0.bind (run row21897Orientation.signs 24 0x21a5a152a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a57642a132)) = box21897_7_gram1_run32 := by decide +kernel

private theorem box21897_7_gram1_run : box21897_7_gram0_left.bind (run row21897Orientation.signs 56 0x21a5a152a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a54253a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321073a821a554a3a74343a2a352a13221303210) = box21897_7_gram1_run32 :=
  run_from_eq row21897Orientation.signs 32 24 0x21a5a152a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a54253a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321073a821a554a3a74343a2a352a13221303210 box21897_7_gram1_run0_eq (box21897_7_gram1_run32_eq)

private def box21897_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram1_run32 0 0 1 10 (98642945588956) false).map Grid.toRows)
private def box21897_7_gram1_left : Option (Grid 12) := box21897_7_gram1_leftRows.map Grid.ofRows
private theorem box21897_7_gram1_left_eq : splitChild? row21897Orientation.signs box21897_7_gram1_run32 0 0 1 10 (98642945588956) false = box21897_7_gram1_left := by decide +kernel

private def box21897_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram1_run32 0 0 1 10 (98642945588956) true).map Grid.toRows)
private def box21897_7_gram1_right : Option (Grid 12) := box21897_7_gram1_rightRows.map Grid.ofRows
private theorem box21897_7_gram1_right_eq : splitChild? row21897Orientation.signs box21897_7_gram1_run32 0 0 1 10 (98642945588956) true = box21897_7_gram1_right := by decide +kernel

private def box21897_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram1_left.bind (run row21897Orientation.signs 2 0x765454a1))).map Grid.toRows)
private def box21897_7_gram2_run0 : Option (Grid 12) := box21897_7_gram2_run0Rows.map Grid.ofRows
private theorem box21897_7_gram2_run0_eq : (box21897_7_gram1_left.bind (run row21897Orientation.signs 2 0x765454a1)) = box21897_7_gram2_run0 := by decide +kernel

private theorem box21897_7_gram2_run : box21897_7_gram1_left.bind (run row21897Orientation.signs 2 0x765454a1) = box21897_7_gram2_run0 :=
  box21897_7_gram2_run0_eq

def box21897_7_gram2 : Tree 12 := .close 2 0x765454a1
private theorem box21897_7_gram2_checked : box21897_7_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box21897_7_gram2_run (by decide +kernel)

private def box21897_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram1_right.bind (run row21897Orientation.signs 32 0x976565939573975376327532321095ba63b9a9b5b6a59765a674a7839783956376536372a9602130321095ba63b973a8a9b5b6a521a5a674976498a365a3a783956376536372b352a7327532a132b251a051a32194602130321095ba63b973a8b6a521a565a36372b352a732a132b251a321a9602130321073a8b1a521a5a253a732a132a051a031a32121303210))).map Grid.toRows)
private def box21897_7_gram3_run0 : Option (Grid 12) := box21897_7_gram3_run0Rows.map Grid.ofRows
private theorem box21897_7_gram3_run0_eq : (box21897_7_gram1_right.bind (run row21897Orientation.signs 32 0x976565939573975376327532321095ba63b9a9b5b6a59765a674a7839783956376536372a9602130321095ba63b973a8a9b5b6a521a5a674976498a365a3a783956376536372b352a7327532a132b251a051a32194602130321095ba63b973a8b6a521a565a36372b352a732a132b251a321a9602130321073a8b1a521a5a253a732a132a051a031a32121303210)) = box21897_7_gram3_run0 := by decide +kernel

private def box21897_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram3_run0.bind (run row21897Orientation.signs 32 0x976565939573975376327532321095ba63b9a9b5b6a59765a674a7839783956376536372a9602130321095ba63b973a8a9b5b6a521a5a674976498a365a3a783956376536372b352a7327532a132))).map Grid.toRows)
private def box21897_7_gram3_run32 : Option (Grid 12) := box21897_7_gram3_run32Rows.map Grid.ofRows
private theorem box21897_7_gram3_run32_eq : (box21897_7_gram3_run0.bind (run row21897Orientation.signs 32 0x976565939573975376327532321095ba63b9a9b5b6a59765a674a7839783956376536372a9602130321095ba63b973a8a9b5b6a521a5a674976498a365a3a783956376536372b352a7327532a132)) = box21897_7_gram3_run32 := by decide +kernel

private def box21897_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram3_run32.bind (run row21897Orientation.signs 7 0x9765659395739753763275323210))).map Grid.toRows)
private def box21897_7_gram3_run64 : Option (Grid 12) := box21897_7_gram3_run64Rows.map Grid.ofRows
private theorem box21897_7_gram3_run64_eq : (box21897_7_gram3_run32.bind (run row21897Orientation.signs 7 0x9765659395739753763275323210)) = box21897_7_gram3_run64 := by decide +kernel

private theorem box21897_7_gram3_run : box21897_7_gram1_right.bind (run row21897Orientation.signs 71 0x976565939573975376327532321095ba63b9a9b5b6a59765a674a7839783956376536372a9602130321095ba63b973a8a9b5b6a521a5a674976498a365a3a783956376536372b352a7327532a132b251a051a32194602130321095ba63b973a8b6a521a565a36372b352a732a132b251a321a9602130321073a8b1a521a5a253a732a132a051a031a32121303210) = box21897_7_gram3_run64 :=
  run_from_eq row21897Orientation.signs 32 39 0x976565939573975376327532321095ba63b9a9b5b6a59765a674a7839783956376536372a9602130321095ba63b973a8a9b5b6a521a5a674976498a365a3a783956376536372b352a7327532a132b251a051a32194602130321095ba63b973a8b6a521a565a36372b352a732a132b251a321a9602130321073a8b1a521a5a253a732a132a051a031a32121303210 box21897_7_gram3_run0_eq (run_from_eq row21897Orientation.signs 32 7 0x976565939573975376327532321095ba63b9a9b5b6a59765a674a7839783956376536372a9602130321095ba63b973a8a9b5b6a521a5a674976498a365a3a783956376536372b352a7327532a132 box21897_7_gram3_run32_eq (box21897_7_gram3_run64_eq))

def box21897_7_gram3 : Tree 12 := .close 71 0x976565939573975376327532321095ba63b9a9b5b6a59765a674a7839783956376536372a9602130321095ba63b973a8a9b5b6a521a5a674976498a365a3a783956376536372b352a7327532a132b251a051a32194602130321095ba63b973a8b6a521a565a36372b352a732a132b251a321a9602130321073a8b1a521a5a253a732a132a051a031a32121303210
private theorem box21897_7_gram3_checked : box21897_7_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box21897_7_gram3_run (by decide +kernel)

def box21897_7_gram1 : Tree 12 := .split 56 0x21a5a152a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a57642a1322130321021a54253a1322130321021a5a1322130321021a5a1322130321021a5a1322130321021a5a1322130321073a821a554a3a74343a2a352a13221303210 1 10 (98642945588956) box21897_7_gram2 box21897_7_gram3
private theorem box21897_7_gram1_checked : box21897_7_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21897_7_gram1_run box21897_7_gram1_left_eq box21897_7_gram1_right_eq box21897_7_gram2_checked box21897_7_gram3_checked

private def box21897_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram0_right.bind (run row21897Orientation.signs 11 0x21303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21897_7_gram4_run0 : Option (Grid 12) := box21897_7_gram4_run0Rows.map Grid.ofRows
private theorem box21897_7_gram4_run0_eq : (box21897_7_gram0_right.bind (run row21897Orientation.signs 11 0x21303210215321303210215321303210215321303210)) = box21897_7_gram4_run0 := by decide +kernel

private theorem box21897_7_gram4_run : box21897_7_gram0_right.bind (run row21897Orientation.signs 11 0x21303210215321303210215321303210215321303210) = box21897_7_gram4_run0 :=
  box21897_7_gram4_run0_eq

private def box21897_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram4_run0 0 0 1 10 (128729686645062) false).map Grid.toRows)
private def box21897_7_gram4_left : Option (Grid 12) := box21897_7_gram4_leftRows.map Grid.ofRows
private theorem box21897_7_gram4_left_eq : splitChild? row21897Orientation.signs box21897_7_gram4_run0 0 0 1 10 (128729686645062) false = box21897_7_gram4_left := by decide +kernel

private def box21897_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram4_run0 0 0 1 10 (128729686645062) true).map Grid.toRows)
private def box21897_7_gram4_right : Option (Grid 12) := box21897_7_gram4_rightRows.map Grid.ofRows
private theorem box21897_7_gram4_right_eq : splitChild? row21897Orientation.signs box21897_7_gram4_run0 0 0 1 10 (128729686645062) true = box21897_7_gram4_right := by decide +kernel

private def box21897_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram4_left.bind (run row21897Orientation.signs 32 0x95baa9b561a4a67476536532a96095ba63b9a9b5a051b640321095baa9b56372b352b05240b1b2a195baa9b5b1a5b052a7327532a132b2a15021a9602130321095baa051a0215021a96021303210a13276a1a051a02150212130321021303210a05121303210a13265412130321061a521a561a454a1a751))).map Grid.toRows)
private def box21897_7_gram5_run0 : Option (Grid 12) := box21897_7_gram5_run0Rows.map Grid.ofRows
private theorem box21897_7_gram5_run0_eq : (box21897_7_gram4_left.bind (run row21897Orientation.signs 32 0x95baa9b561a4a67476536532a96095ba63b9a9b5a051b640321095baa9b56372b352b05240b1b2a195baa9b5b1a5b052a7327532a132b2a15021a9602130321095baa051a0215021a96021303210a13276a1a051a02150212130321021303210a05121303210a13265412130321061a521a561a454a1a751)) = box21897_7_gram5_run0 := by decide +kernel

private def box21897_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram5_run0.bind (run row21897Orientation.signs 28 0x95baa9b561a4a67476536532a96095ba63b9a9b5a051b640321095baa9b56372b352b05240b1b2a195baa9b5b1a5b052a7327532a132b2a1))).map Grid.toRows)
private def box21897_7_gram5_run32 : Option (Grid 12) := box21897_7_gram5_run32Rows.map Grid.ofRows
private theorem box21897_7_gram5_run32_eq : (box21897_7_gram5_run0.bind (run row21897Orientation.signs 28 0x95baa9b561a4a67476536532a96095ba63b9a9b5a051b640321095baa9b56372b352b05240b1b2a195baa9b5b1a5b052a7327532a132b2a1)) = box21897_7_gram5_run32 := by decide +kernel

private theorem box21897_7_gram5_run : box21897_7_gram4_left.bind (run row21897Orientation.signs 60 0x95baa9b561a4a67476536532a96095ba63b9a9b5a051b640321095baa9b56372b352b05240b1b2a195baa9b5b1a5b052a7327532a132b2a15021a9602130321095baa051a0215021a96021303210a13276a1a051a02150212130321021303210a05121303210a13265412130321061a521a561a454a1a751) = box21897_7_gram5_run32 :=
  run_from_eq row21897Orientation.signs 32 28 0x95baa9b561a4a67476536532a96095ba63b9a9b5a051b640321095baa9b56372b352b05240b1b2a195baa9b5b1a5b052a7327532a132b2a15021a9602130321095baa051a0215021a96021303210a13276a1a051a02150212130321021303210a05121303210a13265412130321061a521a561a454a1a751 box21897_7_gram5_run0_eq (box21897_7_gram5_run32_eq)

private def box21897_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram5_run32 0 0 1 10 (98036307998821) false).map Grid.toRows)
private def box21897_7_gram5_left : Option (Grid 12) := box21897_7_gram5_leftRows.map Grid.ofRows
private theorem box21897_7_gram5_left_eq : splitChild? row21897Orientation.signs box21897_7_gram5_run32 0 0 1 10 (98036307998821) false = box21897_7_gram5_left := by decide +kernel

private def box21897_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram5_run32 0 0 1 10 (98036307998821) true).map Grid.toRows)
private def box21897_7_gram5_right : Option (Grid 12) := box21897_7_gram5_rightRows.map Grid.ofRows
private theorem box21897_7_gram5_right_eq : splitChild? row21897Orientation.signs box21897_7_gram5_run32 0 0 1 10 (98036307998821) true = box21897_7_gram5_right := by decide +kernel

private def box21897_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram5_left.bind (run row21897Orientation.signs 2 0x765454a1))).map Grid.toRows)
private def box21897_7_gram6_run0 : Option (Grid 12) := box21897_7_gram6_run0Rows.map Grid.ofRows
private theorem box21897_7_gram6_run0_eq : (box21897_7_gram5_left.bind (run row21897Orientation.signs 2 0x765454a1)) = box21897_7_gram6_run0 := by decide +kernel

private theorem box21897_7_gram6_run : box21897_7_gram5_left.bind (run row21897Orientation.signs 2 0x765454a1) = box21897_7_gram6_run0 :=
  box21897_7_gram6_run0_eq

def box21897_7_gram6 : Tree 12 := .close 2 0x765454a1
private theorem box21897_7_gram6_checked : box21897_7_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21897_7_gram6_run (by decide +kernel)

private def box21897_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram5_right.bind (run row21897Orientation.signs 32 0xa096a9b5a67495636072a73265325371a75195ba63b9a9b5b6a570a4a6747164706495637362b35276326532b2514051a96095ba63b9a9b5b1a561a4a6747654b352b6a154a1b2a1a051a321a960))).map Grid.toRows)
private def box21897_7_gram7_run0 : Option (Grid 12) := box21897_7_gram7_run0Rows.map Grid.ofRows
private theorem box21897_7_gram7_run0_eq : (box21897_7_gram5_right.bind (run row21897Orientation.signs 32 0xa096a9b5a67495636072a73265325371a75195ba63b9a9b5b6a570a4a6747164706495637362b35276326532b2514051a96095ba63b9a9b5b1a561a4a6747654b352b6a154a1b2a1a051a321a960)) = box21897_7_gram7_run0 := by decide +kernel

private def box21897_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram7_run0.bind (run row21897Orientation.signs 7 0xa096a9b5a67495636072a7326532))).map Grid.toRows)
private def box21897_7_gram7_run32 : Option (Grid 12) := box21897_7_gram7_run32Rows.map Grid.ofRows
private theorem box21897_7_gram7_run32_eq : (box21897_7_gram7_run0.bind (run row21897Orientation.signs 7 0xa096a9b5a67495636072a7326532)) = box21897_7_gram7_run32 := by decide +kernel

private theorem box21897_7_gram7_run : box21897_7_gram5_right.bind (run row21897Orientation.signs 39 0xa096a9b5a67495636072a73265325371a75195ba63b9a9b5b6a570a4a6747164706495637362b35276326532b2514051a96095ba63b9a9b5b1a561a4a6747654b352b6a154a1b2a1a051a321a960) = box21897_7_gram7_run32 :=
  run_from_eq row21897Orientation.signs 32 7 0xa096a9b5a67495636072a73265325371a75195ba63b9a9b5b6a570a4a6747164706495637362b35276326532b2514051a96095ba63b9a9b5b1a561a4a6747654b352b6a154a1b2a1a051a321a960 box21897_7_gram7_run0_eq (box21897_7_gram7_run32_eq)

def box21897_7_gram7 : Tree 12 := .close 39 0xa096a9b5a67495636072a73265325371a75195ba63b9a9b5b6a570a4a6747164706495637362b35276326532b2514051a96095ba63b9a9b5b1a561a4a6747654b352b6a154a1b2a1a051a321a960
private theorem box21897_7_gram7_checked : box21897_7_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21897_7_gram7_run (by decide +kernel)

def box21897_7_gram5 : Tree 12 := .split 60 0x95baa9b561a4a67476536532a96095ba63b9a9b5a051b640321095baa9b56372b352b05240b1b2a195baa9b5b1a5b052a7327532a132b2a15021a9602130321095baa051a0215021a96021303210a13276a1a051a02150212130321021303210a05121303210a13265412130321061a521a561a454a1a751 1 10 (98036307998821) box21897_7_gram6 box21897_7_gram7
private theorem box21897_7_gram5_checked : box21897_7_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21897_7_gram5_run box21897_7_gram5_left_eq box21897_7_gram5_right_eq box21897_7_gram6_checked box21897_7_gram7_checked

private def box21897_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram4_right.bind (run row21897Orientation.signs 1 0xa781))).map Grid.toRows)
private def box21897_7_gram8_run0 : Option (Grid 12) := box21897_7_gram8_run0Rows.map Grid.ofRows
private theorem box21897_7_gram8_run0_eq : (box21897_7_gram4_right.bind (run row21897Orientation.signs 1 0xa781)) = box21897_7_gram8_run0 := by decide +kernel

private theorem box21897_7_gram8_run : box21897_7_gram4_right.bind (run row21897Orientation.signs 1 0xa781) = box21897_7_gram8_run0 :=
  box21897_7_gram8_run0_eq

private def box21897_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram8_run0 0 0 3 10 (-61288014813998) false).map Grid.toRows)
private def box21897_7_gram8_left : Option (Grid 12) := box21897_7_gram8_leftRows.map Grid.ofRows
private theorem box21897_7_gram8_left_eq : splitChild? row21897Orientation.signs box21897_7_gram8_run0 0 0 3 10 (-61288014813998) false = box21897_7_gram8_left := by decide +kernel

private def box21897_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram8_run0 0 0 3 10 (-61288014813998) true).map Grid.toRows)
private def box21897_7_gram8_right : Option (Grid 12) := box21897_7_gram8_rightRows.map Grid.ofRows
private theorem box21897_7_gram8_right_eq : splitChild? row21897Orientation.signs box21897_7_gram8_run0 0 0 3 10 (-61288014813998) true = box21897_7_gram8_right := by decide +kernel

private theorem box21897_7_gram9_run : box21897_7_gram8_left.bind (run row21897Orientation.signs 0 0x0) = box21897_7_gram8_left :=
  run_from_zero row21897Orientation.signs 0 box21897_7_gram8_left

private def box21897_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram8_left 0 0 1 10 (155983806797329) false).map Grid.toRows)
private def box21897_7_gram9_left : Option (Grid 12) := box21897_7_gram9_leftRows.map Grid.ofRows
private theorem box21897_7_gram9_left_eq : splitChild? row21897Orientation.signs box21897_7_gram8_left 0 0 1 10 (155983806797329) false = box21897_7_gram9_left := by decide +kernel

private def box21897_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram8_left 0 0 1 10 (155983806797329) true).map Grid.toRows)
private def box21897_7_gram9_right : Option (Grid 12) := box21897_7_gram9_rightRows.map Grid.ofRows
private theorem box21897_7_gram9_right_eq : splitChild? row21897Orientation.signs box21897_7_gram8_left 0 0 1 10 (155983806797329) true = box21897_7_gram9_right := by decide +kernel

private def box21897_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram9_left.bind (run row21897Orientation.signs 32 0xa096a9b5a674a783a7439543904360727362763294604360321095ba63b9b3a570a4a0b140515031a9b0b64021303210a9b5b09421536372b052764253714351b251a0514051503194b042a094602130321095baa9b573852153b0525371b251405150312130321095bab4a57385215354b15371a96021303210b1a5738571a454a143a1a751a051))).map Grid.toRows)
private def box21897_7_gram10_run0 : Option (Grid 12) := box21897_7_gram10_run0Rows.map Grid.ofRows
private theorem box21897_7_gram10_run0_eq : (box21897_7_gram9_left.bind (run row21897Orientation.signs 32 0xa096a9b5a674a783a7439543904360727362763294604360321095ba63b9b3a570a4a0b140515031a9b0b64021303210a9b5b09421536372b052764253714351b251a0514051503194b042a094602130321095baa9b573852153b0525371b251405150312130321095bab4a57385215354b15371a96021303210b1a5738571a454a143a1a751a051)) = box21897_7_gram10_run0 := by decide +kernel

private def box21897_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram10_run0.bind (run row21897Orientation.signs 32 0xa096a9b5a674a783a7439543904360727362763294604360321095ba63b9b3a570a4a0b140515031a9b0b64021303210a9b5b09421536372b052764253714351b251a05140515031))).map Grid.toRows)
private def box21897_7_gram10_run32 : Option (Grid 12) := box21897_7_gram10_run32Rows.map Grid.ofRows
private theorem box21897_7_gram10_run32_eq : (box21897_7_gram10_run0.bind (run row21897Orientation.signs 32 0xa096a9b5a674a783a7439543904360727362763294604360321095ba63b9b3a570a4a0b140515031a9b0b64021303210a9b5b09421536372b052764253714351b251a05140515031)) = box21897_7_gram10_run32 := by decide +kernel

private def box21897_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram10_run32.bind (run row21897Orientation.signs 4 0xa096a9b5a674a783))).map Grid.toRows)
private def box21897_7_gram10_run64 : Option (Grid 12) := box21897_7_gram10_run64Rows.map Grid.ofRows
private theorem box21897_7_gram10_run64_eq : (box21897_7_gram10_run32.bind (run row21897Orientation.signs 4 0xa096a9b5a674a783)) = box21897_7_gram10_run64 := by decide +kernel

private theorem box21897_7_gram10_run : box21897_7_gram9_left.bind (run row21897Orientation.signs 68 0xa096a9b5a674a783a7439543904360727362763294604360321095ba63b9b3a570a4a0b140515031a9b0b64021303210a9b5b09421536372b052764253714351b251a0514051503194b042a094602130321095baa9b573852153b0525371b251405150312130321095bab4a57385215354b15371a96021303210b1a5738571a454a143a1a751a051) = box21897_7_gram10_run64 :=
  run_from_eq row21897Orientation.signs 32 36 0xa096a9b5a674a783a7439543904360727362763294604360321095ba63b9b3a570a4a0b140515031a9b0b64021303210a9b5b09421536372b052764253714351b251a0514051503194b042a094602130321095baa9b573852153b0525371b251405150312130321095bab4a57385215354b15371a96021303210b1a5738571a454a143a1a751a051 box21897_7_gram10_run0_eq (run_from_eq row21897Orientation.signs 32 4 0xa096a9b5a674a783a7439543904360727362763294604360321095ba63b9b3a570a4a0b140515031a9b0b64021303210a9b5b09421536372b052764253714351b251a05140515031 box21897_7_gram10_run32_eq (box21897_7_gram10_run64_eq))

def box21897_7_gram10 : Tree 12 := .close 68 0xa096a9b5a674a783a7439543904360727362763294604360321095ba63b9b3a570a4a0b140515031a9b0b64021303210a9b5b09421536372b052764253714351b251a0514051503194b042a094602130321095baa9b573852153b0525371b251405150312130321095bab4a57385215354b15371a96021303210b1a5738571a454a143a1a751a051
private theorem box21897_7_gram10_checked : box21897_7_gram10.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box21897_7_gram10_run (by decide +kernel)

private def box21897_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram9_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_7_gram11_run0 : Option (Grid 12) := box21897_7_gram11_run0Rows.map Grid.ofRows
private theorem box21897_7_gram11_run0_eq : (box21897_7_gram9_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_7_gram11_run0 := by decide +kernel

private theorem box21897_7_gram11_run : box21897_7_gram9_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_7_gram11_run0 :=
  box21897_7_gram11_run0_eq

def box21897_7_gram11 : Tree 12 := .close 1 0xa031
private theorem box21897_7_gram11_checked : box21897_7_gram11.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box21897_7_gram11_run (by decide +kernel)

def box21897_7_gram9 : Tree 12 := .split 0 0x0 1 10 (155983806797329) box21897_7_gram10 box21897_7_gram11
private theorem box21897_7_gram9_checked : box21897_7_gram9.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box21897_7_gram9_run box21897_7_gram9_left_eq box21897_7_gram9_right_eq box21897_7_gram10_checked box21897_7_gram11_checked

private theorem box21897_7_gram12_run : box21897_7_gram8_right.bind (run row21897Orientation.signs 0 0x0) = box21897_7_gram8_right :=
  run_from_zero row21897Orientation.signs 0 box21897_7_gram8_right

private def box21897_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram8_right 0 0 1 10 (167736528519519) false).map Grid.toRows)
private def box21897_7_gram12_left : Option (Grid 12) := box21897_7_gram12_leftRows.map Grid.ofRows
private theorem box21897_7_gram12_left_eq : splitChild? row21897Orientation.signs box21897_7_gram8_right 0 0 1 10 (167736528519519) false = box21897_7_gram12_left := by decide +kernel

private def box21897_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_7_gram8_right 0 0 1 10 (167736528519519) true).map Grid.toRows)
private def box21897_7_gram12_right : Option (Grid 12) := box21897_7_gram12_rightRows.map Grid.ofRows
private theorem box21897_7_gram12_right_eq : splitChild? row21897Orientation.signs box21897_7_gram8_right 0 0 1 10 (167736528519519) true = box21897_7_gram12_right := by decide +kernel

private def box21897_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram12_left.bind (run row21897Orientation.signs 10 0xa3b9b3a55371a3b9b3a5a3b9b3a5a96071a4a051))).map Grid.toRows)
private def box21897_7_gram13_run0 : Option (Grid 12) := box21897_7_gram13_run0Rows.map Grid.ofRows
private theorem box21897_7_gram13_run0_eq : (box21897_7_gram12_left.bind (run row21897Orientation.signs 10 0xa3b9b3a55371a3b9b3a5a3b9b3a5a96071a4a051)) = box21897_7_gram13_run0 := by decide +kernel

private theorem box21897_7_gram13_run : box21897_7_gram12_left.bind (run row21897Orientation.signs 10 0xa3b9b3a55371a3b9b3a5a3b9b3a5a96071a4a051) = box21897_7_gram13_run0 :=
  box21897_7_gram13_run0_eq

def box21897_7_gram13 : Tree 12 := .close 10 0xa3b9b3a55371a3b9b3a5a3b9b3a5a96071a4a051
private theorem box21897_7_gram13_checked : box21897_7_gram13.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box21897_7_gram13_run (by decide +kernel)

private def box21897_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram12_right.bind (run row21897Orientation.signs 32 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130321063b9b6a5b3a57365716465a3615321536372763265325371a351613063b9b6a5b3a5736565a365325371a351a031321063b9b3a57385b674765321536372753265325371a3512130321063b9738571b4b67476a365a321536372537185ba63b9b7a8738571b4b674b8a1435185bab7a8b3a581a376a2b8a154a1a781a351))).map Grid.toRows)
private def box21897_7_gram14_run0 : Option (Grid 12) := box21897_7_gram14_run0Rows.map Grid.ofRows
private theorem box21897_7_gram14_run0_eq : (box21897_7_gram12_right.bind (run row21897Orientation.signs 32 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130321063b9b6a5b3a57365716465a3615321536372763265325371a351613063b9b6a5b3a5736565a365325371a351a031321063b9b3a57385b674765321536372753265325371a3512130321063b9738571b4b67476a365a321536372537185ba63b9b7a8738571b4b674b8a1435185bab7a8b3a581a376a2b8a154a1a781a351)) = box21897_7_gram14_run0 := by decide +kernel

private def box21897_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram14_run0.bind (run row21897Orientation.signs 32 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130321063b9b6a5b3a57365716465a3615321536372763265325371a351613063b9b6a5b3a5736565a365325371a351a031321063b9b3a57385b674765321536372))).map Grid.toRows)
private def box21897_7_gram14_run32 : Option (Grid 12) := box21897_7_gram14_run32Rows.map Grid.ofRows
private theorem box21897_7_gram14_run32_eq : (box21897_7_gram14_run0.bind (run row21897Orientation.signs 32 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130321063b9b6a5b3a57365716465a3615321536372763265325371a351613063b9b6a5b3a5736565a365325371a351a031321063b9b3a57385b674765321536372)) = box21897_7_gram14_run32 := by decide +kernel

private def box21897_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_7_gram14_run32.bind (run row21897Orientation.signs 19 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130))).map Grid.toRows)
private def box21897_7_gram14_run64 : Option (Grid 12) := box21897_7_gram14_run64Rows.map Grid.ofRows
private theorem box21897_7_gram14_run64_eq : (box21897_7_gram14_run32.bind (run row21897Orientation.signs 19 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130)) = box21897_7_gram14_run64 := by decide +kernel

private theorem box21897_7_gram14_run : box21897_7_gram12_right.bind (run row21897Orientation.signs 83 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130321063b9b6a5b3a57365716465a3615321536372763265325371a351613063b9b6a5b3a5736565a365325371a351a031321063b9b3a57385b674765321536372753265325371a3512130321063b9738571b4b67476a365a321536372537185ba63b9b7a8738571b4b674b8a1435185bab7a8b3a581a376a2b8a154a1a781a351) = box21897_7_gram14_run64 :=
  run_from_eq row21897Orientation.signs 32 51 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130321063b9b6a5b3a57365716465a3615321536372763265325371a351613063b9b6a5b3a5736565a365325371a351a031321063b9b3a57385b674765321536372753265325371a3512130321063b9738571b4b67476a365a321536372537185ba63b9b7a8738571b4b674b8a1435185bab7a8b3a581a376a2b8a154a1a781a351 box21897_7_gram14_run0_eq (run_from_eq row21897Orientation.signs 32 19 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130321063b9b6a5b3a57365716465a3615321536372763265325371a351613063b9b6a5b3a5736565a365325371a351a031321063b9b3a57385b674765321536372 box21897_7_gram14_run32_eq (box21897_7_gram14_run64_eq))

def box21897_7_gram14 : Tree 12 := .close 83 0x6043607270314031436063b9b6a5b3a5736570a4716465a3a0636372653253714361a3516130321063b9b6a5b3a57365716465a3615321536372763265325371a351613063b9b6a5b3a5736565a365325371a351a031321063b9b3a57385b674765321536372753265325371a3512130321063b9738571b4b67476a365a321536372537185ba63b9b7a8738571b4b674b8a1435185bab7a8b3a581a376a2b8a154a1a781a351
private theorem box21897_7_gram14_checked : box21897_7_gram14.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box21897_7_gram14_run (by decide +kernel)

def box21897_7_gram12 : Tree 12 := .split 0 0x0 1 10 (167736528519519) box21897_7_gram13 box21897_7_gram14
private theorem box21897_7_gram12_checked : box21897_7_gram12.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box21897_7_gram12_run box21897_7_gram12_left_eq box21897_7_gram12_right_eq box21897_7_gram13_checked box21897_7_gram14_checked

def box21897_7_gram8 : Tree 12 := .split 1 0xa781 3 10 (-61288014813998) box21897_7_gram9 box21897_7_gram12
private theorem box21897_7_gram8_checked : box21897_7_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box21897_7_gram8_run box21897_7_gram8_left_eq box21897_7_gram8_right_eq box21897_7_gram9_checked box21897_7_gram12_checked

def box21897_7_gram4 : Tree 12 := .split 11 0x21303210215321303210215321303210215321303210 1 10 (128729686645062) box21897_7_gram5 box21897_7_gram8
private theorem box21897_7_gram4_checked : box21897_7_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_7_gram4_run box21897_7_gram4_left_eq box21897_7_gram4_right_eq box21897_7_gram5_checked box21897_7_gram8_checked

def box21897_7_gram0 : Tree 12 := .split 14 0x21535371503173855371502121303210738521535371735121303210 3 10 (-101429428155215) box21897_7_gram1 box21897_7_gram4
private theorem box21897_7_gram0_checked : box21897_7_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_7_start = true :=
  Tree.checkToFrom_split_eq box21897_7_gram0_run box21897_7_gram0_left_eq box21897_7_gram0_right_eq box21897_7_gram1_checked box21897_7_gram4_checked

def box21897_7 : CoherenceTree 12 := .box box21897_7_gram0

theorem box21897_7_checked : box21897_7.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21897_7_gram0)
    box21897_7_start_eq box21897_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
