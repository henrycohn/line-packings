module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27784_11_start : Option (Grid 12) := box27784_11_startRows.map Grid.ofRows
private theorem box27784_11_start_eq : (some (angleStart row27784Pattern row27784Cuts (207851678114774, 208221114021707))) = box27784_11_start := by decide +kernel

private def box27784_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_start.bind (run row27784Orientation.signs 7 0x76b254a1547171a4a184a187b276))).map Grid.toRows)
private def box27784_11_gram0_run0 : Option (Grid 12) := box27784_11_gram0_run0Rows.map Grid.ofRows
private theorem box27784_11_gram0_run0_eq : (box27784_11_start.bind (run row27784Orientation.signs 7 0x76b254a1547171a4a184a187b276)) = box27784_11_gram0_run0 := by decide +kernel

private theorem box27784_11_gram0_run : box27784_11_start.bind (run row27784Orientation.signs 7 0x76b254a1547171a4a184a187b276) = box27784_11_gram0_run0 :=
  box27784_11_gram0_run0_eq

private def box27784_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_11_gram0_run0 0 0 3 4 (109584541905704) false).map Grid.toRows)
private def box27784_11_gram0_left : Option (Grid 12) := box27784_11_gram0_leftRows.map Grid.ofRows
private theorem box27784_11_gram0_left_eq : splitChild? row27784Orientation.signs box27784_11_gram0_run0 0 0 3 4 (109584541905704) false = box27784_11_gram0_left := by decide +kernel

private def box27784_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_11_gram0_run0 0 0 3 4 (109584541905704) true).map Grid.toRows)
private def box27784_11_gram0_right : Option (Grid 12) := box27784_11_gram0_rightRows.map Grid.ofRows
private theorem box27784_11_gram0_right_eq : splitChild? row27784Orientation.signs box27784_11_gram0_run0 0 0 3 4 (109584541905704) true = box27784_11_gram0_right := by decide +kernel

private def box27784_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043))).map Grid.toRows)
private def box27784_11_gram1_run0 : Option (Grid 12) := box27784_11_gram1_run0Rows.map Grid.ofRows
private theorem box27784_11_gram1_run0_eq : (box27784_11_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043)) = box27784_11_gram1_run0 := by decide +kernel

private theorem box27784_11_gram1_run : box27784_11_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043) = box27784_11_gram1_run0 :=
  box27784_11_gram1_run0_eq

private def box27784_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_11_gram1_run0 0 0 3 4 (79511656858922) false).map Grid.toRows)
private def box27784_11_gram1_left : Option (Grid 12) := box27784_11_gram1_leftRows.map Grid.ofRows
private theorem box27784_11_gram1_left_eq : splitChild? row27784Orientation.signs box27784_11_gram1_run0 0 0 3 4 (79511656858922) false = box27784_11_gram1_left := by decide +kernel

private def box27784_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_11_gram1_run0 0 0 3 4 (79511656858922) true).map Grid.toRows)
private def box27784_11_gram1_right : Option (Grid 12) := box27784_11_gram1_rightRows.map Grid.ofRows
private theorem box27784_11_gram1_right_eq : splitChild? row27784Orientation.signs box27784_11_gram1_run0 0 0 3 4 (79511656858922) true = box27784_11_gram1_right := by decide +kernel

private def box27784_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram1_left.bind (run row27784Orientation.signs 11 0x108585a450a4a08454a3809340939843854380435431))).map Grid.toRows)
private def box27784_11_gram2_run0 : Option (Grid 12) := box27784_11_gram2_run0Rows.map Grid.ofRows
private theorem box27784_11_gram2_run0_eq : (box27784_11_gram1_left.bind (run row27784Orientation.signs 11 0x108585a450a4a08454a3809340939843854380435431)) = box27784_11_gram2_run0 := by decide +kernel

private theorem box27784_11_gram2_run : box27784_11_gram1_left.bind (run row27784Orientation.signs 11 0x108585a450a4a08454a3809340939843854380435431) = box27784_11_gram2_run0 :=
  box27784_11_gram2_run0_eq

def box27784_11_gram2 : Tree 12 := .close 11 0x108585a450a4a08454a3809340939843854380435431
private theorem box27784_11_gram2_checked : box27784_11_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_11_gram2_run (by decide +kernel)

private def box27784_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram1_right.bind (run row27784Orientation.signs 32 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b07286b1b781b2617621b576b176b375ba93b193b781b576b176b3756175b7818671b5717621b576b1766175b7817621b176617576212180617575a480a470a4b08354a154718271a05176212180a94061a571a480a47384a18490a3b193819398438271a05121808270984071a480a470a4b384a384a184a0849143814380434031))).map Grid.toRows)
private def box27784_11_gram3_run0 : Option (Grid 12) := box27784_11_gram3_run0Rows.map Grid.ofRows
private theorem box27784_11_gram3_run0_eq : (box27784_11_gram1_right.bind (run row27784Orientation.signs 32 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b07286b1b781b2617621b576b176b375ba93b193b781b576b176b3756175b7818671b5717621b576b1766175b7817621b176617576212180617575a480a470a4b08354a154718271a05176212180a94061a571a480a47384a18490a3b193819398438271a05121808270984071a480a470a4b384a384a184a0849143814380434031)) = box27784_11_gram3_run0 := by decide +kernel

private def box27784_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram3_run0.bind (run row27784Orientation.signs 32 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b07286b1b781b2617621b576b176b375ba93b193b781b576b176b3756175b7818671b5717621b576b1766175b7817621b176617576212180617575a480a470a4b083))).map Grid.toRows)
private def box27784_11_gram3_run32 : Option (Grid 12) := box27784_11_gram3_run32Rows.map Grid.ofRows
private theorem box27784_11_gram3_run32_eq : (box27784_11_gram3_run0.bind (run row27784Orientation.signs 32 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b07286b1b781b2617621b576b176b375ba93b193b781b576b176b3756175b7818671b5717621b576b1766175b7817621b176617576212180617575a480a470a4b083)) = box27784_11_gram3_run32 := by decide +kernel

private def box27784_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram3_run32.bind (run row27784Orientation.signs 32 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b072))).map Grid.toRows)
private def box27784_11_gram3_run64 : Option (Grid 12) := box27784_11_gram3_run64Rows.map Grid.ofRows
private theorem box27784_11_gram3_run64_eq : (box27784_11_gram3_run32.bind (run row27784Orientation.signs 32 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b072)) = box27784_11_gram3_run64 := by decide +kernel

private def box27784_11_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram3_run64.bind (run row27784Orientation.signs 16 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384))).map Grid.toRows)
private def box27784_11_gram3_run96 : Option (Grid 12) := box27784_11_gram3_run96Rows.map Grid.ofRows
private theorem box27784_11_gram3_run96_eq : (box27784_11_gram3_run64.bind (run row27784Orientation.signs 16 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384)) = box27784_11_gram3_run96 := by decide +kernel

private theorem box27784_11_gram3_run : box27784_11_gram1_right.bind (run row27784Orientation.signs 112 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b07286b1b781b2617621b576b176b375ba93b193b781b576b176b3756175b7818671b5717621b576b1766175b7817621b176617576212180617575a480a470a4b08354a154718271a05176212180a94061a571a480a47384a18490a3b193819398438271a05121808270984071a480a470a4b384a384a184a0849143814380434031) = box27784_11_gram3_run96 :=
  run_from_eq row27784Orientation.signs 32 80 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b07286b1b781b2617621b576b176b375ba93b193b781b576b176b3756175b7818671b5717621b576b1766175b7817621b176617576212180617575a480a470a4b08354a154718271a05176212180a94061a571a480a47384a18490a3b193819398438271a05121808270984071a480a470a4b384a384a184a0849143814380434031 box27784_11_gram3_run0_eq (run_from_eq row27784Orientation.signs 32 48 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b07286b1b781b2617621b576b176b375ba93b193b781b576b176b3756175b7818671b5717621b576b1766175b7817621b176617576212180617575a480a470a4b083 box27784_11_gram3_run32_eq (run_from_eq row27784Orientation.signs 32 16 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b072 box27784_11_gram3_run64_eq (box27784_11_gram3_run96_eq)))

def box27784_11_gram3 : Tree 12 := .close 112 0xa87686b4a674a653b48164817621b49064b8a3b863b861b7b17686b4ba84b384b184b084b072b48164818671b261b49064b8b7a864b7b176617586b4ba84b084b193b072b781b4816481a67186716471b2617621b490b176b3756175b193b07286b1b781b2617621b576b176b375ba93b193b781b576b176b3756175b7818671b5717621b576b1766175b7817621b176617576212180617575a480a470a4b08354a154718271a05176212180a94061a571a480a47384a18490a3b193819398438271a05121808270984071a480a470a4b384a384a184a0849143814380434031
private theorem box27784_11_gram3_checked : box27784_11_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_11_gram3_run (by decide +kernel)

def box27784_11_gram1 : Tree 12 := .split 4 0xa051439021305043 3 4 (79511656858922) box27784_11_gram2 box27784_11_gram3
private theorem box27784_11_gram1_checked : box27784_11_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_11_gram1_run box27784_11_gram1_left_eq box27784_11_gram1_right_eq box27784_11_gram2_checked box27784_11_gram3_checked

private def box27784_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram0_right.bind (run row27784Orientation.signs 6 0xb493b083ba7343b9b3847384))).map Grid.toRows)
private def box27784_11_gram4_run0 : Option (Grid 12) := box27784_11_gram4_run0Rows.map Grid.ofRows
private theorem box27784_11_gram4_run0_eq : (box27784_11_gram0_right.bind (run row27784Orientation.signs 6 0xb493b083ba7343b9b3847384)) = box27784_11_gram4_run0 := by decide +kernel

private theorem box27784_11_gram4_run : box27784_11_gram0_right.bind (run row27784Orientation.signs 6 0xb493b083ba7343b9b3847384) = box27784_11_gram4_run0 :=
  box27784_11_gram4_run0_eq

private def box27784_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_11_gram4_run0 0 0 3 4 (134785752877269) false).map Grid.toRows)
private def box27784_11_gram4_left : Option (Grid 12) := box27784_11_gram4_leftRows.map Grid.ofRows
private theorem box27784_11_gram4_left_eq : splitChild? row27784Orientation.signs box27784_11_gram4_run0 0 0 3 4 (134785752877269) false = box27784_11_gram4_left := by decide +kernel

private def box27784_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_11_gram4_run0 0 0 3 4 (134785752877269) true).map Grid.toRows)
private def box27784_11_gram4_right : Option (Grid 12) := box27784_11_gram4_rightRows.map Grid.ofRows
private theorem box27784_11_gram4_right_eq : splitChild? row27784Orientation.signs box27784_11_gram4_run0 0 0 3 4 (134785752877269) true = box27784_11_gram4_right := by decide +kernel

private def box27784_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram4_left.bind (run row27784Orientation.signs 14 0xa3b8b7a897b4ba849741b4907384b0839143b04390438043a0414031))).map Grid.toRows)
private def box27784_11_gram5_run0 : Option (Grid 12) := box27784_11_gram5_run0Rows.map Grid.ofRows
private theorem box27784_11_gram5_run0_eq : (box27784_11_gram4_left.bind (run row27784Orientation.signs 14 0xa3b8b7a897b4ba849741b4907384b0839143b04390438043a0414031)) = box27784_11_gram5_run0 := by decide +kernel

private theorem box27784_11_gram5_run : box27784_11_gram4_left.bind (run row27784Orientation.signs 14 0xa3b8b7a897b4ba849741b4907384b0839143b04390438043a0414031) = box27784_11_gram5_run0 :=
  box27784_11_gram5_run0_eq

private def box27784_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_11_gram5_run0 0 0 3 4 (122185147391486) false).map Grid.toRows)
private def box27784_11_gram5_left : Option (Grid 12) := box27784_11_gram5_leftRows.map Grid.ofRows
private theorem box27784_11_gram5_left_eq : splitChild? row27784Orientation.signs box27784_11_gram5_run0 0 0 3 4 (122185147391486) false = box27784_11_gram5_left := by decide +kernel

private def box27784_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_11_gram5_run0 0 0 3 4 (122185147391486) true).map Grid.toRows)
private def box27784_11_gram5_right : Option (Grid 12) := box27784_11_gram5_rightRows.map Grid.ofRows
private theorem box27784_11_gram5_right_eq : splitChild? row27784Orientation.signs box27784_11_gram5_run0 0 0 3 4 (122185147391486) true = box27784_11_gram5_right := by decide +kernel

private def box27784_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram5_left.bind (run row27784Orientation.signs 32 0xb275b26575a352a3a27353a2b562b5715371b27132a02140b7a852b6b276ba847384b27475a352a3a273b57142a032a0b49073a471a4a3847384a184a084b193b08391438143904380434031))).map Grid.toRows)
private def box27784_11_gram6_run0 : Option (Grid 12) := box27784_11_gram6_run0Rows.map Grid.ofRows
private theorem box27784_11_gram6_run0_eq : (box27784_11_gram5_left.bind (run row27784Orientation.signs 32 0xb275b26575a352a3a27353a2b562b5715371b27132a02140b7a852b6b276ba847384b27475a352a3a273b57142a032a0b49073a471a4a3847384a184a084b193b08391438143904380434031)) = box27784_11_gram6_run0 := by decide +kernel

private def box27784_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram6_run0.bind (run row27784Orientation.signs 6 0xb275b26575a352a3a27353a2))).map Grid.toRows)
private def box27784_11_gram6_run32 : Option (Grid 12) := box27784_11_gram6_run32Rows.map Grid.ofRows
private theorem box27784_11_gram6_run32_eq : (box27784_11_gram6_run0.bind (run row27784Orientation.signs 6 0xb275b26575a352a3a27353a2)) = box27784_11_gram6_run32 := by decide +kernel

private theorem box27784_11_gram6_run : box27784_11_gram5_left.bind (run row27784Orientation.signs 38 0xb275b26575a352a3a27353a2b562b5715371b27132a02140b7a852b6b276ba847384b27475a352a3a273b57142a032a0b49073a471a4a3847384a184a084b193b08391438143904380434031) = box27784_11_gram6_run32 :=
  run_from_eq row27784Orientation.signs 32 6 0xb275b26575a352a3a27353a2b562b5715371b27132a02140b7a852b6b276ba847384b27475a352a3a273b57142a032a0b49073a471a4a3847384a184a084b193b08391438143904380434031 box27784_11_gram6_run0_eq (box27784_11_gram6_run32_eq)

def box27784_11_gram6 : Tree 12 := .close 38 0xb275b26575a352a3a27353a2b562b5715371b27132a02140b7a852b6b276ba847384b27475a352a3a273b57142a032a0b49073a471a4a3847384a184a084b193b08391438143904380434031
private theorem box27784_11_gram6_checked : box27784_11_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27784_11_gram6_run (by decide +kernel)

private def box27784_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram5_right.bind (run row27784Orientation.signs 32 0xa17571a4a18475a3819353a27532537132a0a3b873b8b7a852b671a4b3947194ba84a184987497a375a352a38193b273a273b571537132a0b490a940984071a47194b3847384a184b084a08475a3b193819398439143b0439043804353414031))).map Grid.toRows)
private def box27784_11_gram7_run0 : Option (Grid 12) := box27784_11_gram7_run0Rows.map Grid.ofRows
private theorem box27784_11_gram7_run0_eq : (box27784_11_gram5_right.bind (run row27784Orientation.signs 32 0xa17571a4a18475a3819353a27532537132a0a3b873b8b7a852b671a4b3947194ba84a184987497a375a352a38193b273a273b571537132a0b490a940984071a47194b3847384a184b084a08475a3b193819398439143b0439043804353414031)) = box27784_11_gram7_run0 := by decide +kernel

private def box27784_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram7_run0.bind (run row27784Orientation.signs 16 0xa17571a4a18475a3819353a27532537132a0a3b873b8b7a852b671a4b3947194))).map Grid.toRows)
private def box27784_11_gram7_run32 : Option (Grid 12) := box27784_11_gram7_run32Rows.map Grid.ofRows
private theorem box27784_11_gram7_run32_eq : (box27784_11_gram7_run0.bind (run row27784Orientation.signs 16 0xa17571a4a18475a3819353a27532537132a0a3b873b8b7a852b671a4b3947194)) = box27784_11_gram7_run32 := by decide +kernel

private theorem box27784_11_gram7_run : box27784_11_gram5_right.bind (run row27784Orientation.signs 48 0xa17571a4a18475a3819353a27532537132a0a3b873b8b7a852b671a4b3947194ba84a184987497a375a352a38193b273a273b571537132a0b490a940984071a47194b3847384a184b084a08475a3b193819398439143b0439043804353414031) = box27784_11_gram7_run32 :=
  run_from_eq row27784Orientation.signs 32 16 0xa17571a4a18475a3819353a27532537132a0a3b873b8b7a852b671a4b3947194ba84a184987497a375a352a38193b273a273b571537132a0b490a940984071a47194b3847384a184b084a08475a3b193819398439143b0439043804353414031 box27784_11_gram7_run0_eq (box27784_11_gram7_run32_eq)

def box27784_11_gram7 : Tree 12 := .close 48 0xa17571a4a18475a3819353a27532537132a0a3b873b8b7a852b671a4b3947194ba84a184987497a375a352a38193b273a273b571537132a0b490a940984071a47194b3847384a184b084a08475a3b193819398439143b0439043804353414031
private theorem box27784_11_gram7_checked : box27784_11_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27784_11_gram7_run (by decide +kernel)

def box27784_11_gram5 : Tree 12 := .split 14 0xa3b8b7a897b4ba849741b4907384b0839143b04390438043a0414031 3 4 (122185147391486) box27784_11_gram6 box27784_11_gram7
private theorem box27784_11_gram5_checked : box27784_11_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27784_11_gram5_run box27784_11_gram5_left_eq box27784_11_gram5_right_eq box27784_11_gram6_checked box27784_11_gram7_checked

private def box27784_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_11_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_11_gram8_run0 : Option (Grid 12) := box27784_11_gram8_run0Rows.map Grid.ofRows
private theorem box27784_11_gram8_run0_eq : (box27784_11_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_11_gram8_run0 := by decide +kernel

private theorem box27784_11_gram8_run : box27784_11_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_11_gram8_run0 :=
  box27784_11_gram8_run0_eq

def box27784_11_gram8 : Tree 12 := .close 1 0x8043
private theorem box27784_11_gram8_checked : box27784_11_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_11_gram8_run (by decide +kernel)

def box27784_11_gram4 : Tree 12 := .split 6 0xb493b083ba7343b9b3847384 3 4 (134785752877269) box27784_11_gram5 box27784_11_gram8
private theorem box27784_11_gram4_checked : box27784_11_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_11_gram4_run box27784_11_gram4_left_eq box27784_11_gram4_right_eq box27784_11_gram5_checked box27784_11_gram8_checked

def box27784_11_gram0 : Tree 12 := .split 7 0x76b254a1547171a4a184a187b276 3 4 (109584541905704) box27784_11_gram1 box27784_11_gram4
private theorem box27784_11_gram0_checked : box27784_11_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_11_start = true :=
  Tree.checkToFrom_split_eq box27784_11_gram0_run box27784_11_gram0_left_eq box27784_11_gram0_right_eq box27784_11_gram1_checked box27784_11_gram4_checked

def box27784_11 : CoherenceTree 12 := .box box27784_11_gram0

theorem box27784_11_checked : box27784_11.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27784_11_gram0)
    box27784_11_start_eq box27784_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
