module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box06.Bounds

/-! # Gram checks for row 22007 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram4_left.bind (run row22007Orientation.signs 4 0x5432432132102153))).map Grid.toRows)
private def box22007_6_gram5_run0 : Option (Grid 12) := box22007_6_gram5_run0Rows.map Grid.ofRows
private theorem box22007_6_gram5_run0_eq : (box22007_6_gram4_left.bind (run row22007Orientation.signs 4 0x5432432132102153)) = box22007_6_gram5_run0 := by decide +kernel

private theorem box22007_6_gram5_run : box22007_6_gram4_left.bind (run row22007Orientation.signs 4 0x5432432132102153) = box22007_6_gram5_run0 :=
  box22007_6_gram5_run0_eq

private def box22007_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram5_run0 0 0 0 7 (178078080278683) false).map Grid.toRows)
private def box22007_6_gram5_left : Option (Grid 12) := box22007_6_gram5_leftRows.map Grid.ofRows
private theorem box22007_6_gram5_left_eq : splitChild? row22007Orientation.signs box22007_6_gram5_run0 0 0 0 7 (178078080278683) false = box22007_6_gram5_left := by decide +kernel

private def box22007_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram5_run0 0 0 0 7 (178078080278683) true).map Grid.toRows)
private def box22007_6_gram5_right : Option (Grid 12) := box22007_6_gram5_rightRows.map Grid.ofRows
private theorem box22007_6_gram5_right_eq : splitChild? row22007Orientation.signs box22007_6_gram5_run0 0 0 0 7 (178078080278683) true = box22007_6_gram5_right := by decide +kernel

private def box22007_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram5_left.bind (run row22007Orientation.signs 3 0x654360727420))).map Grid.toRows)
private def box22007_6_gram6_run0 : Option (Grid 12) := box22007_6_gram6_run0Rows.map Grid.ofRows
private theorem box22007_6_gram6_run0_eq : (box22007_6_gram5_left.bind (run row22007Orientation.signs 3 0x654360727420)) = box22007_6_gram6_run0 := by decide +kernel

private theorem box22007_6_gram6_run : box22007_6_gram5_left.bind (run row22007Orientation.signs 3 0x654360727420) = box22007_6_gram6_run0 :=
  box22007_6_gram6_run0_eq

private def box22007_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram6_run0 0 0 1 2 (65753803340099) false).map Grid.toRows)
private def box22007_6_gram6_left : Option (Grid 12) := box22007_6_gram6_leftRows.map Grid.ofRows
private theorem box22007_6_gram6_left_eq : splitChild? row22007Orientation.signs box22007_6_gram6_run0 0 0 1 2 (65753803340099) false = box22007_6_gram6_left := by decide +kernel

private def box22007_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram6_run0 0 0 1 2 (65753803340099) true).map Grid.toRows)
private def box22007_6_gram6_right : Option (Grid 12) := box22007_6_gram6_rightRows.map Grid.ofRows
private theorem box22007_6_gram6_right_eq : splitChild? row22007Orientation.signs box22007_6_gram6_run0 0 0 1 2 (65753803340099) true = box22007_6_gram6_right := by decide +kernel

private def box22007_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram6_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_6_gram7_run0 : Option (Grid 12) := box22007_6_gram7_run0Rows.map Grid.ofRows
private theorem box22007_6_gram7_run0_eq : (box22007_6_gram6_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_6_gram7_run0 := by decide +kernel

private theorem box22007_6_gram7_run : box22007_6_gram6_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_6_gram7_run0 :=
  box22007_6_gram7_run0_eq

def box22007_6_gram7 : Tree 12 := .close 2 0x31203251
private theorem box22007_6_gram7_checked : box22007_6_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram7_run (by decide +kernel)

private def box22007_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram6_right.bind (run row22007Orientation.signs 32 0x427671649043617294607460716490436172405154214321427671646172746071646172405154214276716461727460405154215321502186306320712061203210))).map Grid.toRows)
private def box22007_6_gram8_run0 : Option (Grid 12) := box22007_6_gram8_run0Rows.map Grid.ofRows
private theorem box22007_6_gram8_run0_eq : (box22007_6_gram6_right.bind (run row22007Orientation.signs 32 0x427671649043617294607460716490436172405154214321427671646172746071646172405154214276716461727460405154215321502186306320712061203210)) = box22007_6_gram8_run0 := by decide +kernel

private def box22007_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram8_run0.bind (run row22007Orientation.signs 1 0x4276))).map Grid.toRows)
private def box22007_6_gram8_run32 : Option (Grid 12) := box22007_6_gram8_run32Rows.map Grid.ofRows
private theorem box22007_6_gram8_run32_eq : (box22007_6_gram8_run0.bind (run row22007Orientation.signs 1 0x4276)) = box22007_6_gram8_run32 := by decide +kernel

private theorem box22007_6_gram8_run : box22007_6_gram6_right.bind (run row22007Orientation.signs 33 0x427671649043617294607460716490436172405154214321427671646172746071646172405154214276716461727460405154215321502186306320712061203210) = box22007_6_gram8_run32 :=
  run_from_eq row22007Orientation.signs 32 1 0x427671649043617294607460716490436172405154214321427671646172746071646172405154214276716461727460405154215321502186306320712061203210 box22007_6_gram8_run0_eq (box22007_6_gram8_run32_eq)

private def box22007_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram8_run32 0 0 0 7 (163930153174503) false).map Grid.toRows)
private def box22007_6_gram8_left : Option (Grid 12) := box22007_6_gram8_leftRows.map Grid.ofRows
private theorem box22007_6_gram8_left_eq : splitChild? row22007Orientation.signs box22007_6_gram8_run32 0 0 0 7 (163930153174503) false = box22007_6_gram8_left := by decide +kernel

private def box22007_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram8_run32 0 0 0 7 (163930153174503) true).map Grid.toRows)
private def box22007_6_gram8_right : Option (Grid 12) := box22007_6_gram8_rightRows.map Grid.ofRows
private theorem box22007_6_gram8_right_eq : splitChild? row22007Orientation.signs box22007_6_gram8_run32 0 0 0 7 (163930153174503) true = box22007_6_gram8_right := by decide +kernel

private def box22007_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram8_left.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a764716491439043617240628532803286718271405165415421432194607460426065206120a0874076a7647164904361726072405154214321946074607120))).map Grid.toRows)
private def box22007_6_gram9_run0 : Option (Grid 12) := box22007_6_gram9_run0Rows.map Grid.ofRows
private theorem box22007_6_gram9_run0_eq : (box22007_6_gram8_left.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a764716491439043617240628532803286718271405165415421432194607460426065206120a0874076a7647164904361726072405154214321946074607120)) = box22007_6_gram9_run0 := by decide +kernel

private def box22007_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram9_run0.bind (run row22007Orientation.signs 22 0x95baa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674))).map Grid.toRows)
private def box22007_6_gram9_run32 : Option (Grid 12) := box22007_6_gram9_run32Rows.map Grid.ofRows
private theorem box22007_6_gram9_run32_eq : (box22007_6_gram9_run0.bind (run row22007Orientation.signs 22 0x95baa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674)) = box22007_6_gram9_run32 := by decide +kernel

private theorem box22007_6_gram9_run : box22007_6_gram8_left.bind (run row22007Orientation.signs 54 0x95baa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a764716491439043617240628532803286718271405165415421432194607460426065206120a0874076a7647164904361726072405154214321946074607120) = box22007_6_gram9_run32 :=
  run_from_eq row22007Orientation.signs 32 22 0x95baa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a764716491439043617240628532803286718271405165415421432194607460426065206120a0874076a7647164904361726072405154214321946074607120 box22007_6_gram9_run0_eq (box22007_6_gram9_run32_eq)

def box22007_6_gram9 : Tree 12 := .close 54 0x95baa5b9a586a9b5853286718271954165415421956094604260a940a6406540914061405410a586a086a674a764716491439043617240628532803286718271405165415421432194607460426065206120a0874076a7647164904361726072405154214321946074607120
private theorem box22007_6_gram9_checked : box22007_6_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram9_run (by decide +kernel)

private def box22007_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram8_right.bind (run row22007Orientation.signs 16 0x4276a674a7649143904394607460904340515421432142769460746065206072))).map Grid.toRows)
private def box22007_6_gram10_run0 : Option (Grid 12) := box22007_6_gram10_run0Rows.map Grid.ofRows
private theorem box22007_6_gram10_run0_eq : (box22007_6_gram8_right.bind (run row22007Orientation.signs 16 0x4276a674a7649143904394607460904340515421432142769460746065206072)) = box22007_6_gram10_run0 := by decide +kernel

private theorem box22007_6_gram10_run : box22007_6_gram8_right.bind (run row22007Orientation.signs 16 0x4276a674a7649143904394607460904340515421432142769460746065206072) = box22007_6_gram10_run0 :=
  box22007_6_gram10_run0_eq

private def box22007_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram10_run0 0 0 1 2 (73474686735494) false).map Grid.toRows)
private def box22007_6_gram10_left : Option (Grid 12) := box22007_6_gram10_leftRows.map Grid.ofRows
private theorem box22007_6_gram10_left_eq : splitChild? row22007Orientation.signs box22007_6_gram10_run0 0 0 1 2 (73474686735494) false = box22007_6_gram10_left := by decide +kernel

private def box22007_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram10_run0 0 0 1 2 (73474686735494) true).map Grid.toRows)
private def box22007_6_gram10_right : Option (Grid 12) := box22007_6_gram10_rightRows.map Grid.ofRows
private theorem box22007_6_gram10_right_eq : splitChild? row22007Orientation.signs box22007_6_gram10_run0 0 0 1 2 (73474686735494) true = box22007_6_gram10_right := by decide +kernel

private def box22007_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram10_left.bind (run row22007Orientation.signs 32 0xb065b0a440515421b690b4909460a08642768675b065a684849390438432803298718271746075206520b69586757164a064954361728532753282714051654154217321532143215021976095609460712061203210))).map Grid.toRows)
private def box22007_6_gram11_run0 : Option (Grid 12) := box22007_6_gram11_run0Rows.map Grid.ofRows
private theorem box22007_6_gram11_run0_eq : (box22007_6_gram10_left.bind (run row22007Orientation.signs 32 0xb065b0a440515421b690b4909460a08642768675b065a684849390438432803298718271746075206520b69586757164a064954361728532753282714051654154217321532143215021976095609460712061203210)) = box22007_6_gram11_run0 := by decide +kernel

private def box22007_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram11_run0.bind (run row22007Orientation.signs 11 0xb065b0a440515421b690b4909460a08642768675b065))).map Grid.toRows)
private def box22007_6_gram11_run32 : Option (Grid 12) := box22007_6_gram11_run32Rows.map Grid.ofRows
private theorem box22007_6_gram11_run32_eq : (box22007_6_gram11_run0.bind (run row22007Orientation.signs 11 0xb065b0a440515421b690b4909460a08642768675b065)) = box22007_6_gram11_run32 := by decide +kernel

private theorem box22007_6_gram11_run : box22007_6_gram10_left.bind (run row22007Orientation.signs 43 0xb065b0a440515421b690b4909460a08642768675b065a684849390438432803298718271746075206520b69586757164a064954361728532753282714051654154217321532143215021976095609460712061203210) = box22007_6_gram11_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0xb065b0a440515421b690b4909460a08642768675b065a684849390438432803298718271746075206520b69586757164a064954361728532753282714051654154217321532143215021976095609460712061203210 box22007_6_gram11_run0_eq (box22007_6_gram11_run32_eq)

def box22007_6_gram11 : Tree 12 := .close 43 0xb065b0a440515421b690b4909460a08642768675b065a684849390438432803298718271746075206520b69586757164a064954361728532753282714051654154217321532143215021976095609460712061203210
private theorem box22007_6_gram11_checked : box22007_6_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram11_run (by decide +kernel)

private def box22007_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram10_right.bind (run row22007Orientation.signs 32 0xa094a054a953a382a3428271a2519560a24095baa5b9a586a286a186a086a9b586759543904361728532753281328271542173214321956094604260a940a6406520a287a586a0868675a6847164a064a15484939043617285327532843281328032987186718271405165415421732153214321502197609460712061203210))).map Grid.toRows)
private def box22007_6_gram12_run0 : Option (Grid 12) := box22007_6_gram12_run0Rows.map Grid.ofRows
private theorem box22007_6_gram12_run0_eq : (box22007_6_gram10_right.bind (run row22007Orientation.signs 32 0xa094a054a953a382a3428271a2519560a24095baa5b9a586a286a186a086a9b586759543904361728532753281328271542173214321956094604260a940a6406520a287a586a0868675a6847164a064a15484939043617285327532843281328032987186718271405165415421732153214321502197609460712061203210)) = box22007_6_gram12_run0 := by decide +kernel

private def box22007_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram12_run0.bind (run row22007Orientation.signs 32 0xa094a054a953a382a3428271a2519560a24095baa5b9a586a286a186a086a9b586759543904361728532753281328271542173214321956094604260a940a640))).map Grid.toRows)
private def box22007_6_gram12_run32 : Option (Grid 12) := box22007_6_gram12_run32Rows.map Grid.ofRows
private theorem box22007_6_gram12_run32_eq : (box22007_6_gram12_run0.bind (run row22007Orientation.signs 32 0xa094a054a953a382a3428271a2519560a24095baa5b9a586a286a186a086a9b586759543904361728532753281328271542173214321956094604260a940a640)) = box22007_6_gram12_run32 := by decide +kernel

private theorem box22007_6_gram12_run : box22007_6_gram10_right.bind (run row22007Orientation.signs 64 0xa094a054a953a382a3428271a2519560a24095baa5b9a586a286a186a086a9b586759543904361728532753281328271542173214321956094604260a940a6406520a287a586a0868675a6847164a064a15484939043617285327532843281328032987186718271405165415421732153214321502197609460712061203210) = box22007_6_gram12_run32 :=
  run_from_eq row22007Orientation.signs 32 32 0xa094a054a953a382a3428271a2519560a24095baa5b9a586a286a186a086a9b586759543904361728532753281328271542173214321956094604260a940a6406520a287a586a0868675a6847164a064a15484939043617285327532843281328032987186718271405165415421732153214321502197609460712061203210 box22007_6_gram12_run0_eq (box22007_6_gram12_run32_eq)

def box22007_6_gram12 : Tree 12 := .close 64 0xa094a054a953a382a3428271a2519560a24095baa5b9a586a286a186a086a9b586759543904361728532753281328271542173214321956094604260a940a6406520a287a586a0868675a6847164a064a15484939043617285327532843281328032987186718271405165415421732153214321502197609460712061203210
private theorem box22007_6_gram12_checked : box22007_6_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box22007_6_gram12_run (by decide +kernel)

def box22007_6_gram10 : Tree 12 := .split 16 0x4276a674a7649143904394607460904340515421432142769460746065206072 1 2 (73474686735494) box22007_6_gram11 box22007_6_gram12
private theorem box22007_6_gram10_checked : box22007_6_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram10_run box22007_6_gram10_left_eq box22007_6_gram10_right_eq box22007_6_gram11_checked box22007_6_gram12_checked

def box22007_6_gram8 : Tree 12 := .split 33 0x427671649043617294607460716490436172405154214321427671646172746071646172405154214276716461727460405154215321502186306320712061203210 0 7 (163930153174503) box22007_6_gram9 box22007_6_gram10
private theorem box22007_6_gram8_checked : box22007_6_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram8_run box22007_6_gram8_left_eq box22007_6_gram8_right_eq box22007_6_gram9_checked box22007_6_gram10_checked

def box22007_6_gram6 : Tree 12 := .split 3 0x654360727420 1 2 (65753803340099) box22007_6_gram7 box22007_6_gram8
private theorem box22007_6_gram6_checked : box22007_6_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box22007_6_gram6_run box22007_6_gram6_left_eq box22007_6_gram6_right_eq box22007_6_gram7_checked box22007_6_gram8_checked

private def box22007_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram5_right.bind (run row22007Orientation.signs 5 0x65438672607282717120))).map Grid.toRows)
private def box22007_6_gram13_run0 : Option (Grid 12) := box22007_6_gram13_run0Rows.map Grid.ofRows
private theorem box22007_6_gram13_run0_eq : (box22007_6_gram5_right.bind (run row22007Orientation.signs 5 0x65438672607282717120)) = box22007_6_gram13_run0 := by decide +kernel

private theorem box22007_6_gram13_run : box22007_6_gram5_right.bind (run row22007Orientation.signs 5 0x65438672607282717120) = box22007_6_gram13_run0 :=
  box22007_6_gram13_run0_eq

private def box22007_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram13_run0 0 0 1 2 (65753803340099) false).map Grid.toRows)
private def box22007_6_gram13_left : Option (Grid 12) := box22007_6_gram13_leftRows.map Grid.ofRows
private theorem box22007_6_gram13_left_eq : splitChild? row22007Orientation.signs box22007_6_gram13_run0 0 0 1 2 (65753803340099) false = box22007_6_gram13_left := by decide +kernel

private def box22007_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram13_run0 0 0 1 2 (65753803340099) true).map Grid.toRows)
private def box22007_6_gram13_right : Option (Grid 12) := box22007_6_gram13_rightRows.map Grid.ofRows
private theorem box22007_6_gram13_right_eq : splitChild? row22007Orientation.signs box22007_6_gram13_run0 0 0 1 2 (65753803340099) true = box22007_6_gram13_right := by decide +kernel

private def box22007_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram13_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_6_gram14_run0 : Option (Grid 12) := box22007_6_gram14_run0Rows.map Grid.ofRows
private theorem box22007_6_gram14_run0_eq : (box22007_6_gram13_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_6_gram14_run0 := by decide +kernel

private theorem box22007_6_gram14_run : box22007_6_gram13_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_6_gram14_run0 :=
  box22007_6_gram14_run0_eq

def box22007_6_gram14 : Tree 12 := .close 2 0x31203251
private theorem box22007_6_gram14_checked : box22007_6_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram14_run (by decide +kernel)

private def box22007_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram13_right.bind (run row22007Orientation.signs 7 0x8675853265205421532150213210))).map Grid.toRows)
private def box22007_6_gram15_run0 : Option (Grid 12) := box22007_6_gram15_run0Rows.map Grid.ofRows
private theorem box22007_6_gram15_run0_eq : (box22007_6_gram13_right.bind (run row22007Orientation.signs 7 0x8675853265205421532150213210)) = box22007_6_gram15_run0 := by decide +kernel

private theorem box22007_6_gram15_run : box22007_6_gram13_right.bind (run row22007Orientation.signs 7 0x8675853265205421532150213210) = box22007_6_gram15_run0 :=
  box22007_6_gram15_run0_eq

private def box22007_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram15_run0 0 0 0 7 (192226007382863) false).map Grid.toRows)
private def box22007_6_gram15_left : Option (Grid 12) := box22007_6_gram15_leftRows.map Grid.ofRows
private theorem box22007_6_gram15_left_eq : splitChild? row22007Orientation.signs box22007_6_gram15_run0 0 0 0 7 (192226007382863) false = box22007_6_gram15_left := by decide +kernel

private def box22007_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram15_run0 0 0 0 7 (192226007382863) true).map Grid.toRows)
private def box22007_6_gram15_right : Option (Grid 12) := box22007_6_gram15_rightRows.map Grid.ofRows
private theorem box22007_6_gram15_right_eq : splitChild? row22007Orientation.signs box22007_6_gram15_run0 0 0 0 7 (192226007382863) true = box22007_6_gram15_right := by decide +kernel

private def box22007_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram15_left.bind (run row22007Orientation.signs 32 0x427690439460746090438132827140515421432194604276a684904394607460904384328132827140515421432142769460746081328671827140515421652042766172607281328271746074207120))).map Grid.toRows)
private def box22007_6_gram16_run0 : Option (Grid 12) := box22007_6_gram16_run0Rows.map Grid.ofRows
private theorem box22007_6_gram16_run0_eq : (box22007_6_gram15_left.bind (run row22007Orientation.signs 32 0x427690439460746090438132827140515421432194604276a684904394607460904384328132827140515421432142769460746081328671827140515421652042766172607281328271746074207120)) = box22007_6_gram16_run0 := by decide +kernel

private def box22007_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram16_run0.bind (run row22007Orientation.signs 8 0x42769043946074609043813282714051))).map Grid.toRows)
private def box22007_6_gram16_run32 : Option (Grid 12) := box22007_6_gram16_run32Rows.map Grid.ofRows
private theorem box22007_6_gram16_run32_eq : (box22007_6_gram16_run0.bind (run row22007Orientation.signs 8 0x42769043946074609043813282714051)) = box22007_6_gram16_run32 := by decide +kernel

private theorem box22007_6_gram16_run : box22007_6_gram15_left.bind (run row22007Orientation.signs 40 0x427690439460746090438132827140515421432194604276a684904394607460904384328132827140515421432142769460746081328671827140515421652042766172607281328271746074207120) = box22007_6_gram16_run32 :=
  run_from_eq row22007Orientation.signs 32 8 0x427690439460746090438132827140515421432194604276a684904394607460904384328132827140515421432142769460746081328671827140515421652042766172607281328271746074207120 box22007_6_gram16_run0_eq (box22007_6_gram16_run32_eq)

private def box22007_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram16_run32 0 0 1 2 (73474686735494) false).map Grid.toRows)
private def box22007_6_gram16_left : Option (Grid 12) := box22007_6_gram16_leftRows.map Grid.ofRows
private theorem box22007_6_gram16_left_eq : splitChild? row22007Orientation.signs box22007_6_gram16_run32 0 0 1 2 (73474686735494) false = box22007_6_gram16_left := by decide +kernel

private def box22007_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram16_run32 0 0 1 2 (73474686735494) true).map Grid.toRows)
private def box22007_6_gram16_right : Option (Grid 12) := box22007_6_gram16_rightRows.map Grid.ofRows
private theorem box22007_6_gram16_right_eq : splitChild? row22007Orientation.signs box22007_6_gram16_run32 0 0 1 2 (73474686735494) true = box22007_6_gram16_right := by decide +kernel

private def box22007_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram16_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065904386714051542143218021b6909460a940a640a0864276b065a68490436182b05284328132867182718021946074606520b695b265a06495439043617281328271405154215321432150219560946071203210))).map Grid.toRows)
private def box22007_6_gram17_run0 : Option (Grid 12) := box22007_6_gram17_run0Rows.map Grid.ofRows
private theorem box22007_6_gram17_run0_eq : (box22007_6_gram16_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065904386714051542143218021b6909460a940a640a0864276b065a68490436182b05284328132867182718021946074606520b695b265a06495439043617281328271405154215321432150219560946071203210)) = box22007_6_gram17_run0 := by decide +kernel

private def box22007_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram17_run0.bind (run row22007Orientation.signs 13 0xa0b9a086b065904386714051542143218021b6909460a940a640))).map Grid.toRows)
private def box22007_6_gram17_run32 : Option (Grid 12) := box22007_6_gram17_run32Rows.map Grid.ofRows
private theorem box22007_6_gram17_run32_eq : (box22007_6_gram17_run0.bind (run row22007Orientation.signs 13 0xa0b9a086b065904386714051542143218021b6909460a940a640)) = box22007_6_gram17_run32 := by decide +kernel

private theorem box22007_6_gram17_run : box22007_6_gram16_left.bind (run row22007Orientation.signs 45 0xa0b9a086b065904386714051542143218021b6909460a940a640a0864276b065a68490436182b05284328132867182718021946074606520b695b265a06495439043617281328271405154215321432150219560946071203210) = box22007_6_gram17_run32 :=
  run_from_eq row22007Orientation.signs 32 13 0xa0b9a086b065904386714051542143218021b6909460a940a640a0864276b065a68490436182b05284328132867182718021946074606520b695b265a06495439043617281328271405154215321432150219560946071203210 box22007_6_gram17_run0_eq (box22007_6_gram17_run32_eq)

def box22007_6_gram17 : Tree 12 := .close 45 0xa0b9a086b065904386714051542143218021b6909460a940a640a0864276b065a68490436182b05284328132867182718021946074606520b695b265a06495439043617281328271405154215321432150219560946071203210
private theorem box22007_6_gram17_checked : box22007_6_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram17_run (by decide +kernel)

private def box22007_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram16_right.bind (run row22007Orientation.signs 32 0x54a885a6a58686a5a68585a485328432827154214321a640a5b9a586a0864276a9b5a065813280328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_6_gram18_run0 : Option (Grid 12) := box22007_6_gram18_run0Rows.map Grid.ofRows
private theorem box22007_6_gram18_run0_eq : (box22007_6_gram16_right.bind (run row22007Orientation.signs 32 0x54a885a6a58686a5a68585a485328432827154214321a640a5b9a586a0864276a9b5a065813280328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210)) = box22007_6_gram18_run0 := by decide +kernel

private def box22007_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram18_run0.bind (run row22007Orientation.signs 16 0x54a885a6a58686a5a68585a485328432827154214321a640a5b9a586a0864276))).map Grid.toRows)
private def box22007_6_gram18_run32 : Option (Grid 12) := box22007_6_gram18_run32Rows.map Grid.ofRows
private theorem box22007_6_gram18_run32_eq : (box22007_6_gram18_run0.bind (run row22007Orientation.signs 16 0x54a885a6a58686a5a68585a485328432827154214321a640a5b9a586a0864276)) = box22007_6_gram18_run32 := by decide +kernel

private theorem box22007_6_gram18_run : box22007_6_gram16_right.bind (run row22007Orientation.signs 48 0x54a885a6a58686a5a68585a485328432827154214321a640a5b9a586a0864276a9b5a065813280328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210) = box22007_6_gram18_run32 :=
  run_from_eq row22007Orientation.signs 32 16 0x54a885a6a58686a5a68585a485328432827154214321a640a5b9a586a0864276a9b5a065813280328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210 box22007_6_gram18_run0_eq (box22007_6_gram18_run32_eq)

def box22007_6_gram18 : Tree 12 := .close 48 0x54a885a6a58686a5a68585a485328432827154214321a640a5b9a586a0864276a9b5a065813280328671827195607460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210
private theorem box22007_6_gram18_checked : box22007_6_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box22007_6_gram18_run (by decide +kernel)

def box22007_6_gram16 : Tree 12 := .split 40 0x427690439460746090438132827140515421432194604276a684904394607460904384328132827140515421432142769460746081328671827140515421652042766172607281328271746074207120 1 2 (73474686735494) box22007_6_gram17 box22007_6_gram18
private theorem box22007_6_gram16_checked : box22007_6_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box22007_6_gram16_run box22007_6_gram16_left_eq box22007_6_gram16_right_eq box22007_6_gram17_checked box22007_6_gram18_checked

private def box22007_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram15_right.bind (run row22007Orientation.signs 29 0x4276a06490438132827194607460a684904384328132405143215476427686758532946074608271405165206072753281328271745173217120))).map Grid.toRows)
private def box22007_6_gram19_run0 : Option (Grid 12) := box22007_6_gram19_run0Rows.map Grid.ofRows
private theorem box22007_6_gram19_run0_eq : (box22007_6_gram15_right.bind (run row22007Orientation.signs 29 0x4276a06490438132827194607460a684904384328132405143215476427686758532946074608271405165206072753281328271745173217120)) = box22007_6_gram19_run0 := by decide +kernel

private theorem box22007_6_gram19_run : box22007_6_gram15_right.bind (run row22007Orientation.signs 29 0x4276a06490438132827194607460a684904384328132405143215476427686758532946074608271405165206072753281328271745173217120) = box22007_6_gram19_run0 :=
  box22007_6_gram19_run0_eq

private def box22007_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram19_run0 0 0 1 2 (73474686735494) false).map Grid.toRows)
private def box22007_6_gram19_left : Option (Grid 12) := box22007_6_gram19_leftRows.map Grid.ofRows
private theorem box22007_6_gram19_left_eq : splitChild? row22007Orientation.signs box22007_6_gram19_run0 0 0 1 2 (73474686735494) false = box22007_6_gram19_left := by decide +kernel

private def box22007_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_6_gram19_run0 0 0 1 2 (73474686735494) true).map Grid.toRows)
private def box22007_6_gram19_right : Option (Grid 12) := box22007_6_gram19_rightRows.map Grid.ofRows
private theorem box22007_6_gram19_right_eq : splitChild? row22007Orientation.signs box22007_6_gram19_run0 0 0 1 2 (73474686735494) true = box22007_6_gram19_right := by decide +kernel

private def box22007_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram19_left.bind (run row22007Orientation.signs 32 0x21a8a28585a482a4a15454a342a3a253a54384a2a38285328271a2b5b26581328271b6906520a5868675b065a684a284a2836572853275328432813282715421732153214321502171203210))).map Grid.toRows)
private def box22007_6_gram20_run0 : Option (Grid 12) := box22007_6_gram20_run0Rows.map Grid.ofRows
private theorem box22007_6_gram20_run0_eq : (box22007_6_gram19_left.bind (run row22007Orientation.signs 32 0x21a8a28585a482a4a15454a342a3a253a54384a2a38285328271a2b5b26581328271b6906520a5868675b065a684a284a2836572853275328432813282715421732153214321502171203210)) = box22007_6_gram20_run0 := by decide +kernel

private def box22007_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram20_run0.bind (run row22007Orientation.signs 6 0x21a8a28585a482a4a15454a3))).map Grid.toRows)
private def box22007_6_gram20_run32 : Option (Grid 12) := box22007_6_gram20_run32Rows.map Grid.ofRows
private theorem box22007_6_gram20_run32_eq : (box22007_6_gram20_run0.bind (run row22007Orientation.signs 6 0x21a8a28585a482a4a15454a3)) = box22007_6_gram20_run32 := by decide +kernel

private theorem box22007_6_gram20_run : box22007_6_gram19_left.bind (run row22007Orientation.signs 38 0x21a8a28585a482a4a15454a342a3a253a54384a2a38285328271a2b5b26581328271b6906520a5868675b065a684a284a2836572853275328432813282715421732153214321502171203210) = box22007_6_gram20_run32 :=
  run_from_eq row22007Orientation.signs 32 6 0x21a8a28585a482a4a15454a342a3a253a54384a2a38285328271a2b5b26581328271b6906520a5868675b065a684a284a2836572853275328432813282715421732153214321502171203210 box22007_6_gram20_run0_eq (box22007_6_gram20_run32_eq)

def box22007_6_gram20 : Tree 12 := .close 38 0x21a8a28585a482a4a15454a342a3a253a54384a2a38285328271a2b5b26581328271b6906520a5868675b065a684a284a2836572853275328432813282715421732153214321502171203210
private theorem box22007_6_gram20_checked : box22007_6_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box22007_6_gram20_run (by decide +kernel)

private def box22007_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram19_right.bind (run row22007Orientation.signs 32 0xa253a243a382a3528271a251a5b9a586a286a186a9b59560a940a640a586a086a065a154a283904385328132803286718271a051405143219460a6406520a586a186a086547642768675a684a154904361728532753284328132803286718271745140515421732153214321802150219460712061203210))).map Grid.toRows)
private def box22007_6_gram21_run0 : Option (Grid 12) := box22007_6_gram21_run0Rows.map Grid.ofRows
private theorem box22007_6_gram21_run0_eq : (box22007_6_gram19_right.bind (run row22007Orientation.signs 32 0xa253a243a382a3528271a251a5b9a586a286a186a9b59560a940a640a586a086a065a154a283904385328132803286718271a051405143219460a6406520a586a186a086547642768675a684a154904361728532753284328132803286718271745140515421732153214321802150219460712061203210)) = box22007_6_gram21_run0 := by decide +kernel

private def box22007_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_6_gram21_run0.bind (run row22007Orientation.signs 28 0xa253a243a382a3528271a251a5b9a586a286a186a9b59560a940a640a586a086a065a154a283904385328132803286718271a05140514321))).map Grid.toRows)
private def box22007_6_gram21_run32 : Option (Grid 12) := box22007_6_gram21_run32Rows.map Grid.ofRows
private theorem box22007_6_gram21_run32_eq : (box22007_6_gram21_run0.bind (run row22007Orientation.signs 28 0xa253a243a382a3528271a251a5b9a586a286a186a9b59560a940a640a586a086a065a154a283904385328132803286718271a05140514321)) = box22007_6_gram21_run32 := by decide +kernel

private theorem box22007_6_gram21_run : box22007_6_gram19_right.bind (run row22007Orientation.signs 60 0xa253a243a382a3528271a251a5b9a586a286a186a9b59560a940a640a586a086a065a154a283904385328132803286718271a051405143219460a6406520a586a186a086547642768675a684a154904361728532753284328132803286718271745140515421732153214321802150219460712061203210) = box22007_6_gram21_run32 :=
  run_from_eq row22007Orientation.signs 32 28 0xa253a243a382a3528271a251a5b9a586a286a186a9b59560a940a640a586a086a065a154a283904385328132803286718271a051405143219460a6406520a586a186a086547642768675a684a154904361728532753284328132803286718271745140515421732153214321802150219460712061203210 box22007_6_gram21_run0_eq (box22007_6_gram21_run32_eq)

def box22007_6_gram21 : Tree 12 := .close 60 0xa253a243a382a3528271a251a5b9a586a286a186a9b59560a940a640a586a086a065a154a283904385328132803286718271a051405143219460a6406520a586a186a086547642768675a684a154904361728532753284328132803286718271745140515421732153214321802150219460712061203210
private theorem box22007_6_gram21_checked : box22007_6_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box22007_6_gram21_run (by decide +kernel)

def box22007_6_gram19 : Tree 12 := .split 29 0x4276a06490438132827194607460a684904384328132405143215476427686758532946074608271405165206072753281328271745173217120 1 2 (73474686735494) box22007_6_gram20 box22007_6_gram21
private theorem box22007_6_gram19_checked : box22007_6_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram19_run box22007_6_gram19_left_eq box22007_6_gram19_right_eq box22007_6_gram20_checked box22007_6_gram21_checked

def box22007_6_gram15 : Tree 12 := .split 7 0x8675853265205421532150213210 0 7 (192226007382863) box22007_6_gram16 box22007_6_gram19
private theorem box22007_6_gram15_checked : box22007_6_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram15_run box22007_6_gram15_left_eq box22007_6_gram15_right_eq box22007_6_gram16_checked box22007_6_gram19_checked

def box22007_6_gram13 : Tree 12 := .split 5 0x65438672607282717120 1 2 (65753803340099) box22007_6_gram14 box22007_6_gram15
private theorem box22007_6_gram13_checked : box22007_6_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box22007_6_gram13_run box22007_6_gram13_left_eq box22007_6_gram13_right_eq box22007_6_gram14_checked box22007_6_gram15_checked

def box22007_6_gram5 : Tree 12 := .split 4 0x5432432132102153 0 7 (178078080278683) box22007_6_gram6 box22007_6_gram13
theorem box22007_6_gram5_checked : box22007_6_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box22007_6_gram5_run box22007_6_gram5_left_eq box22007_6_gram5_right_eq box22007_6_gram6_checked box22007_6_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
