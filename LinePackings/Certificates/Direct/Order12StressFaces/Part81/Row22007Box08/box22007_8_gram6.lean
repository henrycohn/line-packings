module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.Bounds

/-! # Gram checks for row 22007 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram5_left.bind (run row22007Orientation.signs 21 0x865390435432427694607460634090434051543242769460746040515432654042765432746060727420))).map Grid.toRows)
private def box22007_8_gram6_run0 : Option (Grid 12) := box22007_8_gram6_run0Rows.map Grid.ofRows
private theorem box22007_8_gram6_run0_eq : (box22007_8_gram5_left.bind (run row22007Orientation.signs 21 0x865390435432427694607460634090434051543242769460746040515432654042765432746060727420)) = box22007_8_gram6_run0 := by decide +kernel

private theorem box22007_8_gram6_run : box22007_8_gram5_left.bind (run row22007Orientation.signs 21 0x865390435432427694607460634090434051543242769460746040515432654042765432746060727420) = box22007_8_gram6_run0 :=
  box22007_8_gram6_run0_eq

private def box22007_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram6_run0 0 0 0 7 (159281777349359) false).map Grid.toRows)
private def box22007_8_gram6_left : Option (Grid 12) := box22007_8_gram6_leftRows.map Grid.ofRows
private theorem box22007_8_gram6_left_eq : splitChild? row22007Orientation.signs box22007_8_gram6_run0 0 0 0 7 (159281777349359) false = box22007_8_gram6_left := by decide +kernel

private def box22007_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram6_run0 0 0 0 7 (159281777349359) true).map Grid.toRows)
private def box22007_8_gram6_right : Option (Grid 12) := box22007_8_gram6_rightRows.map Grid.ofRows
private theorem box22007_8_gram6_right_eq : splitChild? row22007Orientation.signs box22007_8_gram6_run0 0 0 0 7 (159281777349359) true = box22007_8_gram6_right := by decide +kernel

private def box22007_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram6_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a04153219460746061402140752065207120541043104276b695a674a7647164a154215390436542614254324351405195415041619097609560946074604260a9406540914054104310a064915391439043543243514051956094606540541043104276904340625432405154219460746042606520431040769043607240519460))).map Grid.toRows)
private def box22007_8_gram7_run0 : Option (Grid 12) := box22007_8_gram7_run0Rows.map Grid.ofRows
private theorem box22007_8_gram7_run0_eq : (box22007_8_gram6_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a04153219460746061402140752065207120541043104276b695a674a7647164a154215390436542614254324351405195415041619097609560946074604260a9406540914054104310a064915391439043543243514051956094606540541043104276904340625432405154219460746042606520431040769043607240519460)) = box22007_8_gram7_run0 := by decide +kernel

private def box22007_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram7_run0.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a04153219460746061402140752065207120541043104276b695a674a7647164a154215390436542614254324351405195415041619097609560946074604260a940))).map Grid.toRows)
private def box22007_8_gram7_run32 : Option (Grid 12) := box22007_8_gram7_run32Rows.map Grid.ofRows
private theorem box22007_8_gram7_run32_eq : (box22007_8_gram7_run0.bind (run row22007Orientation.signs 32 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a04153219460746061402140752065207120541043104276b695a674a7647164a154215390436542614254324351405195415041619097609560946074604260a940)) = box22007_8_gram7_run32 := by decide +kernel

private def box22007_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram7_run32.bind (run row22007Orientation.signs 21 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a041))).map Grid.toRows)
private def box22007_8_gram7_run64 : Option (Grid 12) := box22007_8_gram7_run64Rows.map Grid.ofRows
private theorem box22007_8_gram7_run64_eq : (box22007_8_gram7_run32.bind (run row22007Orientation.signs 21 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a041)) = box22007_8_gram7_run64 := by decide +kernel

private theorem box22007_8_gram7_run : box22007_8_gram6_left.bind (run row22007Orientation.signs 85 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a04153219460746061402140752065207120541043104276b695a674a7647164a154215390436542614254324351405195415041619097609560946074604260a9406540914054104310a064915391439043543243514051956094606540541043104276904340625432405154219460746042606520431040769043607240519460) = box22007_8_gram7_run64 :=
  run_from_eq row22007Orientation.signs 32 53 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a04153219460746061402140752065207120541043104276b695a674a7647164a154215390436542614254324351405195415041619097609560946074604260a9406540914054104310a064915391439043543243514051956094606540541043104276904340625432405154219460746042606520431040769043607240519460 box22007_8_gram7_run0_eq (run_from_eq row22007Orientation.signs 32 21 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a04153219460746061402140752065207120541043104276b695a674a7647164a154215390436542614254324351405195415041619097609560946074604260a940 box22007_8_gram7_run32_eq (box22007_8_gram7_run64_eq))

def box22007_8_gram7 : Tree 12 := .close 85 0xb4a0b4909460a0b9a0868675b065a974a674a764a064904375625062803285718271435140516541a04153219460746061402140752065207120541043104276b695a674a7647164a154215390436542614254324351405195415041619097609560946074604260a9406540914054104310a064915391439043543243514051956094606540541043104276904340625432405154219460746042606520431040769043607240519460
private theorem box22007_8_gram7_checked : box22007_8_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram7_run (by decide +kernel)

private def box22007_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram6_right.bind (run row22007Orientation.signs 1 0x6072))).map Grid.toRows)
private def box22007_8_gram8_run0 : Option (Grid 12) := box22007_8_gram8_run0Rows.map Grid.ofRows
private theorem box22007_8_gram8_run0_eq : (box22007_8_gram6_right.bind (run row22007Orientation.signs 1 0x6072)) = box22007_8_gram8_run0 := by decide +kernel

private theorem box22007_8_gram8_run : box22007_8_gram6_right.bind (run row22007Orientation.signs 1 0x6072) = box22007_8_gram8_run0 :=
  box22007_8_gram8_run0_eq

private def box22007_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram8_run0 0 0 1 2 (67419924246324) false).map Grid.toRows)
private def box22007_8_gram8_left : Option (Grid 12) := box22007_8_gram8_leftRows.map Grid.ofRows
private theorem box22007_8_gram8_left_eq : splitChild? row22007Orientation.signs box22007_8_gram8_run0 0 0 1 2 (67419924246324) false = box22007_8_gram8_left := by decide +kernel

private def box22007_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram8_run0 0 0 1 2 (67419924246324) true).map Grid.toRows)
private def box22007_8_gram8_right : Option (Grid 12) := box22007_8_gram8_rightRows.map Grid.ofRows
private theorem box22007_8_gram8_right_eq : splitChild? row22007Orientation.signs box22007_8_gram8_run0 0 0 1 2 (67419924246324) true = box22007_8_gram8_right := by decide +kernel

private def box22007_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram8_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_8_gram9_run0 : Option (Grid 12) := box22007_8_gram9_run0Rows.map Grid.ofRows
private theorem box22007_8_gram9_run0_eq : (box22007_8_gram8_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_8_gram9_run0 := by decide +kernel

private theorem box22007_8_gram9_run : box22007_8_gram8_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_8_gram9_run0 :=
  box22007_8_gram9_run0_eq

def box22007_8_gram9 : Tree 12 := .close 2 0x31203251
private theorem box22007_8_gram9_checked : box22007_8_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram9_run (by decide +kernel)

private def box22007_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram8_right.bind (run row22007Orientation.signs 13 0x9043405154214321427674609243405154215321502194603210))).map Grid.toRows)
private def box22007_8_gram10_run0 : Option (Grid 12) := box22007_8_gram10_run0Rows.map Grid.ofRows
private theorem box22007_8_gram10_run0_eq : (box22007_8_gram8_right.bind (run row22007Orientation.signs 13 0x9043405154214321427674609243405154215321502194603210)) = box22007_8_gram10_run0 := by decide +kernel

private theorem box22007_8_gram10_run : box22007_8_gram8_right.bind (run row22007Orientation.signs 13 0x9043405154214321427674609243405154215321502194603210) = box22007_8_gram10_run0 :=
  box22007_8_gram10_run0_eq

private def box22007_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram10_run0 0 0 0 7 (167253615507950) false).map Grid.toRows)
private def box22007_8_gram10_left : Option (Grid 12) := box22007_8_gram10_leftRows.map Grid.ofRows
private theorem box22007_8_gram10_left_eq : splitChild? row22007Orientation.signs box22007_8_gram10_run0 0 0 0 7 (167253615507950) false = box22007_8_gram10_left := by decide +kernel

private def box22007_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram10_run0 0 0 0 7 (167253615507950) true).map Grid.toRows)
private def box22007_8_gram10_right : Option (Grid 12) := box22007_8_gram10_rightRows.map Grid.ofRows
private theorem box22007_8_gram10_right_eq : splitChild? row22007Orientation.signs box22007_8_gram10_run0 0 0 0 7 (167253615507950) true = box22007_8_gram10_right := by decide +kernel

private def box22007_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram10_left.bind (run row22007Orientation.signs 32 0xa096a9b5a06590434321659095609460a64095baa5b9a586a0864276a9b5a0659043405154214321956094607460a940a6409510a5b9a586a08642769043914285328032867182714051542143219560946074609260a940a6409510a0864276a674a76471649143904340628032867182714051542143219460746065206120a0874276a7647164904361726072946074607120))).map Grid.toRows)
private def box22007_8_gram11_run0 : Option (Grid 12) := box22007_8_gram11_run0Rows.map Grid.ofRows
private theorem box22007_8_gram11_run0_eq : (box22007_8_gram10_left.bind (run row22007Orientation.signs 32 0xa096a9b5a06590434321659095609460a64095baa5b9a586a0864276a9b5a0659043405154214321956094607460a940a6409510a5b9a586a08642769043914285328032867182714051542143219560946074609260a940a6409510a0864276a674a76471649143904340628032867182714051542143219460746065206120a0874276a7647164904361726072946074607120)) = box22007_8_gram11_run0 := by decide +kernel

private def box22007_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram11_run0.bind (run row22007Orientation.signs 32 0xa096a9b5a06590434321659095609460a64095baa5b9a586a0864276a9b5a0659043405154214321956094607460a940a6409510a5b9a586a0864276904391428532803286718271405154214321956094607460))).map Grid.toRows)
private def box22007_8_gram11_run32 : Option (Grid 12) := box22007_8_gram11_run32Rows.map Grid.ofRows
private theorem box22007_8_gram11_run32_eq : (box22007_8_gram11_run0.bind (run row22007Orientation.signs 32 0xa096a9b5a06590434321659095609460a64095baa5b9a586a0864276a9b5a0659043405154214321956094607460a940a6409510a5b9a586a0864276904391428532803286718271405154214321956094607460)) = box22007_8_gram11_run32 := by decide +kernel

private def box22007_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram11_run32.bind (run row22007Orientation.signs 10 0xa096a9b5a06590434321659095609460a64095ba))).map Grid.toRows)
private def box22007_8_gram11_run64 : Option (Grid 12) := box22007_8_gram11_run64Rows.map Grid.ofRows
private theorem box22007_8_gram11_run64_eq : (box22007_8_gram11_run32.bind (run row22007Orientation.signs 10 0xa096a9b5a06590434321659095609460a64095ba)) = box22007_8_gram11_run64 := by decide +kernel

private theorem box22007_8_gram11_run : box22007_8_gram10_left.bind (run row22007Orientation.signs 74 0xa096a9b5a06590434321659095609460a64095baa5b9a586a0864276a9b5a0659043405154214321956094607460a940a6409510a5b9a586a08642769043914285328032867182714051542143219560946074609260a940a6409510a0864276a674a76471649143904340628032867182714051542143219460746065206120a0874276a7647164904361726072946074607120) = box22007_8_gram11_run64 :=
  run_from_eq row22007Orientation.signs 32 42 0xa096a9b5a06590434321659095609460a64095baa5b9a586a0864276a9b5a0659043405154214321956094607460a940a6409510a5b9a586a08642769043914285328032867182714051542143219560946074609260a940a6409510a0864276a674a76471649143904340628032867182714051542143219460746065206120a0874276a7647164904361726072946074607120 box22007_8_gram11_run0_eq (run_from_eq row22007Orientation.signs 32 10 0xa096a9b5a06590434321659095609460a64095baa5b9a586a0864276a9b5a0659043405154214321956094607460a940a6409510a5b9a586a0864276904391428532803286718271405154214321956094607460 box22007_8_gram11_run32_eq (box22007_8_gram11_run64_eq))

def box22007_8_gram11 : Tree 12 := .close 74 0xa096a9b5a06590434321659095609460a64095baa5b9a586a0864276a9b5a0659043405154214321956094607460a940a6409510a5b9a586a08642769043914285328032867182714051542143219560946074609260a940a6409510a0864276a674a76471649143904340628032867182714051542143219460746065206120a0874276a7647164904361726072946074607120
private theorem box22007_8_gram11_checked : box22007_8_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram11_run (by decide +kernel)

private def box22007_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram10_right.bind (run row22007Orientation.signs 25 0xa2874276914390439460746090434051542143214276a7649460746040515421427690439460746065206172607282717120))).map Grid.toRows)
private def box22007_8_gram12_run0 : Option (Grid 12) := box22007_8_gram12_run0Rows.map Grid.ofRows
private theorem box22007_8_gram12_run0_eq : (box22007_8_gram10_right.bind (run row22007Orientation.signs 25 0xa2874276914390439460746090434051542143214276a7649460746040515421427690439460746065206172607282717120)) = box22007_8_gram12_run0 := by decide +kernel

private theorem box22007_8_gram12_run : box22007_8_gram10_right.bind (run row22007Orientation.signs 25 0xa2874276914390439460746090434051542143214276a7649460746040515421427690439460746065206172607282717120) = box22007_8_gram12_run0 :=
  box22007_8_gram12_run0_eq

private def box22007_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram12_run0 0 0 1 2 (75077520755893) false).map Grid.toRows)
private def box22007_8_gram12_left : Option (Grid 12) := box22007_8_gram12_leftRows.map Grid.ofRows
private theorem box22007_8_gram12_left_eq : splitChild? row22007Orientation.signs box22007_8_gram12_run0 0 0 1 2 (75077520755893) false = box22007_8_gram12_left := by decide +kernel

private def box22007_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram12_run0 0 0 1 2 (75077520755893) true).map Grid.toRows)
private def box22007_8_gram12_right : Option (Grid 12) := box22007_8_gram12_rightRows.map Grid.ofRows
private theorem box22007_8_gram12_right_eq : splitChild? row22007Orientation.signs box22007_8_gram12_run0 0 0 1 2 (75077520755893) true = box22007_8_gram12_right := by decide +kernel

private def box22007_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram12_left.bind (run row22007Orientation.signs 32 0x765275906590976095baa5b9a586a9b5867590438532827195609460a940a64075206520a586a0868675a68484939043a04285327532843281328032987186718271405165415421732153214321502197609460712061203210))).map Grid.toRows)
private def box22007_8_gram13_run0 : Option (Grid 12) := box22007_8_gram13_run0Rows.map Grid.ofRows
private theorem box22007_8_gram13_run0_eq : (box22007_8_gram12_left.bind (run row22007Orientation.signs 32 0x765275906590976095baa5b9a586a9b5867590438532827195609460a940a64075206520a586a0868675a68484939043a04285327532843281328032987186718271405165415421732153214321502197609460712061203210)) = box22007_8_gram13_run0 := by decide +kernel

private def box22007_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram13_run0.bind (run row22007Orientation.signs 13 0x765275906590976095baa5b9a586a9b586759043853282719560))).map Grid.toRows)
private def box22007_8_gram13_run32 : Option (Grid 12) := box22007_8_gram13_run32Rows.map Grid.ofRows
private theorem box22007_8_gram13_run32_eq : (box22007_8_gram13_run0.bind (run row22007Orientation.signs 13 0x765275906590976095baa5b9a586a9b586759043853282719560)) = box22007_8_gram13_run32 := by decide +kernel

private theorem box22007_8_gram13_run : box22007_8_gram12_left.bind (run row22007Orientation.signs 45 0x765275906590976095baa5b9a586a9b5867590438532827195609460a940a64075206520a586a0868675a68484939043a04285327532843281328032987186718271405165415421732153214321502197609460712061203210) = box22007_8_gram13_run32 :=
  run_from_eq row22007Orientation.signs 32 13 0x765275906590976095baa5b9a586a9b5867590438532827195609460a940a64075206520a586a0868675a68484939043a04285327532843281328032987186718271405165415421732153214321502197609460712061203210 box22007_8_gram13_run0_eq (box22007_8_gram13_run32_eq)

def box22007_8_gram13 : Tree 12 := .close 45 0x765275906590976095baa5b9a586a9b5867590438532827195609460a940a64075206520a586a0868675a68484939043a04285327532843281328032987186718271405165415421732153214321502197609460712061203210
private theorem box22007_8_gram13_checked : box22007_8_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram13_run (by decide +kernel)

private def box22007_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram12_right.bind (run row22007Orientation.signs 32 0x86a56590a64095baa5b9a586a086a9b58532867182719560a940a6406520a586a0868675a684849395439043a04285327532843281328032987186718271405154217321532143215021976094609160712061203210))).map Grid.toRows)
private def box22007_8_gram14_run0 : Option (Grid 12) := box22007_8_gram14_run0Rows.map Grid.ofRows
private theorem box22007_8_gram14_run0_eq : (box22007_8_gram12_right.bind (run row22007Orientation.signs 32 0x86a56590a64095baa5b9a586a086a9b58532867182719560a940a6406520a586a0868675a684849395439043a04285327532843281328032987186718271405154217321532143215021976094609160712061203210)) = box22007_8_gram14_run0 := by decide +kernel

private def box22007_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram14_run0.bind (run row22007Orientation.signs 11 0x86a56590a64095baa5b9a586a086a9b5853286718271))).map Grid.toRows)
private def box22007_8_gram14_run32 : Option (Grid 12) := box22007_8_gram14_run32Rows.map Grid.ofRows
private theorem box22007_8_gram14_run32_eq : (box22007_8_gram14_run0.bind (run row22007Orientation.signs 11 0x86a56590a64095baa5b9a586a086a9b5853286718271)) = box22007_8_gram14_run32 := by decide +kernel

private theorem box22007_8_gram14_run : box22007_8_gram12_right.bind (run row22007Orientation.signs 43 0x86a56590a64095baa5b9a586a086a9b58532867182719560a940a6406520a586a0868675a684849395439043a04285327532843281328032987186718271405154217321532143215021976094609160712061203210) = box22007_8_gram14_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0x86a56590a64095baa5b9a586a086a9b58532867182719560a940a6406520a586a0868675a684849395439043a04285327532843281328032987186718271405154217321532143215021976094609160712061203210 box22007_8_gram14_run0_eq (box22007_8_gram14_run32_eq)

def box22007_8_gram14 : Tree 12 := .close 43 0x86a56590a64095baa5b9a586a086a9b58532867182719560a940a6406520a586a0868675a684849395439043a04285327532843281328032987186718271405154217321532143215021976094609160712061203210
private theorem box22007_8_gram14_checked : box22007_8_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram14_run (by decide +kernel)

def box22007_8_gram12 : Tree 12 := .split 25 0xa2874276914390439460746090434051542143214276a7649460746040515421427690439460746065206172607282717120 1 2 (75077520755893) box22007_8_gram13 box22007_8_gram14
private theorem box22007_8_gram12_checked : box22007_8_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram12_run box22007_8_gram12_left_eq box22007_8_gram12_right_eq box22007_8_gram13_checked box22007_8_gram14_checked

def box22007_8_gram10 : Tree 12 := .split 13 0x9043405154214321427674609243405154215321502194603210 0 7 (167253615507950) box22007_8_gram11 box22007_8_gram12
private theorem box22007_8_gram10_checked : box22007_8_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram10_run box22007_8_gram10_left_eq box22007_8_gram10_right_eq box22007_8_gram11_checked box22007_8_gram12_checked

def box22007_8_gram8 : Tree 12 := .split 1 0x6072 1 2 (67419924246324) box22007_8_gram9 box22007_8_gram10
private theorem box22007_8_gram8_checked : box22007_8_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram8_run box22007_8_gram8_left_eq box22007_8_gram8_right_eq box22007_8_gram9_checked box22007_8_gram10_checked

def box22007_8_gram6 : Tree 12 := .split 21 0x865390435432427694607460634090434051543242769460746040515432654042765432746060727420 0 7 (159281777349359) box22007_8_gram7 box22007_8_gram8
theorem box22007_8_gram6_checked : box22007_8_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram6_run box22007_8_gram6_left_eq box22007_8_gram6_right_eq box22007_8_gram7_checked box22007_8_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
