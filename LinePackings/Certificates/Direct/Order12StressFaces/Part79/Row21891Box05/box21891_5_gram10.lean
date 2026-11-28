module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box05.Bounds

/-! # Gram checks for row 21891 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21891_5_gram10_run : box21891_5_gram0_right.bind (run row21891Orientation.signs 0 0x0) = box21891_5_gram0_right :=
  run_from_zero row21891Orientation.signs 0 box21891_5_gram0_right

private def box21891_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram0_right 0 0 2 4 (-62507358118652) false).map Grid.toRows)
private def box21891_5_gram10_left : Option (Grid 12) := box21891_5_gram10_leftRows.map Grid.ofRows
private theorem box21891_5_gram10_left_eq : splitChild? row21891Orientation.signs box21891_5_gram0_right 0 0 2 4 (-62507358118652) false = box21891_5_gram10_left := by decide +kernel

private def box21891_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram0_right 0 0 2 4 (-62507358118652) true).map Grid.toRows)
private def box21891_5_gram10_right : Option (Grid 12) := box21891_5_gram10_rightRows.map Grid.ofRows
private theorem box21891_5_gram10_right_eq : splitChild? row21891Orientation.signs box21891_5_gram0_right 0 0 2 4 (-62507358118652) true = box21891_5_gram10_right := by decide +kernel

private theorem box21891_5_gram11_run : box21891_5_gram10_left.bind (run row21891Orientation.signs 0 0x0) = box21891_5_gram10_left :=
  run_from_zero row21891Orientation.signs 0 box21891_5_gram10_left

private def box21891_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram10_left 0 0 1 2 (80448472648799) false).map Grid.toRows)
private def box21891_5_gram11_left : Option (Grid 12) := box21891_5_gram11_leftRows.map Grid.ofRows
private theorem box21891_5_gram11_left_eq : splitChild? row21891Orientation.signs box21891_5_gram10_left 0 0 1 2 (80448472648799) false = box21891_5_gram11_left := by decide +kernel

private def box21891_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram10_left 0 0 1 2 (80448472648799) true).map Grid.toRows)
private def box21891_5_gram11_right : Option (Grid 12) := box21891_5_gram11_rightRows.map Grid.ofRows
private theorem box21891_5_gram11_right_eq : splitChild? row21891Orientation.signs box21891_5_gram10_left 0 0 1 2 (80448472648799) true = box21891_5_gram11_right := by decide +kernel

private def box21891_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram11_left.bind (run row21891Orientation.signs 16 0x7051a3414321321021534372953032102153a142532132102153325153215021))).map Grid.toRows)
private def box21891_5_gram12_run0 : Option (Grid 12) := box21891_5_gram12_run0Rows.map Grid.ofRows
private theorem box21891_5_gram12_run0_eq : (box21891_5_gram11_left.bind (run row21891Orientation.signs 16 0x7051a3414321321021534372953032102153a142532132102153325153215021)) = box21891_5_gram12_run0 := by decide +kernel

private theorem box21891_5_gram12_run : box21891_5_gram11_left.bind (run row21891Orientation.signs 16 0x7051a3414321321021534372953032102153a142532132102153325153215021) = box21891_5_gram12_run0 :=
  box21891_5_gram12_run0_eq

private def box21891_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram12_run0 0 0 2 4 (-84269260059135) false).map Grid.toRows)
private def box21891_5_gram12_left : Option (Grid 12) := box21891_5_gram12_leftRows.map Grid.ofRows
private theorem box21891_5_gram12_left_eq : splitChild? row21891Orientation.signs box21891_5_gram12_run0 0 0 2 4 (-84269260059135) false = box21891_5_gram12_left := by decide +kernel

private def box21891_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram12_run0 0 0 2 4 (-84269260059135) true).map Grid.toRows)
private def box21891_5_gram12_right : Option (Grid 12) := box21891_5_gram12_rightRows.map Grid.ofRows
private theorem box21891_5_gram12_right_eq : splitChild? row21891Orientation.signs box21891_5_gram12_run0 0 0 2 4 (-84269260059135) true = box21891_5_gram12_right := by decide +kernel

private def box21891_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram12_left.bind (run row21891Orientation.signs 4 0x6072764270425432))).map Grid.toRows)
private def box21891_5_gram13_run0 : Option (Grid 12) := box21891_5_gram13_run0Rows.map Grid.ofRows
private theorem box21891_5_gram13_run0_eq : (box21891_5_gram12_left.bind (run row21891Orientation.signs 4 0x6072764270425432)) = box21891_5_gram13_run0 := by decide +kernel

private theorem box21891_5_gram13_run : box21891_5_gram12_left.bind (run row21891Orientation.signs 4 0x6072764270425432) = box21891_5_gram13_run0 :=
  box21891_5_gram13_run0_eq

private def box21891_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram13_run0 0 0 1 2 (64930738573618) false).map Grid.toRows)
private def box21891_5_gram13_left : Option (Grid 12) := box21891_5_gram13_leftRows.map Grid.ofRows
private theorem box21891_5_gram13_left_eq : splitChild? row21891Orientation.signs box21891_5_gram13_run0 0 0 1 2 (64930738573618) false = box21891_5_gram13_left := by decide +kernel

private def box21891_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram13_run0 0 0 1 2 (64930738573618) true).map Grid.toRows)
private def box21891_5_gram13_right : Option (Grid 12) := box21891_5_gram13_rightRows.map Grid.ofRows
private theorem box21891_5_gram13_right_eq : splitChild? row21891Orientation.signs box21891_5_gram13_run0 0 0 1 2 (64930738573618) true = box21891_5_gram13_right := by decide +kernel

private def box21891_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram13_left.bind (run row21891Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box21891_5_gram14_run0 : Option (Grid 12) := box21891_5_gram14_run0Rows.map Grid.ofRows
private theorem box21891_5_gram14_run0_eq : (box21891_5_gram13_left.bind (run row21891Orientation.signs 5 0x50212150502121303251)) = box21891_5_gram14_run0 := by decide +kernel

private theorem box21891_5_gram14_run : box21891_5_gram13_left.bind (run row21891Orientation.signs 5 0x50212150502121303251) = box21891_5_gram14_run0 :=
  box21891_5_gram14_run0_eq

def box21891_5_gram14 : Tree 12 := .close 5 0x50212150502121303251
private theorem box21891_5_gram14_checked : box21891_5_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_5_gram14_run (by decide +kernel)

private def box21891_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram13_right.bind (run row21891Orientation.signs 9 0x6172a05173219460a1425321502140213210))).map Grid.toRows)
private def box21891_5_gram15_run0 : Option (Grid 12) := box21891_5_gram15_run0Rows.map Grid.ofRows
private theorem box21891_5_gram15_run0_eq : (box21891_5_gram13_right.bind (run row21891Orientation.signs 9 0x6172a05173219460a1425321502140213210)) = box21891_5_gram15_run0 := by decide +kernel

private theorem box21891_5_gram15_run : box21891_5_gram13_right.bind (run row21891Orientation.signs 9 0x6172a05173219460a1425321502140213210) = box21891_5_gram15_run0 :=
  box21891_5_gram15_run0_eq

private def box21891_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram15_run0 0 0 2 4 (-95150211029376) false).map Grid.toRows)
private def box21891_5_gram15_left : Option (Grid 12) := box21891_5_gram15_leftRows.map Grid.ofRows
private theorem box21891_5_gram15_left_eq : splitChild? row21891Orientation.signs box21891_5_gram15_run0 0 0 2 4 (-95150211029376) false = box21891_5_gram15_left := by decide +kernel

private def box21891_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram15_run0 0 0 2 4 (-95150211029376) true).map Grid.toRows)
private def box21891_5_gram15_right : Option (Grid 12) := box21891_5_gram15_rightRows.map Grid.ofRows
private theorem box21891_5_gram15_right_eq : splitChild? row21891Orientation.signs box21891_5_gram15_run0 0 0 2 4 (-95150211029376) true = box21891_5_gram15_right := by decide +kernel

private def box21891_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram15_left.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8a8b6b586a6748693a76285329871867195718271a751a8219760a94098baa8b9b6a9b5a69143657263726172a83275328132978198718271a05173217021a96097609460a6407164a35486939163a253954363726072976276426542a3427342a1426142a0427042a3415421432140219240))).map Grid.toRows)
private def box21891_5_gram16_run0 : Option (Grid 12) := box21891_5_gram16_run0Rows.map Grid.ofRows
private theorem box21891_5_gram16_run0_eq : (box21891_5_gram15_left.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8a8b6b586a6748693a76285329871867195718271a751a8219760a94098baa8b9b6a9b5a69143657263726172a83275328132978198718271a05173217021a96097609460a6407164a35486939163a253954363726072976276426542a3427342a1426142a0427042a3415421432140219240)) = box21891_5_gram16_run0 := by decide +kernel

private def box21891_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram16_run0.bind (run row21891Orientation.signs 29 0x85baa8b9b5a9a9b8a8b6b586a6748693a76285329871867195718271a751a8219760a94098baa8b9b6a9b5a69143657263726172a83275328132))).map Grid.toRows)
private def box21891_5_gram16_run32 : Option (Grid 12) := box21891_5_gram16_run32Rows.map Grid.ofRows
private theorem box21891_5_gram16_run32_eq : (box21891_5_gram16_run0.bind (run row21891Orientation.signs 29 0x85baa8b9b5a9a9b8a8b6b586a6748693a76285329871867195718271a751a8219760a94098baa8b9b6a9b5a69143657263726172a83275328132)) = box21891_5_gram16_run32 := by decide +kernel

private theorem box21891_5_gram16_run : box21891_5_gram15_left.bind (run row21891Orientation.signs 61 0x85baa8b9b5a9a9b8a8b6b586a6748693a76285329871867195718271a751a8219760a94098baa8b9b6a9b5a69143657263726172a83275328132978198718271a05173217021a96097609460a6407164a35486939163a253954363726072976276426542a3427342a1426142a0427042a3415421432140219240) = box21891_5_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 29 0x85baa8b9b5a9a9b8a8b6b586a6748693a76285329871867195718271a751a8219760a94098baa8b9b6a9b5a69143657263726172a83275328132978198718271a05173217021a96097609460a6407164a35486939163a253954363726072976276426542a3427342a1426142a0427042a3415421432140219240 box21891_5_gram16_run0_eq (box21891_5_gram16_run32_eq)

def box21891_5_gram16 : Tree 12 := .close 61 0x85baa8b9b5a9a9b8a8b6b586a6748693a76285329871867195718271a751a8219760a94098baa8b9b6a9b5a69143657263726172a83275328132978198718271a05173217021a96097609460a6407164a35486939163a253954363726072976276426542a3427342a1426142a0427042a3415421432140219240
private theorem box21891_5_gram16_checked : box21891_5_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_5_gram16_run (by decide +kernel)

private def box21891_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram15_right.bind (run row21891Orientation.signs 32 0x97629781928198baa8b9a9b8a832813298718271a940a240924098baa8b991439762a832813298718271a051a960976094609260a640a2407164a354a154a054924391439043607297627642a3426142a04270424051542143219240))).map Grid.toRows)
private def box21891_5_gram17_run0 : Option (Grid 12) := box21891_5_gram17_run0Rows.map Grid.ofRows
private theorem box21891_5_gram17_run0_eq : (box21891_5_gram15_right.bind (run row21891Orientation.signs 32 0x97629781928198baa8b9a9b8a832813298718271a940a240924098baa8b991439762a832813298718271a051a960976094609260a640a2407164a354a154a054924391439043607297627642a3426142a04270424051542143219240)) = box21891_5_gram17_run0 := by decide +kernel

private def box21891_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram17_run0.bind (run row21891Orientation.signs 14 0x97629781928198baa8b9a9b8a832813298718271a940a240924098ba))).map Grid.toRows)
private def box21891_5_gram17_run32 : Option (Grid 12) := box21891_5_gram17_run32Rows.map Grid.ofRows
private theorem box21891_5_gram17_run32_eq : (box21891_5_gram17_run0.bind (run row21891Orientation.signs 14 0x97629781928198baa8b9a9b8a832813298718271a940a240924098ba)) = box21891_5_gram17_run32 := by decide +kernel

private theorem box21891_5_gram17_run : box21891_5_gram15_right.bind (run row21891Orientation.signs 46 0x97629781928198baa8b9a9b8a832813298718271a940a240924098baa8b991439762a832813298718271a051a960976094609260a640a2407164a354a154a054924391439043607297627642a3426142a04270424051542143219240) = box21891_5_gram17_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0x97629781928198baa8b9a9b8a832813298718271a940a240924098baa8b991439762a832813298718271a051a960976094609260a640a2407164a354a154a054924391439043607297627642a3426142a04270424051542143219240 box21891_5_gram17_run0_eq (box21891_5_gram17_run32_eq)

def box21891_5_gram17 : Tree 12 := .close 46 0x97629781928198baa8b9a9b8a832813298718271a940a240924098baa8b991439762a832813298718271a051a960976094609260a640a2407164a354a154a054924391439043607297627642a3426142a04270424051542143219240
private theorem box21891_5_gram17_checked : box21891_5_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box21891_5_gram17_run (by decide +kernel)

def box21891_5_gram15 : Tree 12 := .split 9 0x6172a05173219460a1425321502140213210 2 4 (-95150211029376) box21891_5_gram16 box21891_5_gram17
private theorem box21891_5_gram15_checked : box21891_5_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_5_gram15_run box21891_5_gram15_left_eq box21891_5_gram15_right_eq box21891_5_gram16_checked box21891_5_gram17_checked

def box21891_5_gram13 : Tree 12 := .split 4 0x6072764270425432 1 2 (64930738573618) box21891_5_gram14 box21891_5_gram15
private theorem box21891_5_gram13_checked : box21891_5_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_5_gram13_run box21891_5_gram13_left_eq box21891_5_gram13_right_eq box21891_5_gram14_checked box21891_5_gram15_checked

private def box21891_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram12_right.bind (run row21891Orientation.signs 5 0x61726072764270425432))).map Grid.toRows)
private def box21891_5_gram18_run0 : Option (Grid 12) := box21891_5_gram18_run0Rows.map Grid.ofRows
private theorem box21891_5_gram18_run0_eq : (box21891_5_gram12_right.bind (run row21891Orientation.signs 5 0x61726072764270425432)) = box21891_5_gram18_run0 := by decide +kernel

private theorem box21891_5_gram18_run : box21891_5_gram12_right.bind (run row21891Orientation.signs 5 0x61726072764270425432) = box21891_5_gram18_run0 :=
  box21891_5_gram18_run0_eq

private def box21891_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram18_run0 0 0 1 2 (64930738573618) false).map Grid.toRows)
private def box21891_5_gram18_left : Option (Grid 12) := box21891_5_gram18_leftRows.map Grid.ofRows
private theorem box21891_5_gram18_left_eq : splitChild? row21891Orientation.signs box21891_5_gram18_run0 0 0 1 2 (64930738573618) false = box21891_5_gram18_left := by decide +kernel

private def box21891_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram18_run0 0 0 1 2 (64930738573618) true).map Grid.toRows)
private def box21891_5_gram18_right : Option (Grid 12) := box21891_5_gram18_rightRows.map Grid.ofRows
private theorem box21891_5_gram18_right_eq : splitChild? row21891Orientation.signs box21891_5_gram18_run0 0 0 1 2 (64930738573618) true = box21891_5_gram18_right := by decide +kernel

private def box21891_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram18_left.bind (run row21891Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box21891_5_gram19_run0 : Option (Grid 12) := box21891_5_gram19_run0Rows.map Grid.ofRows
private theorem box21891_5_gram19_run0_eq : (box21891_5_gram18_left.bind (run row21891Orientation.signs 5 0x50212150502121303251)) = box21891_5_gram19_run0 := by decide +kernel

private theorem box21891_5_gram19_run : box21891_5_gram18_left.bind (run row21891Orientation.signs 5 0x50212150502121303251) = box21891_5_gram19_run0 :=
  box21891_5_gram19_run0_eq

def box21891_5_gram19 : Tree 12 := .close 5 0x50212150502121303251
private theorem box21891_5_gram19_checked : box21891_5_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box21891_5_gram19_run (by decide +kernel)

private def box21891_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram18_right.bind (run row21891Orientation.signs 14 0x946092439043946090438271a0519460405154215321432150213210))).map Grid.toRows)
private def box21891_5_gram20_run0 : Option (Grid 12) := box21891_5_gram20_run0Rows.map Grid.ofRows
private theorem box21891_5_gram20_run0_eq : (box21891_5_gram18_right.bind (run row21891Orientation.signs 14 0x946092439043946090438271a0519460405154215321432150213210)) = box21891_5_gram20_run0 := by decide +kernel

private theorem box21891_5_gram20_run : box21891_5_gram18_right.bind (run row21891Orientation.signs 14 0x946092439043946090438271a0519460405154215321432150213210) = box21891_5_gram20_run0 :=
  box21891_5_gram20_run0_eq

private def box21891_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram20_run0 0 0 2 4 (-73388309088894) false).map Grid.toRows)
private def box21891_5_gram20_left : Option (Grid 12) := box21891_5_gram20_leftRows.map Grid.ofRows
private theorem box21891_5_gram20_left_eq : splitChild? row21891Orientation.signs box21891_5_gram20_run0 0 0 2 4 (-73388309088894) false = box21891_5_gram20_left := by decide +kernel

private def box21891_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram20_run0 0 0 2 4 (-73388309088894) true).map Grid.toRows)
private def box21891_5_gram20_right : Option (Grid 12) := box21891_5_gram20_rightRows.map Grid.ofRows
private theorem box21891_5_gram20_right_eq : splitChild? row21891Orientation.signs box21891_5_gram20_run0 0 0 2 4 (-73388309088894) true = box21891_5_gram20_right := by decide +kernel

private def box21891_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram20_left.bind (run row21891Orientation.signs 32 0xa253a243a382a352a281a8b9a9b8a85484938532843298718271a94098baa8b9a854849391439762a832853284328132987182719460a940a24092407164a354a154a054924391439043607297627642a3426142a04270424051542143219240))).map Grid.toRows)
private def box21891_5_gram21_run0 : Option (Grid 12) := box21891_5_gram21_run0Rows.map Grid.ofRows
private theorem box21891_5_gram21_run0_eq : (box21891_5_gram20_left.bind (run row21891Orientation.signs 32 0xa253a243a382a352a281a8b9a9b8a85484938532843298718271a94098baa8b9a854849391439762a832853284328132987182719460a940a24092407164a354a154a054924391439043607297627642a3426142a04270424051542143219240)) = box21891_5_gram21_run0 := by decide +kernel

private def box21891_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram21_run0.bind (run row21891Orientation.signs 16 0xa253a243a382a352a281a8b9a9b8a85484938532843298718271a94098baa8b9))).map Grid.toRows)
private def box21891_5_gram21_run32 : Option (Grid 12) := box21891_5_gram21_run32Rows.map Grid.ofRows
private theorem box21891_5_gram21_run32_eq : (box21891_5_gram21_run0.bind (run row21891Orientation.signs 16 0xa253a243a382a352a281a8b9a9b8a85484938532843298718271a94098baa8b9)) = box21891_5_gram21_run32 := by decide +kernel

private theorem box21891_5_gram21_run : box21891_5_gram20_left.bind (run row21891Orientation.signs 48 0xa253a243a382a352a281a8b9a9b8a85484938532843298718271a94098baa8b9a854849391439762a832853284328132987182719460a940a24092407164a354a154a054924391439043607297627642a3426142a04270424051542143219240) = box21891_5_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 16 0xa253a243a382a352a281a8b9a9b8a85484938532843298718271a94098baa8b9a854849391439762a832853284328132987182719460a940a24092407164a354a154a054924391439043607297627642a3426142a04270424051542143219240 box21891_5_gram21_run0_eq (box21891_5_gram21_run32_eq)

def box21891_5_gram21 : Tree 12 := .close 48 0xa253a243a382a352a281a8b9a9b8a85484938532843298718271a94098baa8b9a854849391439762a832853284328132987182719460a940a24092407164a354a154a054924391439043607297627642a3426142a04270424051542143219240
private theorem box21891_5_gram21_checked : box21891_5_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box21891_5_gram21_run (by decide +kernel)

private def box21891_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram20_right.bind (run row21891Orientation.signs 32 0x21a5a185a86585a4a283a253a382a342a142853284328132a2818271a8b9a6b9a9b8a865867484938532843281329871867182719460a940a640a24098baa865a06586749143904397628532843281328671827165419460a940924086747164a354a154a05492439043607276426142a042704284325432405154214321))).map Grid.toRows)
private def box21891_5_gram22_run0 : Option (Grid 12) := box21891_5_gram22_run0Rows.map Grid.ofRows
private theorem box21891_5_gram22_run0_eq : (box21891_5_gram20_right.bind (run row21891Orientation.signs 32 0x21a5a185a86585a4a283a253a382a342a142853284328132a2818271a8b9a6b9a9b8a865867484938532843281329871867182719460a940a640a24098baa865a06586749143904397628532843281328671827165419460a940924086747164a354a154a05492439043607276426142a042704284325432405154214321)) = box21891_5_gram22_run0 := by decide +kernel

private def box21891_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram22_run0.bind (run row21891Orientation.signs 31 0x21a5a185a86585a4a283a253a382a342a142853284328132a2818271a8b9a6b9a9b8a865867484938532843281329871867182719460a940a640a24098ba))).map Grid.toRows)
private def box21891_5_gram22_run32 : Option (Grid 12) := box21891_5_gram22_run32Rows.map Grid.ofRows
private theorem box21891_5_gram22_run32_eq : (box21891_5_gram22_run0.bind (run row21891Orientation.signs 31 0x21a5a185a86585a4a283a253a382a342a142853284328132a2818271a8b9a6b9a9b8a865867484938532843281329871867182719460a940a640a24098ba)) = box21891_5_gram22_run32 := by decide +kernel

private theorem box21891_5_gram22_run : box21891_5_gram20_right.bind (run row21891Orientation.signs 63 0x21a5a185a86585a4a283a253a382a342a142853284328132a2818271a8b9a6b9a9b8a865867484938532843281329871867182719460a940a640a24098baa865a06586749143904397628532843281328671827165419460a940924086747164a354a154a05492439043607276426142a042704284325432405154214321) = box21891_5_gram22_run32 :=
  run_from_eq row21891Orientation.signs 32 31 0x21a5a185a86585a4a283a253a382a342a142853284328132a2818271a8b9a6b9a9b8a865867484938532843281329871867182719460a940a640a24098baa865a06586749143904397628532843281328671827165419460a940924086747164a354a154a05492439043607276426142a042704284325432405154214321 box21891_5_gram22_run0_eq (box21891_5_gram22_run32_eq)

def box21891_5_gram22 : Tree 12 := .close 63 0x21a5a185a86585a4a283a253a382a342a142853284328132a2818271a8b9a6b9a9b8a865867484938532843281329871867182719460a940a640a24098baa865a06586749143904397628532843281328671827165419460a940924086747164a354a154a05492439043607276426142a042704284325432405154214321
private theorem box21891_5_gram22_checked : box21891_5_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box21891_5_gram22_run (by decide +kernel)

def box21891_5_gram20 : Tree 12 := .split 14 0x946092439043946090438271a0519460405154215321432150213210 2 4 (-73388309088894) box21891_5_gram21 box21891_5_gram22
private theorem box21891_5_gram20_checked : box21891_5_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box21891_5_gram20_run box21891_5_gram20_left_eq box21891_5_gram20_right_eq box21891_5_gram21_checked box21891_5_gram22_checked

def box21891_5_gram18 : Tree 12 := .split 5 0x61726072764270425432 1 2 (64930738573618) box21891_5_gram19 box21891_5_gram20
private theorem box21891_5_gram18_checked : box21891_5_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_5_gram18_run box21891_5_gram18_left_eq box21891_5_gram18_right_eq box21891_5_gram19_checked box21891_5_gram20_checked

def box21891_5_gram12 : Tree 12 := .split 16 0x7051a3414321321021534372953032102153a142532132102153325153215021 2 4 (-84269260059135) box21891_5_gram13 box21891_5_gram18
private theorem box21891_5_gram12_checked : box21891_5_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_5_gram12_run box21891_5_gram12_left_eq box21891_5_gram12_right_eq box21891_5_gram13_checked box21891_5_gram18_checked

private def box21891_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram11_right.bind (run row21891Orientation.signs 25 0x2130321075328132803270328271823173215321502121303210813282712130321021303210a34121303210a14221303210))).map Grid.toRows)
private def box21891_5_gram23_run0 : Option (Grid 12) := box21891_5_gram23_run0Rows.map Grid.ofRows
private theorem box21891_5_gram23_run0_eq : (box21891_5_gram11_right.bind (run row21891Orientation.signs 25 0x2130321075328132803270328271823173215321502121303210813282712130321021303210a34121303210a14221303210)) = box21891_5_gram23_run0 := by decide +kernel

private theorem box21891_5_gram23_run : box21891_5_gram11_right.bind (run row21891Orientation.signs 25 0x2130321075328132803270328271823173215321502121303210813282712130321021303210a34121303210a14221303210) = box21891_5_gram23_run0 :=
  box21891_5_gram23_run0_eq

private def box21891_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram23_run0 0 0 2 4 (-84269260059135) false).map Grid.toRows)
private def box21891_5_gram23_left : Option (Grid 12) := box21891_5_gram23_leftRows.map Grid.ofRows
private theorem box21891_5_gram23_left_eq : splitChild? row21891Orientation.signs box21891_5_gram23_run0 0 0 2 4 (-84269260059135) false = box21891_5_gram23_left := by decide +kernel

private def box21891_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram23_run0 0 0 2 4 (-84269260059135) true).map Grid.toRows)
private def box21891_5_gram23_right : Option (Grid 12) := box21891_5_gram23_rightRows.map Grid.ofRows
private theorem box21891_5_gram23_right_eq : splitChild? row21891Orientation.signs box21891_5_gram23_run0 0 0 2 4 (-84269260059135) true = box21891_5_gram23_right := by decide +kernel

private def box21891_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram23_left.bind (run row21891Orientation.signs 4 0x9460a0514372a142))).map Grid.toRows)
private def box21891_5_gram24_run0 : Option (Grid 12) := box21891_5_gram24_run0Rows.map Grid.ofRows
private theorem box21891_5_gram24_run0_eq : (box21891_5_gram23_left.bind (run row21891Orientation.signs 4 0x9460a0514372a142)) = box21891_5_gram24_run0 := by decide +kernel

private theorem box21891_5_gram24_run : box21891_5_gram23_left.bind (run row21891Orientation.signs 4 0x9460a0514372a142) = box21891_5_gram24_run0 :=
  box21891_5_gram24_run0_eq

private def box21891_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram24_run0 0 0 2 4 (-95150211029376) false).map Grid.toRows)
private def box21891_5_gram24_left : Option (Grid 12) := box21891_5_gram24_leftRows.map Grid.ofRows
private theorem box21891_5_gram24_left_eq : splitChild? row21891Orientation.signs box21891_5_gram24_run0 0 0 2 4 (-95150211029376) false = box21891_5_gram24_left := by decide +kernel

private def box21891_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram24_run0 0 0 2 4 (-95150211029376) true).map Grid.toRows)
private def box21891_5_gram24_right : Option (Grid 12) := box21891_5_gram24_rightRows.map Grid.ofRows
private theorem box21891_5_gram24_right_eq : splitChild? row21891Orientation.signs box21891_5_gram24_run0 0 0 2 4 (-95150211029376) true = box21891_5_gram24_right := by decide +kernel

private def box21891_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram24_left.bind (run row21891Orientation.signs 32 0x86bab6a9a9b8a674a762987186716190a960a8609760916098baa8b971a4a67486939083a76297819871a96098baa8b971a4a6749163a253a7629762a7329871a051a821a3216190a96097609210a67497649163a753a253637261726072a7627642a342a1426142a04270424031a3214321a240))).map Grid.toRows)
private def box21891_5_gram25_run0 : Option (Grid 12) := box21891_5_gram25_run0Rows.map Grid.ofRows
private theorem box21891_5_gram25_run0_eq : (box21891_5_gram24_left.bind (run row21891Orientation.signs 32 0x86bab6a9a9b8a674a762987186716190a960a8609760916098baa8b971a4a67486939083a76297819871a96098baa8b971a4a6749163a253a7629762a7329871a051a821a3216190a96097609210a67497649163a753a253637261726072a7627642a342a1426142a04270424031a3214321a240)) = box21891_5_gram25_run0 := by decide +kernel

private def box21891_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram25_run0.bind (run row21891Orientation.signs 26 0x86bab6a9a9b8a674a762987186716190a960a8609760916098baa8b971a4a67486939083a76297819871a96098baa8b971a4a674))).map Grid.toRows)
private def box21891_5_gram25_run32 : Option (Grid 12) := box21891_5_gram25_run32Rows.map Grid.ofRows
private theorem box21891_5_gram25_run32_eq : (box21891_5_gram25_run0.bind (run row21891Orientation.signs 26 0x86bab6a9a9b8a674a762987186716190a960a8609760916098baa8b971a4a67486939083a76297819871a96098baa8b971a4a674)) = box21891_5_gram25_run32 := by decide +kernel

private theorem box21891_5_gram25_run : box21891_5_gram24_left.bind (run row21891Orientation.signs 58 0x86bab6a9a9b8a674a762987186716190a960a8609760916098baa8b971a4a67486939083a76297819871a96098baa8b971a4a6749163a253a7629762a7329871a051a821a3216190a96097609210a67497649163a753a253637261726072a7627642a342a1426142a04270424031a3214321a240) = box21891_5_gram25_run32 :=
  run_from_eq row21891Orientation.signs 32 26 0x86bab6a9a9b8a674a762987186716190a960a8609760916098baa8b971a4a67486939083a76297819871a96098baa8b971a4a6749163a253a7629762a7329871a051a821a3216190a96097609210a67497649163a753a253637261726072a7627642a342a1426142a04270424031a3214321a240 box21891_5_gram25_run0_eq (box21891_5_gram25_run32_eq)

def box21891_5_gram25 : Tree 12 := .close 58 0x86bab6a9a9b8a674a762987186716190a960a8609760916098baa8b971a4a67486939083a76297819871a96098baa8b971a4a6749163a253a7629762a7329871a051a821a3216190a96097609210a67497649163a753a253637261726072a7627642a342a1426142a04270424031a3214321a240
private theorem box21891_5_gram25_checked : box21891_5_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box21891_5_gram25_run (by decide +kernel)

private def box21891_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram24_right.bind (run row21891Orientation.signs 26 0x9871b6a99762a9409240a9609760946092609163a25363726172607297627642a34271426142a0427042a3415431403143219240))).map Grid.toRows)
private def box21891_5_gram26_run0 : Option (Grid 12) := box21891_5_gram26_run0Rows.map Grid.ofRows
private theorem box21891_5_gram26_run0_eq : (box21891_5_gram24_right.bind (run row21891Orientation.signs 26 0x9871b6a99762a9409240a9609760946092609163a25363726172607297627642a34271426142a0427042a3415431403143219240)) = box21891_5_gram26_run0 := by decide +kernel

private theorem box21891_5_gram26_run : box21891_5_gram24_right.bind (run row21891Orientation.signs 26 0x9871b6a99762a9409240a9609760946092609163a25363726172607297627642a34271426142a0427042a3415431403143219240) = box21891_5_gram26_run0 :=
  box21891_5_gram26_run0_eq

private def box21891_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram26_run0 0 0 1 2 (90669700794332) false).map Grid.toRows)
private def box21891_5_gram26_left : Option (Grid 12) := box21891_5_gram26_leftRows.map Grid.ofRows
private theorem box21891_5_gram26_left_eq : splitChild? row21891Orientation.signs box21891_5_gram26_run0 0 0 1 2 (90669700794332) false = box21891_5_gram26_left := by decide +kernel

private def box21891_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram26_run0 0 0 1 2 (90669700794332) true).map Grid.toRows)
private def box21891_5_gram26_right : Option (Grid 12) := box21891_5_gram26_rightRows.map Grid.ofRows
private theorem box21891_5_gram26_right_eq : splitChild? row21891Orientation.signs box21891_5_gram26_run0 0 0 1 2 (90669700794332) true = box21891_5_gram26_right := by decide +kernel

private def box21891_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram26_left.bind (run row21891Orientation.signs 32 0x976297819281987197619780924098baa8b9a9b89143a832813280329871827197619460a940a8b9a9b6a6747164a754a354a0549163a753a2536372a34273426142a73281324051a3418231542173215321432150213210))).map Grid.toRows)
private def box21891_5_gram27_run0 : Option (Grid 12) := box21891_5_gram27_run0Rows.map Grid.ofRows
private theorem box21891_5_gram27_run0_eq : (box21891_5_gram26_left.bind (run row21891Orientation.signs 32 0x976297819281987197619780924098baa8b9a9b89143a832813280329871827197619460a940a8b9a9b6a6747164a754a354a0549163a753a2536372a34273426142a73281324051a3418231542173215321432150213210)) = box21891_5_gram27_run0 := by decide +kernel

private def box21891_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram27_run0.bind (run row21891Orientation.signs 12 0x976297819281987197619780924098baa8b9a9b89143a832))).map Grid.toRows)
private def box21891_5_gram27_run32 : Option (Grid 12) := box21891_5_gram27_run32Rows.map Grid.ofRows
private theorem box21891_5_gram27_run32_eq : (box21891_5_gram27_run0.bind (run row21891Orientation.signs 12 0x976297819281987197619780924098baa8b9a9b89143a832)) = box21891_5_gram27_run32 := by decide +kernel

private theorem box21891_5_gram27_run : box21891_5_gram26_left.bind (run row21891Orientation.signs 44 0x976297819281987197619780924098baa8b9a9b89143a832813280329871827197619460a940a8b9a9b6a6747164a754a354a0549163a753a2536372a34273426142a73281324051a3418231542173215321432150213210) = box21891_5_gram27_run32 :=
  run_from_eq row21891Orientation.signs 32 12 0x976297819281987197619780924098baa8b9a9b89143a832813280329871827197619460a940a8b9a9b6a6747164a754a354a0549163a753a2536372a34273426142a73281324051a3418231542173215321432150213210 box21891_5_gram27_run0_eq (box21891_5_gram27_run32_eq)

def box21891_5_gram27 : Tree 12 := .close 44 0x976297819281987197619780924098baa8b9a9b89143a832813280329871827197619460a940a8b9a9b6a6747164a754a354a0549163a753a2536372a34273426142a73281324051a3418231542173215321432150213210
private theorem box21891_5_gram27_checked : box21891_5_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box21891_5_gram27_run (by decide +kernel)

private def box21891_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram26_right.bind (run row21891Orientation.signs 32 0x90baa0b9a9b8b0a6b086b0658693b583b0839083b3a2987186719761a051a860a94098baa8b9b6a9a9b6b2a6a6747164a754a154a25391438672637260726542a3427342a1426142a832a7328532813270328271a251a051a341823140315421732153214321502121303210))).map Grid.toRows)
private def box21891_5_gram28_run0 : Option (Grid 12) := box21891_5_gram28_run0Rows.map Grid.ofRows
private theorem box21891_5_gram28_run0_eq : (box21891_5_gram26_right.bind (run row21891Orientation.signs 32 0x90baa0b9a9b8b0a6b086b0658693b583b0839083b3a2987186719761a051a860a94098baa8b9b6a9a9b6b2a6a6747164a754a154a25391438672637260726542a3427342a1426142a832a7328532813270328271a251a051a341823140315421732153214321502121303210)) = box21891_5_gram28_run0 := by decide +kernel

private def box21891_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram28_run0.bind (run row21891Orientation.signs 22 0x90baa0b9a9b8b0a6b086b0658693b583b0839083b3a2987186719761a051a860a94098baa8b9b6a9a9b6b2a6))).map Grid.toRows)
private def box21891_5_gram28_run32 : Option (Grid 12) := box21891_5_gram28_run32Rows.map Grid.ofRows
private theorem box21891_5_gram28_run32_eq : (box21891_5_gram28_run0.bind (run row21891Orientation.signs 22 0x90baa0b9a9b8b0a6b086b0658693b583b0839083b3a2987186719761a051a860a94098baa8b9b6a9a9b6b2a6)) = box21891_5_gram28_run32 := by decide +kernel

private theorem box21891_5_gram28_run : box21891_5_gram26_right.bind (run row21891Orientation.signs 54 0x90baa0b9a9b8b0a6b086b0658693b583b0839083b3a2987186719761a051a860a94098baa8b9b6a9a9b6b2a6a6747164a754a154a25391438672637260726542a3427342a1426142a832a7328532813270328271a251a051a341823140315421732153214321502121303210) = box21891_5_gram28_run32 :=
  run_from_eq row21891Orientation.signs 32 22 0x90baa0b9a9b8b0a6b086b0658693b583b0839083b3a2987186719761a051a860a94098baa8b9b6a9a9b6b2a6a6747164a754a154a25391438672637260726542a3427342a1426142a832a7328532813270328271a251a051a341823140315421732153214321502121303210 box21891_5_gram28_run0_eq (box21891_5_gram28_run32_eq)

def box21891_5_gram28 : Tree 12 := .close 54 0x90baa0b9a9b8b0a6b086b0658693b583b0839083b3a2987186719761a051a860a94098baa8b9b6a9a9b6b2a6a6747164a754a154a25391438672637260726542a3427342a1426142a832a7328532813270328271a251a051a341823140315421732153214321502121303210
private theorem box21891_5_gram28_checked : box21891_5_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box21891_5_gram28_run (by decide +kernel)

def box21891_5_gram26 : Tree 12 := .split 26 0x9871b6a99762a9409240a9609760946092609163a25363726172607297627642a34271426142a0427042a3415431403143219240 1 2 (90669700794332) box21891_5_gram27 box21891_5_gram28
private theorem box21891_5_gram26_checked : box21891_5_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box21891_5_gram26_run box21891_5_gram26_left_eq box21891_5_gram26_right_eq box21891_5_gram27_checked box21891_5_gram28_checked

def box21891_5_gram24 : Tree 12 := .split 4 0x9460a0514372a142 2 4 (-95150211029376) box21891_5_gram25 box21891_5_gram26
private theorem box21891_5_gram24_checked : box21891_5_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box21891_5_gram24_run box21891_5_gram24_left_eq box21891_5_gram24_right_eq box21891_5_gram25_checked box21891_5_gram26_checked

private def box21891_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram23_right.bind (run row21891Orientation.signs 2 0x54314321))).map Grid.toRows)
private def box21891_5_gram29_run0 : Option (Grid 12) := box21891_5_gram29_run0Rows.map Grid.ofRows
private theorem box21891_5_gram29_run0_eq : (box21891_5_gram23_right.bind (run row21891Orientation.signs 2 0x54314321)) = box21891_5_gram29_run0 := by decide +kernel

private theorem box21891_5_gram29_run : box21891_5_gram23_right.bind (run row21891Orientation.signs 2 0x54314321) = box21891_5_gram29_run0 :=
  box21891_5_gram29_run0_eq

private def box21891_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram29_run0 0 0 2 4 (-73388309088894) false).map Grid.toRows)
private def box21891_5_gram29_left : Option (Grid 12) := box21891_5_gram29_leftRows.map Grid.ofRows
private theorem box21891_5_gram29_left_eq : splitChild? row21891Orientation.signs box21891_5_gram29_run0 0 0 2 4 (-73388309088894) false = box21891_5_gram29_left := by decide +kernel

private def box21891_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram29_run0 0 0 2 4 (-73388309088894) true).map Grid.toRows)
private def box21891_5_gram29_right : Option (Grid 12) := box21891_5_gram29_rightRows.map Grid.ofRows
private theorem box21891_5_gram29_right_eq : splitChild? row21891Orientation.signs box21891_5_gram29_run0 0 0 2 4 (-73388309088894) true = box21891_5_gram29_right := by decide +kernel

private def box21891_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram29_left.bind (run row21891Orientation.signs 11 0x9762924094606172607276427142a042704240515421))).map Grid.toRows)
private def box21891_5_gram30_run0 : Option (Grid 12) := box21891_5_gram30_run0Rows.map Grid.ofRows
private theorem box21891_5_gram30_run0_eq : (box21891_5_gram29_left.bind (run row21891Orientation.signs 11 0x9762924094606172607276427142a042704240515421)) = box21891_5_gram30_run0 := by decide +kernel

private theorem box21891_5_gram30_run : box21891_5_gram29_left.bind (run row21891Orientation.signs 11 0x9762924094606172607276427142a042704240515421) = box21891_5_gram30_run0 :=
  box21891_5_gram30_run0_eq

private def box21891_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram30_run0 0 0 1 2 (90669700794332) false).map Grid.toRows)
private def box21891_5_gram30_left : Option (Grid 12) := box21891_5_gram30_leftRows.map Grid.ofRows
private theorem box21891_5_gram30_left_eq : splitChild? row21891Orientation.signs box21891_5_gram30_run0 0 0 1 2 (90669700794332) false = box21891_5_gram30_left := by decide +kernel

private def box21891_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram30_run0 0 0 1 2 (90669700794332) true).map Grid.toRows)
private def box21891_5_gram30_right : Option (Grid 12) := box21891_5_gram30_rightRows.map Grid.ofRows
private theorem box21891_5_gram30_right_eq : splitChild? row21891Orientation.signs box21891_5_gram30_run0 0 0 1 2 (90669700794332) true = box21891_5_gram30_right := by decide +kernel

private def box21891_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram30_left.bind (run row21891Orientation.signs 32 0x40a9a9b890839871a82198baa8b9914397628132803298718271a8219460a940a24092407164a154a05492439143904361428271a05140515421432150213210))).map Grid.toRows)
private def box21891_5_gram31_run0 : Option (Grid 12) := box21891_5_gram31_run0Rows.map Grid.ofRows
private theorem box21891_5_gram31_run0_eq : (box21891_5_gram30_left.bind (run row21891Orientation.signs 32 0x40a9a9b890839871a82198baa8b9914397628132803298718271a8219460a940a24092407164a154a05492439143904361428271a05140515421432150213210)) = box21891_5_gram31_run0 := by decide +kernel

private theorem box21891_5_gram31_run : box21891_5_gram30_left.bind (run row21891Orientation.signs 32 0x40a9a9b890839871a82198baa8b9914397628132803298718271a8219460a940a24092407164a154a05492439143904361428271a05140515421432150213210) = box21891_5_gram31_run0 :=
  box21891_5_gram31_run0_eq

def box21891_5_gram31 : Tree 12 := .close 32 0x40a9a9b890839871a82198baa8b9914397628132803298718271a8219460a940a24092407164a154a05492439143904361428271a05140515421432150213210
private theorem box21891_5_gram31_checked : box21891_5_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box21891_5_gram31_run (by decide +kernel)

private def box21891_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram30_right.bind (run row21891Orientation.signs 25 0x98baa8b9a9b898719761a821a940a154a054a2539143a342714261428132a0514051a3418231542153214321502121303210))).map Grid.toRows)
private def box21891_5_gram32_run0 : Option (Grid 12) := box21891_5_gram32_run0Rows.map Grid.ofRows
private theorem box21891_5_gram32_run0_eq : (box21891_5_gram30_right.bind (run row21891Orientation.signs 25 0x98baa8b9a9b898719761a821a940a154a054a2539143a342714261428132a0514051a3418231542153214321502121303210)) = box21891_5_gram32_run0 := by decide +kernel

private theorem box21891_5_gram32_run : box21891_5_gram30_right.bind (run row21891Orientation.signs 25 0x98baa8b9a9b898719761a821a940a154a054a2539143a342714261428132a0514051a3418231542153214321502121303210) = box21891_5_gram32_run0 :=
  box21891_5_gram32_run0_eq

def box21891_5_gram32 : Tree 12 := .close 25 0x98baa8b9a9b898719761a821a940a154a054a2539143a342714261428132a0514051a3418231542153214321502121303210
private theorem box21891_5_gram32_checked : box21891_5_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box21891_5_gram32_run (by decide +kernel)

def box21891_5_gram30 : Tree 12 := .split 11 0x9762924094606172607276427142a042704240515421 1 2 (90669700794332) box21891_5_gram31 box21891_5_gram32
private theorem box21891_5_gram30_checked : box21891_5_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box21891_5_gram30_run box21891_5_gram30_left_eq box21891_5_gram30_right_eq box21891_5_gram31_checked box21891_5_gram32_checked

private def box21891_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram29_right.bind (run row21891Orientation.signs 25 0xa851813285718271a860a9409762946092407164924390436142a0519460a1548672617260727642a0427042405154214321))).map Grid.toRows)
private def box21891_5_gram33_run0 : Option (Grid 12) := box21891_5_gram33_run0Rows.map Grid.ofRows
private theorem box21891_5_gram33_run0_eq : (box21891_5_gram29_right.bind (run row21891Orientation.signs 25 0xa851813285718271a860a9409762946092407164924390436142a0519460a1548672617260727642a0427042405154214321)) = box21891_5_gram33_run0 := by decide +kernel

private theorem box21891_5_gram33_run : box21891_5_gram29_right.bind (run row21891Orientation.signs 25 0xa851813285718271a860a9409762946092407164924390436142a0519460a1548672617260727642a0427042405154214321) = box21891_5_gram33_run0 :=
  box21891_5_gram33_run0_eq

private def box21891_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram33_run0 0 0 1 2 (90669700794332) false).map Grid.toRows)
private def box21891_5_gram33_left : Option (Grid 12) := box21891_5_gram33_leftRows.map Grid.ofRows
private theorem box21891_5_gram33_left_eq : splitChild? row21891Orientation.signs box21891_5_gram33_run0 0 0 1 2 (90669700794332) false = box21891_5_gram33_left := by decide +kernel

private def box21891_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_5_gram33_run0 0 0 1 2 (90669700794332) true).map Grid.toRows)
private def box21891_5_gram33_right : Option (Grid 12) := box21891_5_gram33_rightRows.map Grid.ofRows
private theorem box21891_5_gram33_right_eq : splitChild? row21891Orientation.signs box21891_5_gram33_run0 0 0 1 2 (90669700794332) true = box21891_5_gram33_right := by decide +kernel

private def box21891_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram33_left.bind (run row21891Orientation.signs 32 0x918791868674849381939183914397628490924098baa8b9a9b880329871a8219460a940a24098ba7164a854a154a05492439143904361428532843281328271405154215321432150213210))).map Grid.toRows)
private def box21891_5_gram34_run0 : Option (Grid 12) := box21891_5_gram34_run0Rows.map Grid.ofRows
private theorem box21891_5_gram34_run0_eq : (box21891_5_gram33_left.bind (run row21891Orientation.signs 32 0x918791868674849381939183914397628490924098baa8b9a9b880329871a8219460a940a24098ba7164a854a154a05492439143904361428532843281328271405154215321432150213210)) = box21891_5_gram34_run0 := by decide +kernel

private def box21891_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram34_run0.bind (run row21891Orientation.signs 6 0x918791868674849381939183))).map Grid.toRows)
private def box21891_5_gram34_run32 : Option (Grid 12) := box21891_5_gram34_run32Rows.map Grid.ofRows
private theorem box21891_5_gram34_run32_eq : (box21891_5_gram34_run0.bind (run row21891Orientation.signs 6 0x918791868674849381939183)) = box21891_5_gram34_run32 := by decide +kernel

private theorem box21891_5_gram34_run : box21891_5_gram33_left.bind (run row21891Orientation.signs 38 0x918791868674849381939183914397628490924098baa8b9a9b880329871a8219460a940a24098ba7164a854a154a05492439143904361428532843281328271405154215321432150213210) = box21891_5_gram34_run32 :=
  run_from_eq row21891Orientation.signs 32 6 0x918791868674849381939183914397628490924098baa8b9a9b880329871a8219460a940a24098ba7164a854a154a05492439143904361428532843281328271405154215321432150213210 box21891_5_gram34_run0_eq (box21891_5_gram34_run32_eq)

def box21891_5_gram34 : Tree 12 := .close 38 0x918791868674849381939183914397628490924098baa8b9a9b880329871a8219460a940a24098ba7164a854a154a05492439143904361428532843281328271405154215321432150213210
private theorem box21891_5_gram34_checked : box21891_5_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box21891_5_gram34_run (by decide +kernel)

private def box21891_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram33_right.bind (run row21891Orientation.signs 27 0x98baa8b9a9b89871a821a940a2402130321098baa854a154a05491439043a14271428432813240518231852154214321502121303210))).map Grid.toRows)
private def box21891_5_gram35_run0 : Option (Grid 12) := box21891_5_gram35_run0Rows.map Grid.ofRows
private theorem box21891_5_gram35_run0_eq : (box21891_5_gram33_right.bind (run row21891Orientation.signs 27 0x98baa8b9a9b89871a821a940a2402130321098baa854a154a05491439043a14271428432813240518231852154214321502121303210)) = box21891_5_gram35_run0 := by decide +kernel

private theorem box21891_5_gram35_run : box21891_5_gram33_right.bind (run row21891Orientation.signs 27 0x98baa8b9a9b89871a821a940a2402130321098baa854a154a05491439043a14271428432813240518231852154214321502121303210) = box21891_5_gram35_run0 :=
  box21891_5_gram35_run0_eq

def box21891_5_gram35 : Tree 12 := .close 27 0x98baa8b9a9b89871a821a940a2402130321098baa854a154a05491439043a14271428432813240518231852154214321502121303210
private theorem box21891_5_gram35_checked : box21891_5_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box21891_5_gram35_run (by decide +kernel)

def box21891_5_gram33 : Tree 12 := .split 25 0xa851813285718271a860a9409762946092407164924390436142a0519460a1548672617260727642a0427042405154214321 1 2 (90669700794332) box21891_5_gram34 box21891_5_gram35
private theorem box21891_5_gram33_checked : box21891_5_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box21891_5_gram33_run box21891_5_gram33_left_eq box21891_5_gram33_right_eq box21891_5_gram34_checked box21891_5_gram35_checked

def box21891_5_gram29 : Tree 12 := .split 2 0x54314321 2 4 (-73388309088894) box21891_5_gram30 box21891_5_gram33
private theorem box21891_5_gram29_checked : box21891_5_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box21891_5_gram29_run box21891_5_gram29_left_eq box21891_5_gram29_right_eq box21891_5_gram30_checked box21891_5_gram33_checked

def box21891_5_gram23 : Tree 12 := .split 25 0x2130321075328132803270328271823173215321502121303210813282712130321021303210a34121303210a14221303210 2 4 (-84269260059135) box21891_5_gram24 box21891_5_gram29
private theorem box21891_5_gram23_checked : box21891_5_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_5_gram23_run box21891_5_gram23_left_eq box21891_5_gram23_right_eq box21891_5_gram24_checked box21891_5_gram29_checked

def box21891_5_gram11 : Tree 12 := .split 0 0x0 1 2 (80448472648799) box21891_5_gram12 box21891_5_gram23
private theorem box21891_5_gram11_checked : box21891_5_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_5_gram11_run box21891_5_gram11_left_eq box21891_5_gram11_right_eq box21891_5_gram12_checked box21891_5_gram23_checked

private def box21891_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_5_gram10_right.bind (run row21891Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21891_5_gram36_run0 : Option (Grid 12) := box21891_5_gram36_run0Rows.map Grid.ofRows
private theorem box21891_5_gram36_run0_eq : (box21891_5_gram10_right.bind (run row21891Orientation.signs 3 0x764242767642)) = box21891_5_gram36_run0 := by decide +kernel

private theorem box21891_5_gram36_run : box21891_5_gram10_right.bind (run row21891Orientation.signs 3 0x764242767642) = box21891_5_gram36_run0 :=
  box21891_5_gram36_run0_eq

def box21891_5_gram36 : Tree 12 := .close 3 0x764242767642
private theorem box21891_5_gram36_checked : box21891_5_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box21891_5_gram36_run (by decide +kernel)

def box21891_5_gram10 : Tree 12 := .split 0 0x0 2 4 (-62507358118652) box21891_5_gram11 box21891_5_gram36
theorem box21891_5_gram10_checked : box21891_5_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_5_gram10_run box21891_5_gram10_left_eq box21891_5_gram10_right_eq box21891_5_gram11_checked box21891_5_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
