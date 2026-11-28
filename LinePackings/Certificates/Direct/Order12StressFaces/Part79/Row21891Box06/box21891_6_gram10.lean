module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box06.Bounds

/-! # Gram checks for row 21891 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram0_right.bind (run row21891Orientation.signs 3 0x215332102153))).map Grid.toRows)
private def box21891_6_gram10_run0 : Option (Grid 12) := box21891_6_gram10_run0Rows.map Grid.ofRows
private theorem box21891_6_gram10_run0_eq : (box21891_6_gram0_right.bind (run row21891Orientation.signs 3 0x215332102153)) = box21891_6_gram10_run0 := by decide +kernel

private theorem box21891_6_gram10_run : box21891_6_gram0_right.bind (run row21891Orientation.signs 3 0x215332102153) = box21891_6_gram10_run0 :=
  box21891_6_gram10_run0_eq

private def box21891_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram10_run0 0 0 2 4 (-63148652187909) false).map Grid.toRows)
private def box21891_6_gram10_left : Option (Grid 12) := box21891_6_gram10_leftRows.map Grid.ofRows
private theorem box21891_6_gram10_left_eq : splitChild? row21891Orientation.signs box21891_6_gram10_run0 0 0 2 4 (-63148652187909) false = box21891_6_gram10_left := by decide +kernel

private def box21891_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram10_run0 0 0 2 4 (-63148652187909) true).map Grid.toRows)
private def box21891_6_gram10_right : Option (Grid 12) := box21891_6_gram10_rightRows.map Grid.ofRows
private theorem box21891_6_gram10_right_eq : splitChild? row21891Orientation.signs box21891_6_gram10_run0 0 0 2 4 (-63148652187909) true = box21891_6_gram10_right := by decide +kernel

private theorem box21891_6_gram11_run : box21891_6_gram10_left.bind (run row21891Orientation.signs 0 0x0) = box21891_6_gram10_left :=
  run_from_zero row21891Orientation.signs 0 box21891_6_gram10_left

private def box21891_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram10_left 0 0 1 2 (81234017000083) false).map Grid.toRows)
private def box21891_6_gram11_left : Option (Grid 12) := box21891_6_gram11_leftRows.map Grid.ofRows
private theorem box21891_6_gram11_left_eq : splitChild? row21891Orientation.signs box21891_6_gram10_left 0 0 1 2 (81234017000083) false = box21891_6_gram11_left := by decide +kernel

private def box21891_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram10_left 0 0 1 2 (81234017000083) true).map Grid.toRows)
private def box21891_6_gram11_right : Option (Grid 12) := box21891_6_gram11_rightRows.map Grid.ofRows
private theorem box21891_6_gram11_right_eq : splitChild? row21891Orientation.signs box21891_6_gram10_left 0 0 1 2 (81234017000083) true = box21891_6_gram11_right := by decide +kernel

private def box21891_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram11_left.bind (run row21891Orientation.signs 19 0x7051a3414321321021534372a142532132102153532132102153532132102153325153215021))).map Grid.toRows)
private def box21891_6_gram12_run0 : Option (Grid 12) := box21891_6_gram12_run0Rows.map Grid.ofRows
private theorem box21891_6_gram12_run0_eq : (box21891_6_gram11_left.bind (run row21891Orientation.signs 19 0x7051a3414321321021534372a142532132102153532132102153532132102153325153215021)) = box21891_6_gram12_run0 := by decide +kernel

private theorem box21891_6_gram12_run : box21891_6_gram11_left.bind (run row21891Orientation.signs 19 0x7051a3414321321021534372a142532132102153532132102153532132102153325153215021) = box21891_6_gram12_run0 :=
  box21891_6_gram12_run0_eq

private def box21891_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram12_run0 0 0 2 4 (-84690924238874) false).map Grid.toRows)
private def box21891_6_gram12_left : Option (Grid 12) := box21891_6_gram12_leftRows.map Grid.ofRows
private theorem box21891_6_gram12_left_eq : splitChild? row21891Orientation.signs box21891_6_gram12_run0 0 0 2 4 (-84690924238874) false = box21891_6_gram12_left := by decide +kernel

private def box21891_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram12_run0 0 0 2 4 (-84690924238874) true).map Grid.toRows)
private def box21891_6_gram12_right : Option (Grid 12) := box21891_6_gram12_rightRows.map Grid.ofRows
private theorem box21891_6_gram12_right_eq : splitChild? row21891Orientation.signs box21891_6_gram12_run0 0 0 2 4 (-84690924238874) true = box21891_6_gram12_right := by decide +kernel

private def box21891_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram12_left.bind (run row21891Orientation.signs 4 0x6072764270425432))).map Grid.toRows)
private def box21891_6_gram13_run0 : Option (Grid 12) := box21891_6_gram13_run0Rows.map Grid.ofRows
private theorem box21891_6_gram13_run0_eq : (box21891_6_gram12_left.bind (run row21891Orientation.signs 4 0x6072764270425432)) = box21891_6_gram13_run0 := by decide +kernel

private theorem box21891_6_gram13_run : box21891_6_gram12_left.bind (run row21891Orientation.signs 4 0x6072764270425432) = box21891_6_gram13_run0 :=
  box21891_6_gram13_run0_eq

private def box21891_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram13_run0 0 0 1 2 (65765476617126) false).map Grid.toRows)
private def box21891_6_gram13_left : Option (Grid 12) := box21891_6_gram13_leftRows.map Grid.ofRows
private theorem box21891_6_gram13_left_eq : splitChild? row21891Orientation.signs box21891_6_gram13_run0 0 0 1 2 (65765476617126) false = box21891_6_gram13_left := by decide +kernel

private def box21891_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram13_run0 0 0 1 2 (65765476617126) true).map Grid.toRows)
private def box21891_6_gram13_right : Option (Grid 12) := box21891_6_gram13_rightRows.map Grid.ofRows
private theorem box21891_6_gram13_right_eq : splitChild? row21891Orientation.signs box21891_6_gram13_run0 0 0 1 2 (65765476617126) true = box21891_6_gram13_right := by decide +kernel

private def box21891_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram13_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_6_gram14_run0 : Option (Grid 12) := box21891_6_gram14_run0Rows.map Grid.ofRows
private theorem box21891_6_gram14_run0_eq : (box21891_6_gram13_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_6_gram14_run0 := by decide +kernel

private theorem box21891_6_gram14_run : box21891_6_gram13_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_6_gram14_run0 :=
  box21891_6_gram14_run0_eq

def box21891_6_gram14 : Tree 12 := .close 2 0x31203251
private theorem box21891_6_gram14_checked : box21891_6_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram14_run (by decide +kernel)

private def box21891_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram13_right.bind (run row21891Orientation.signs 9 0x6172a05173219460a1425321502140213210))).map Grid.toRows)
private def box21891_6_gram15_run0 : Option (Grid 12) := box21891_6_gram15_run0Rows.map Grid.ofRows
private theorem box21891_6_gram15_run0_eq : (box21891_6_gram13_right.bind (run row21891Orientation.signs 9 0x6172a05173219460a1425321502140213210)) = box21891_6_gram15_run0 := by decide +kernel

private theorem box21891_6_gram15_run : box21891_6_gram13_right.bind (run row21891Orientation.signs 9 0x6172a05173219460a1425321502140213210) = box21891_6_gram15_run0 :=
  box21891_6_gram15_run0_eq

private def box21891_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram15_run0 0 0 2 4 (-95462060264357) false).map Grid.toRows)
private def box21891_6_gram15_left : Option (Grid 12) := box21891_6_gram15_leftRows.map Grid.ofRows
private theorem box21891_6_gram15_left_eq : splitChild? row21891Orientation.signs box21891_6_gram15_run0 0 0 2 4 (-95462060264357) false = box21891_6_gram15_left := by decide +kernel

private def box21891_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram15_run0 0 0 2 4 (-95462060264357) true).map Grid.toRows)
private def box21891_6_gram15_right : Option (Grid 12) := box21891_6_gram15_rightRows.map Grid.ofRows
private theorem box21891_6_gram15_right_eq : splitChild? row21891Orientation.signs box21891_6_gram15_run0 0 0 2 4 (-95462060264357) true = box21891_6_gram15_right := by decide +kernel

private def box21891_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram15_left.bind (run row21891Orientation.signs 32 0x976297819281987182719760926098baa8b9a9b8908381328032978198718271a821a94098baa8b9a2539143a8328132978198718271a051a321a96097609460a64071649163a25363726172607297627642a3427342a14271426142a0427042a341432140219240))).map Grid.toRows)
private def box21891_6_gram16_run0 : Option (Grid 12) := box21891_6_gram16_run0Rows.map Grid.ofRows
private theorem box21891_6_gram16_run0_eq : (box21891_6_gram15_left.bind (run row21891Orientation.signs 32 0x976297819281987182719760926098baa8b9a9b8908381328032978198718271a821a94098baa8b9a2539143a8328132978198718271a051a321a96097609460a64071649163a25363726172607297627642a3427342a14271426142a0427042a341432140219240)) = box21891_6_gram16_run0 := by decide +kernel

private def box21891_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram16_run0.bind (run row21891Orientation.signs 20 0x976297819281987182719760926098baa8b9a9b8908381328032978198718271a821a94098baa8b9))).map Grid.toRows)
private def box21891_6_gram16_run32 : Option (Grid 12) := box21891_6_gram16_run32Rows.map Grid.ofRows
private theorem box21891_6_gram16_run32_eq : (box21891_6_gram16_run0.bind (run row21891Orientation.signs 20 0x976297819281987182719760926098baa8b9a9b8908381328032978198718271a821a94098baa8b9)) = box21891_6_gram16_run32 := by decide +kernel

private theorem box21891_6_gram16_run : box21891_6_gram15_left.bind (run row21891Orientation.signs 52 0x976297819281987182719760926098baa8b9a9b8908381328032978198718271a821a94098baa8b9a2539143a8328132978198718271a051a321a96097609460a64071649163a25363726172607297627642a3427342a14271426142a0427042a341432140219240) = box21891_6_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 20 0x976297819281987182719760926098baa8b9a9b8908381328032978198718271a821a94098baa8b9a2539143a8328132978198718271a051a321a96097609460a64071649163a25363726172607297627642a3427342a14271426142a0427042a341432140219240 box21891_6_gram16_run0_eq (box21891_6_gram16_run32_eq)

def box21891_6_gram16 : Tree 12 := .close 52 0x976297819281987182719760926098baa8b9a9b8908381328032978198718271a821a94098baa8b9a2539143a8328132978198718271a051a321a96097609460a64071649163a25363726172607297627642a3427342a14271426142a0427042a341432140219240
private theorem box21891_6_gram16_checked : box21891_6_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram16_run (by decide +kernel)

private def box21891_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram15_right.bind (run row21891Orientation.signs 32 0xa152a142a281a8b9a9b8a186a85486938493a253a38285328432813298718671827198baa8b986939762a832813298718271a940a640a240924091436372976281328271a051a960946092607164a354a1549243904360727642a3426142a0427042405154214321))).map Grid.toRows)
private def box21891_6_gram17_run0 : Option (Grid 12) := box21891_6_gram17_run0Rows.map Grid.ofRows
private theorem box21891_6_gram17_run0_eq : (box21891_6_gram15_right.bind (run row21891Orientation.signs 32 0xa152a142a281a8b9a9b8a186a85486938493a253a38285328432813298718671827198baa8b986939762a832813298718271a940a640a240924091436372976281328271a051a960946092607164a354a1549243904360727642a3426142a0427042405154214321)) = box21891_6_gram17_run0 := by decide +kernel

private def box21891_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram17_run0.bind (run row21891Orientation.signs 20 0xa152a142a281a8b9a9b8a186a85486938493a253a38285328432813298718671827198baa8b98693))).map Grid.toRows)
private def box21891_6_gram17_run32 : Option (Grid 12) := box21891_6_gram17_run32Rows.map Grid.ofRows
private theorem box21891_6_gram17_run32_eq : (box21891_6_gram17_run0.bind (run row21891Orientation.signs 20 0xa152a142a281a8b9a9b8a186a85486938493a253a38285328432813298718671827198baa8b98693)) = box21891_6_gram17_run32 := by decide +kernel

private theorem box21891_6_gram17_run : box21891_6_gram15_right.bind (run row21891Orientation.signs 52 0xa152a142a281a8b9a9b8a186a85486938493a253a38285328432813298718671827198baa8b986939762a832813298718271a940a640a240924091436372976281328271a051a960946092607164a354a1549243904360727642a3426142a0427042405154214321) = box21891_6_gram17_run32 :=
  run_from_eq row21891Orientation.signs 32 20 0xa152a142a281a8b9a9b8a186a85486938493a253a38285328432813298718671827198baa8b986939762a832813298718271a940a640a240924091436372976281328271a051a960946092607164a354a1549243904360727642a3426142a0427042405154214321 box21891_6_gram17_run0_eq (box21891_6_gram17_run32_eq)

def box21891_6_gram17 : Tree 12 := .close 52 0xa152a142a281a8b9a9b8a186a85486938493a253a38285328432813298718671827198baa8b986939762a832813298718271a940a640a240924091436372976281328271a051a960946092607164a354a1549243904360727642a3426142a0427042405154214321
private theorem box21891_6_gram17_checked : box21891_6_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box21891_6_gram17_run (by decide +kernel)

def box21891_6_gram15 : Tree 12 := .split 9 0x6172a05173219460a1425321502140213210 2 4 (-95462060264357) box21891_6_gram16 box21891_6_gram17
private theorem box21891_6_gram15_checked : box21891_6_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram15_run box21891_6_gram15_left_eq box21891_6_gram15_right_eq box21891_6_gram16_checked box21891_6_gram17_checked

def box21891_6_gram13 : Tree 12 := .split 4 0x6072764270425432 1 2 (65765476617126) box21891_6_gram14 box21891_6_gram15
private theorem box21891_6_gram13_checked : box21891_6_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_6_gram13_run box21891_6_gram13_left_eq box21891_6_gram13_right_eq box21891_6_gram14_checked box21891_6_gram15_checked

private def box21891_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram12_right.bind (run row21891Orientation.signs 5 0x61726072764270425432))).map Grid.toRows)
private def box21891_6_gram18_run0 : Option (Grid 12) := box21891_6_gram18_run0Rows.map Grid.ofRows
private theorem box21891_6_gram18_run0_eq : (box21891_6_gram12_right.bind (run row21891Orientation.signs 5 0x61726072764270425432)) = box21891_6_gram18_run0 := by decide +kernel

private theorem box21891_6_gram18_run : box21891_6_gram12_right.bind (run row21891Orientation.signs 5 0x61726072764270425432) = box21891_6_gram18_run0 :=
  box21891_6_gram18_run0_eq

private def box21891_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram18_run0 0 0 1 2 (65765476617126) false).map Grid.toRows)
private def box21891_6_gram18_left : Option (Grid 12) := box21891_6_gram18_leftRows.map Grid.ofRows
private theorem box21891_6_gram18_left_eq : splitChild? row21891Orientation.signs box21891_6_gram18_run0 0 0 1 2 (65765476617126) false = box21891_6_gram18_left := by decide +kernel

private def box21891_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram18_run0 0 0 1 2 (65765476617126) true).map Grid.toRows)
private def box21891_6_gram18_right : Option (Grid 12) := box21891_6_gram18_rightRows.map Grid.ofRows
private theorem box21891_6_gram18_right_eq : splitChild? row21891Orientation.signs box21891_6_gram18_run0 0 0 1 2 (65765476617126) true = box21891_6_gram18_right := by decide +kernel

private def box21891_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram18_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_6_gram19_run0 : Option (Grid 12) := box21891_6_gram19_run0Rows.map Grid.ofRows
private theorem box21891_6_gram19_run0_eq : (box21891_6_gram18_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_6_gram19_run0 := by decide +kernel

private theorem box21891_6_gram19_run : box21891_6_gram18_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_6_gram19_run0 :=
  box21891_6_gram19_run0_eq

def box21891_6_gram19 : Tree 12 := .close 2 0x31203251
private theorem box21891_6_gram19_checked : box21891_6_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram19_run (by decide +kernel)

private def box21891_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram18_right.bind (run row21891Orientation.signs 15 0x94609243904394609043946090439460a051405154215321432150213210))).map Grid.toRows)
private def box21891_6_gram20_run0 : Option (Grid 12) := box21891_6_gram20_run0Rows.map Grid.ofRows
private theorem box21891_6_gram20_run0_eq : (box21891_6_gram18_right.bind (run row21891Orientation.signs 15 0x94609243904394609043946090439460a051405154215321432150213210)) = box21891_6_gram20_run0 := by decide +kernel

private theorem box21891_6_gram20_run : box21891_6_gram18_right.bind (run row21891Orientation.signs 15 0x94609243904394609043946090439460a051405154215321432150213210) = box21891_6_gram20_run0 :=
  box21891_6_gram20_run0_eq

private def box21891_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram20_run0 0 0 2 4 (-73919788213392) false).map Grid.toRows)
private def box21891_6_gram20_left : Option (Grid 12) := box21891_6_gram20_leftRows.map Grid.ofRows
private theorem box21891_6_gram20_left_eq : splitChild? row21891Orientation.signs box21891_6_gram20_run0 0 0 2 4 (-73919788213392) false = box21891_6_gram20_left := by decide +kernel

private def box21891_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram20_run0 0 0 2 4 (-73919788213392) true).map Grid.toRows)
private def box21891_6_gram20_right : Option (Grid 12) := box21891_6_gram20_rightRows.map Grid.ofRows
private theorem box21891_6_gram20_right_eq : splitChild? row21891Orientation.signs box21891_6_gram20_run0 0 0 2 4 (-73919788213392) true = box21891_6_gram20_right := by decide +kernel

private def box21891_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram20_left.bind (run row21891Orientation.signs 32 0xa18585a4a854a15454a3a382a8b9a9b89871a94098baa8b9a8548493976298719460a940924098baa8b9914390439762a83285328432987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240))).map Grid.toRows)
private def box21891_6_gram21_run0 : Option (Grid 12) := box21891_6_gram21_run0Rows.map Grid.ofRows
private theorem box21891_6_gram21_run0_eq : (box21891_6_gram20_left.bind (run row21891Orientation.signs 32 0xa18585a4a854a15454a3a382a8b9a9b89871a94098baa8b9a8548493976298719460a940924098baa8b9914390439762a83285328432987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240)) = box21891_6_gram21_run0 := by decide +kernel

private def box21891_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram21_run0.bind (run row21891Orientation.signs 18 0xa18585a4a854a15454a3a382a8b9a9b89871a94098baa8b9a8548493976298719460a940))).map Grid.toRows)
private def box21891_6_gram21_run32 : Option (Grid 12) := box21891_6_gram21_run32Rows.map Grid.ofRows
private theorem box21891_6_gram21_run32_eq : (box21891_6_gram21_run0.bind (run row21891Orientation.signs 18 0xa18585a4a854a15454a3a382a8b9a9b89871a94098baa8b9a8548493976298719460a940)) = box21891_6_gram21_run32 := by decide +kernel

private theorem box21891_6_gram21_run : box21891_6_gram20_left.bind (run row21891Orientation.signs 50 0xa18585a4a854a15454a3a382a8b9a9b89871a94098baa8b9a8548493976298719460a940924098baa8b9914390439762a83285328432987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240) = box21891_6_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 18 0xa18585a4a854a15454a3a382a8b9a9b89871a94098baa8b9a8548493976298719460a940924098baa8b9914390439762a83285328432987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240 box21891_6_gram21_run0_eq (box21891_6_gram21_run32_eq)

def box21891_6_gram21 : Tree 12 := .close 50 0xa18585a4a854a15454a3a382a8b9a9b89871a94098baa8b9a8548493976298719460a940924098baa8b9914390439762a83285328432987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240
private theorem box21891_6_gram21_checked : box21891_6_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram21_run (by decide +kernel)

private def box21891_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram20_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a86586939871a94098baa8b9a6b9a865867484939143976298719460a940a640924098baa865a0658674924391439043976285328432827165419460a9407164a054924390436072764263426142a04270424051542143219240))).map Grid.toRows)
private def box21891_6_gram22_run0 : Option (Grid 12) := box21891_6_gram22_run0Rows.map Grid.ofRows
private theorem box21891_6_gram22_run0_eq : (box21891_6_gram20_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a86586939871a94098baa8b9a6b9a865867484939143976298719460a940a640924098baa865a0658674924391439043976285328432827165419460a9407164a054924390436072764263426142a04270424051542143219240)) = box21891_6_gram22_run0 := by decide +kernel

private def box21891_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram22_run0.bind (run row21891Orientation.signs 16 0x98baa8b9a9b8a86586939871a94098baa8b9a6b9a86586748493914397629871))).map Grid.toRows)
private def box21891_6_gram22_run32 : Option (Grid 12) := box21891_6_gram22_run32Rows.map Grid.ofRows
private theorem box21891_6_gram22_run32_eq : (box21891_6_gram22_run0.bind (run row21891Orientation.signs 16 0x98baa8b9a9b8a86586939871a94098baa8b9a6b9a86586748493914397629871)) = box21891_6_gram22_run32 := by decide +kernel

private theorem box21891_6_gram22_run : box21891_6_gram20_right.bind (run row21891Orientation.signs 48 0x98baa8b9a9b8a86586939871a94098baa8b9a6b9a865867484939143976298719460a940a640924098baa865a0658674924391439043976285328432827165419460a9407164a054924390436072764263426142a04270424051542143219240) = box21891_6_gram22_run32 :=
  run_from_eq row21891Orientation.signs 32 16 0x98baa8b9a9b8a86586939871a94098baa8b9a6b9a865867484939143976298719460a940a640924098baa865a0658674924391439043976285328432827165419460a9407164a054924390436072764263426142a04270424051542143219240 box21891_6_gram22_run0_eq (box21891_6_gram22_run32_eq)

def box21891_6_gram22 : Tree 12 := .close 48 0x98baa8b9a9b8a86586939871a94098baa8b9a6b9a865867484939143976298719460a940a640924098baa865a0658674924391439043976285328432827165419460a9407164a054924390436072764263426142a04270424051542143219240
private theorem box21891_6_gram22_checked : box21891_6_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box21891_6_gram22_run (by decide +kernel)

def box21891_6_gram20 : Tree 12 := .split 15 0x94609243904394609043946090439460a051405154215321432150213210 2 4 (-73919788213392) box21891_6_gram21 box21891_6_gram22
private theorem box21891_6_gram20_checked : box21891_6_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram20_run box21891_6_gram20_left_eq box21891_6_gram20_right_eq box21891_6_gram21_checked box21891_6_gram22_checked

def box21891_6_gram18 : Tree 12 := .split 5 0x61726072764270425432 1 2 (65765476617126) box21891_6_gram19 box21891_6_gram20
private theorem box21891_6_gram18_checked : box21891_6_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram18_run box21891_6_gram18_left_eq box21891_6_gram18_right_eq box21891_6_gram19_checked box21891_6_gram20_checked

def box21891_6_gram12 : Tree 12 := .split 19 0x7051a3414321321021534372a142532132102153532132102153532132102153325153215021 2 4 (-84690924238874) box21891_6_gram13 box21891_6_gram18
private theorem box21891_6_gram12_checked : box21891_6_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_6_gram12_run box21891_6_gram12_left_eq box21891_6_gram12_right_eq box21891_6_gram13_checked box21891_6_gram18_checked

private def box21891_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram11_right.bind (run row21891Orientation.signs 22 0x5021321075328132803270328271823173215321213032102130321021303210a34121303210a14221303210))).map Grid.toRows)
private def box21891_6_gram23_run0 : Option (Grid 12) := box21891_6_gram23_run0Rows.map Grid.ofRows
private theorem box21891_6_gram23_run0_eq : (box21891_6_gram11_right.bind (run row21891Orientation.signs 22 0x5021321075328132803270328271823173215321213032102130321021303210a34121303210a14221303210)) = box21891_6_gram23_run0 := by decide +kernel

private theorem box21891_6_gram23_run : box21891_6_gram11_right.bind (run row21891Orientation.signs 22 0x5021321075328132803270328271823173215321213032102130321021303210a34121303210a14221303210) = box21891_6_gram23_run0 :=
  box21891_6_gram23_run0_eq

private def box21891_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram23_run0 0 0 2 4 (-84690924238874) false).map Grid.toRows)
private def box21891_6_gram23_left : Option (Grid 12) := box21891_6_gram23_leftRows.map Grid.ofRows
private theorem box21891_6_gram23_left_eq : splitChild? row21891Orientation.signs box21891_6_gram23_run0 0 0 2 4 (-84690924238874) false = box21891_6_gram23_left := by decide +kernel

private def box21891_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram23_run0 0 0 2 4 (-84690924238874) true).map Grid.toRows)
private def box21891_6_gram23_right : Option (Grid 12) := box21891_6_gram23_rightRows.map Grid.ofRows
private theorem box21891_6_gram23_right_eq : splitChild? row21891Orientation.signs box21891_6_gram23_run0 0 0 2 4 (-84690924238874) true = box21891_6_gram23_right := by decide +kernel

private def box21891_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram23_left.bind (run row21891Orientation.signs 10 0xa051403192109163637243727642a14261424321))).map Grid.toRows)
private def box21891_6_gram24_run0 : Option (Grid 12) := box21891_6_gram24_run0Rows.map Grid.ofRows
private theorem box21891_6_gram24_run0_eq : (box21891_6_gram23_left.bind (run row21891Orientation.signs 10 0xa051403192109163637243727642a14261424321)) = box21891_6_gram24_run0 := by decide +kernel

private theorem box21891_6_gram24_run : box21891_6_gram23_left.bind (run row21891Orientation.signs 10 0xa051403192109163637243727642a14261424321) = box21891_6_gram24_run0 :=
  box21891_6_gram24_run0_eq

private def box21891_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram24_run0 0 0 2 4 (-95462060264357) false).map Grid.toRows)
private def box21891_6_gram24_left : Option (Grid 12) := box21891_6_gram24_leftRows.map Grid.ofRows
private theorem box21891_6_gram24_left_eq : splitChild? row21891Orientation.signs box21891_6_gram24_run0 0 0 2 4 (-95462060264357) false = box21891_6_gram24_left := by decide +kernel

private def box21891_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram24_run0 0 0 2 4 (-95462060264357) true).map Grid.toRows)
private def box21891_6_gram24_right : Option (Grid 12) := box21891_6_gram24_rightRows.map Grid.ofRows
private theorem box21891_6_gram24_right_eq : splitChild? row21891Orientation.signs box21891_6_gram24_run0 0 0 2 4 (-95462060264357) true = box21891_6_gram24_right := by decide +kernel

private def box21891_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram24_left.bind (run row21891Orientation.signs 32 0x987197616190916098baa8b9a9b8716461939183908397819871a960a860976098baa8b971a4a674869390839163a762a73297819871a8216190a960976098baa8b971a4a6749163a253a76297627042a7329871a0514031a821a3216190a960976092609210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240))).map Grid.toRows)
private def box21891_6_gram25_run0 : Option (Grid 12) := box21891_6_gram25_run0Rows.map Grid.ofRows
private theorem box21891_6_gram25_run0_eq : (box21891_6_gram24_left.bind (run row21891Orientation.signs 32 0x987197616190916098baa8b9a9b8716461939183908397819871a960a860976098baa8b971a4a674869390839163a762a73297819871a8216190a960976098baa8b971a4a6749163a253a76297627042a7329871a0514031a821a3216190a960976092609210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240)) = box21891_6_gram25_run0 := by decide +kernel

private def box21891_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram25_run0.bind (run row21891Orientation.signs 32 0x987197616190916098baa8b9a9b8716461939183908397819871a960a860976098baa8b971a4a674869390839163a762a73297819871a8216190a960976098baa8b971a4a6749163a253a7629762))).map Grid.toRows)
private def box21891_6_gram25_run32 : Option (Grid 12) := box21891_6_gram25_run32Rows.map Grid.ofRows
private theorem box21891_6_gram25_run32_eq : (box21891_6_gram25_run0.bind (run row21891Orientation.signs 32 0x987197616190916098baa8b9a9b8716461939183908397819871a960a860976098baa8b971a4a674869390839163a762a73297819871a8216190a960976098baa8b971a4a6749163a253a7629762)) = box21891_6_gram25_run32 := by decide +kernel

private def box21891_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram25_run32.bind (run row21891Orientation.signs 7 0x987197616190916098baa8b9a9b8))).map Grid.toRows)
private def box21891_6_gram25_run64 : Option (Grid 12) := box21891_6_gram25_run64Rows.map Grid.ofRows
private theorem box21891_6_gram25_run64_eq : (box21891_6_gram25_run32.bind (run row21891Orientation.signs 7 0x987197616190916098baa8b9a9b8)) = box21891_6_gram25_run64 := by decide +kernel

private theorem box21891_6_gram25_run : box21891_6_gram24_left.bind (run row21891Orientation.signs 71 0x987197616190916098baa8b9a9b8716461939183908397819871a960a860976098baa8b971a4a674869390839163a762a73297819871a8216190a960976098baa8b971a4a6749163a253a76297627042a7329871a0514031a821a3216190a960976092609210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240) = box21891_6_gram25_run64 :=
  run_from_eq row21891Orientation.signs 32 39 0x987197616190916098baa8b9a9b8716461939183908397819871a960a860976098baa8b971a4a674869390839163a762a73297819871a8216190a960976098baa8b971a4a6749163a253a76297627042a7329871a0514031a821a3216190a960976092609210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240 box21891_6_gram25_run0_eq (run_from_eq row21891Orientation.signs 32 7 0x987197616190916098baa8b9a9b8716461939183908397819871a960a860976098baa8b971a4a674869390839163a762a73297819871a8216190a960976098baa8b971a4a6749163a253a7629762 box21891_6_gram25_run32_eq (box21891_6_gram25_run64_eq))

def box21891_6_gram25 : Tree 12 := .close 71 0x987197616190916098baa8b9a9b8716461939183908397819871a960a860976098baa8b971a4a674869390839163a762a73297819871a8216190a960976098baa8b971a4a6749163a253a76297627042a7329871a0514031a821a3216190a960976092609210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240
private theorem box21891_6_gram25_checked : box21891_6_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram25_run (by decide +kernel)

private def box21891_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram24_right.bind (run row21891Orientation.signs 17 0xa253b6a9a9609460a6406172607297627642a3427142a0427042a341543140314321))).map Grid.toRows)
private def box21891_6_gram26_run0 : Option (Grid 12) := box21891_6_gram26_run0Rows.map Grid.ofRows
private theorem box21891_6_gram26_run0_eq : (box21891_6_gram24_right.bind (run row21891Orientation.signs 17 0xa253b6a9a9609460a6406172607297627642a3427142a0427042a341543140314321)) = box21891_6_gram26_run0 := by decide +kernel

private theorem box21891_6_gram26_run : box21891_6_gram24_right.bind (run row21891Orientation.signs 17 0xa253b6a9a9609460a6406172607297627642a3427142a0427042a341543140314321) = box21891_6_gram26_run0 :=
  box21891_6_gram26_run0_eq

private def box21891_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram26_run0 0 0 1 2 (91416088391995) false).map Grid.toRows)
private def box21891_6_gram26_left : Option (Grid 12) := box21891_6_gram26_leftRows.map Grid.ofRows
private theorem box21891_6_gram26_left_eq : splitChild? row21891Orientation.signs box21891_6_gram26_run0 0 0 1 2 (91416088391995) false = box21891_6_gram26_left := by decide +kernel

private def box21891_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram26_run0 0 0 1 2 (91416088391995) true).map Grid.toRows)
private def box21891_6_gram26_right : Option (Grid 12) := box21891_6_gram26_rightRows.map Grid.ofRows
private theorem box21891_6_gram26_right_eq : splitChild? row21891Orientation.signs box21891_6_gram26_run0 0 0 1 2 (91416088391995) true = box21891_6_gram26_right := by decide +kernel

private def box21891_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram26_left.bind (run row21891Orientation.signs 32 0x40a9a9b8a8b698718671a821b690869098baa8b9b0658693b583b083a2539143b3a265729762a8328532753281328032987182719761a0519460a940b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a732813240315421a32173215321432150213210))).map Grid.toRows)
private def box21891_6_gram27_run0 : Option (Grid 12) := box21891_6_gram27_run0Rows.map Grid.ofRows
private theorem box21891_6_gram27_run0_eq : (box21891_6_gram26_left.bind (run row21891Orientation.signs 32 0x40a9a9b8a8b698718671a821b690869098baa8b9b0658693b583b083a2539143b3a265729762a8328532753281328032987182719761a0519460a940b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a732813240315421a32173215321432150213210)) = box21891_6_gram27_run0 := by decide +kernel

private def box21891_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram27_run0.bind (run row21891Orientation.signs 26 0x40a9a9b8a8b698718671a821b690869098baa8b9b0658693b583b083a2539143b3a265729762a832853275328132803298718271))).map Grid.toRows)
private def box21891_6_gram27_run32 : Option (Grid 12) := box21891_6_gram27_run32Rows.map Grid.ofRows
private theorem box21891_6_gram27_run32_eq : (box21891_6_gram27_run0.bind (run row21891Orientation.signs 26 0x40a9a9b8a8b698718671a821b690869098baa8b9b0658693b583b083a2539143b3a265729762a832853275328132803298718271)) = box21891_6_gram27_run32 := by decide +kernel

private theorem box21891_6_gram27_run : box21891_6_gram26_left.bind (run row21891Orientation.signs 58 0x40a9a9b8a8b698718671a821b690869098baa8b9b0658693b583b083a2539143b3a265729762a8328532753281328032987182719761a0519460a940b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a732813240315421a32173215321432150213210) = box21891_6_gram27_run32 :=
  run_from_eq row21891Orientation.signs 32 26 0x40a9a9b8a8b698718671a821b690869098baa8b9b0658693b583b083a2539143b3a265729762a8328532753281328032987182719761a0519460a940b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a732813240315421a32173215321432150213210 box21891_6_gram27_run0_eq (box21891_6_gram27_run32_eq)

def box21891_6_gram27 : Tree 12 := .close 58 0x40a9a9b8a8b698718671a821b690869098baa8b9b0658693b583b083a2539143b3a265729762a8328532753281328032987182719761a0519460a940b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a732813240315421a32173215321432150213210
private theorem box21891_6_gram27_checked : box21891_6_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram27_run (by decide +kernel)

private def box21891_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram26_right.bind (run row21891Orientation.signs 32 0x98719761978098baa8b9a9b89163637298719761a821a960213032107385a674a754a154a0549163a25363726072a342a14271426142a732853275328132803270328271a341823140315421732153214321502121303210))).map Grid.toRows)
private def box21891_6_gram28_run0 : Option (Grid 12) := box21891_6_gram28_run0Rows.map Grid.ofRows
private theorem box21891_6_gram28_run0_eq : (box21891_6_gram26_right.bind (run row21891Orientation.signs 32 0x98719761978098baa8b9a9b89163637298719761a821a960213032107385a674a754a154a0549163a25363726072a342a14271426142a732853275328132803270328271a341823140315421732153214321502121303210)) = box21891_6_gram28_run0 := by decide +kernel

private def box21891_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram28_run0.bind (run row21891Orientation.signs 12 0x98719761978098baa8b9a9b89163637298719761a821a960))).map Grid.toRows)
private def box21891_6_gram28_run32 : Option (Grid 12) := box21891_6_gram28_run32Rows.map Grid.ofRows
private theorem box21891_6_gram28_run32_eq : (box21891_6_gram28_run0.bind (run row21891Orientation.signs 12 0x98719761978098baa8b9a9b89163637298719761a821a960)) = box21891_6_gram28_run32 := by decide +kernel

private theorem box21891_6_gram28_run : box21891_6_gram26_right.bind (run row21891Orientation.signs 44 0x98719761978098baa8b9a9b89163637298719761a821a960213032107385a674a754a154a0549163a25363726072a342a14271426142a732853275328132803270328271a341823140315421732153214321502121303210) = box21891_6_gram28_run32 :=
  run_from_eq row21891Orientation.signs 32 12 0x98719761978098baa8b9a9b89163637298719761a821a960213032107385a674a754a154a0549163a25363726072a342a14271426142a732853275328132803270328271a341823140315421732153214321502121303210 box21891_6_gram28_run0_eq (box21891_6_gram28_run32_eq)

def box21891_6_gram28 : Tree 12 := .close 44 0x98719761978098baa8b9a9b89163637298719761a821a960213032107385a674a754a154a0549163a25363726072a342a14271426142a732853275328132803270328271a341823140315421732153214321502121303210
private theorem box21891_6_gram28_checked : box21891_6_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box21891_6_gram28_run (by decide +kernel)

def box21891_6_gram26 : Tree 12 := .split 17 0xa253b6a9a9609460a6406172607297627642a3427142a0427042a341543140314321 1 2 (91416088391995) box21891_6_gram27 box21891_6_gram28
private theorem box21891_6_gram26_checked : box21891_6_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram26_run box21891_6_gram26_left_eq box21891_6_gram26_right_eq box21891_6_gram27_checked box21891_6_gram28_checked

def box21891_6_gram24 : Tree 12 := .split 10 0xa051403192109163637243727642a14261424321 2 4 (-95462060264357) box21891_6_gram25 box21891_6_gram26
private theorem box21891_6_gram24_checked : box21891_6_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box21891_6_gram24_run box21891_6_gram24_left_eq box21891_6_gram24_right_eq box21891_6_gram25_checked box21891_6_gram26_checked

private def box21891_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram23_right.bind (run row21891Orientation.signs 2 0x54314321))).map Grid.toRows)
private def box21891_6_gram29_run0 : Option (Grid 12) := box21891_6_gram29_run0Rows.map Grid.ofRows
private theorem box21891_6_gram29_run0_eq : (box21891_6_gram23_right.bind (run row21891Orientation.signs 2 0x54314321)) = box21891_6_gram29_run0 := by decide +kernel

private theorem box21891_6_gram29_run : box21891_6_gram23_right.bind (run row21891Orientation.signs 2 0x54314321) = box21891_6_gram29_run0 :=
  box21891_6_gram29_run0_eq

private def box21891_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram29_run0 0 0 2 4 (-73919788213392) false).map Grid.toRows)
private def box21891_6_gram29_left : Option (Grid 12) := box21891_6_gram29_leftRows.map Grid.ofRows
private theorem box21891_6_gram29_left_eq : splitChild? row21891Orientation.signs box21891_6_gram29_run0 0 0 2 4 (-73919788213392) false = box21891_6_gram29_left := by decide +kernel

private def box21891_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram29_run0 0 0 2 4 (-73919788213392) true).map Grid.toRows)
private def box21891_6_gram29_right : Option (Grid 12) := box21891_6_gram29_rightRows.map Grid.ofRows
private theorem box21891_6_gram29_right_eq : splitChild? row21891Orientation.signs box21891_6_gram29_run0 0 0 2 4 (-73919788213392) true = box21891_6_gram29_right := by decide +kernel

private def box21891_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram29_left.bind (run row21891Orientation.signs 10 0x94606172607297627642a0427042405154219240))).map Grid.toRows)
private def box21891_6_gram30_run0 : Option (Grid 12) := box21891_6_gram30_run0Rows.map Grid.ofRows
private theorem box21891_6_gram30_run0_eq : (box21891_6_gram29_left.bind (run row21891Orientation.signs 10 0x94606172607297627642a0427042405154219240)) = box21891_6_gram30_run0 := by decide +kernel

private theorem box21891_6_gram30_run : box21891_6_gram29_left.bind (run row21891Orientation.signs 10 0x94606172607297627642a0427042405154219240) = box21891_6_gram30_run0 :=
  box21891_6_gram30_run0_eq

private def box21891_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram30_run0 0 0 1 2 (91416088391995) false).map Grid.toRows)
private def box21891_6_gram30_left : Option (Grid 12) := box21891_6_gram30_leftRows.map Grid.ofRows
private theorem box21891_6_gram30_left_eq : splitChild? row21891Orientation.signs box21891_6_gram30_run0 0 0 1 2 (91416088391995) false = box21891_6_gram30_left := by decide +kernel

private def box21891_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram30_run0 0 0 1 2 (91416088391995) true).map Grid.toRows)
private def box21891_6_gram30_right : Option (Grid 12) := box21891_6_gram30_rightRows.map Grid.ofRows
private theorem box21891_6_gram30_right_eq : splitChild? row21891Orientation.signs box21891_6_gram30_run0 0 0 1 2 (91416088391995) true = box21891_6_gram30_right := by decide +kernel

private def box21891_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram30_left.bind (run row21891Orientation.signs 28 0x98baa8b9a9b89871a821a94098ba9143976281328271a8219460a940a2409240a154a054924390437142a051405182315421432150213210))).map Grid.toRows)
private def box21891_6_gram31_run0 : Option (Grid 12) := box21891_6_gram31_run0Rows.map Grid.ofRows
private theorem box21891_6_gram31_run0_eq : (box21891_6_gram30_left.bind (run row21891Orientation.signs 28 0x98baa8b9a9b89871a821a94098ba9143976281328271a8219460a940a2409240a154a054924390437142a051405182315421432150213210)) = box21891_6_gram31_run0 := by decide +kernel

private theorem box21891_6_gram31_run : box21891_6_gram30_left.bind (run row21891Orientation.signs 28 0x98baa8b9a9b89871a821a94098ba9143976281328271a8219460a940a2409240a154a054924390437142a051405182315421432150213210) = box21891_6_gram31_run0 :=
  box21891_6_gram31_run0_eq

def box21891_6_gram31 : Tree 12 := .close 28 0x98baa8b9a9b89871a821a94098ba9143976281328271a8219460a940a2409240a154a054924390437142a051405182315421432150213210
private theorem box21891_6_gram31_checked : box21891_6_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram31_run (by decide +kernel)

private def box21891_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram30_right.bind (run row21891Orientation.signs 28 0x6193918398baa8b9a9b8637298719761a8217321a940a154a054a2539143a34271426142a0514051a3418231542153214321502121303210))).map Grid.toRows)
private def box21891_6_gram32_run0 : Option (Grid 12) := box21891_6_gram32_run0Rows.map Grid.ofRows
private theorem box21891_6_gram32_run0_eq : (box21891_6_gram30_right.bind (run row21891Orientation.signs 28 0x6193918398baa8b9a9b8637298719761a8217321a940a154a054a2539143a34271426142a0514051a3418231542153214321502121303210)) = box21891_6_gram32_run0 := by decide +kernel

private theorem box21891_6_gram32_run : box21891_6_gram30_right.bind (run row21891Orientation.signs 28 0x6193918398baa8b9a9b8637298719761a8217321a940a154a054a2539143a34271426142a0514051a3418231542153214321502121303210) = box21891_6_gram32_run0 :=
  box21891_6_gram32_run0_eq

def box21891_6_gram32 : Tree 12 := .close 28 0x6193918398baa8b9a9b8637298719761a8217321a940a154a054a2539143a34271426142a0514051a3418231542153214321502121303210
private theorem box21891_6_gram32_checked : box21891_6_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box21891_6_gram32_run (by decide +kernel)

def box21891_6_gram30 : Tree 12 := .split 10 0x94606172607297627642a0427042405154219240 1 2 (91416088391995) box21891_6_gram31 box21891_6_gram32
private theorem box21891_6_gram30_checked : box21891_6_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box21891_6_gram30_run box21891_6_gram30_left_eq box21891_6_gram30_right_eq box21891_6_gram31_checked box21891_6_gram32_checked

private def box21891_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram29_right.bind (run row21891Orientation.signs 13 0xa860a940a0519460a1548672617260727642a042704240515421))).map Grid.toRows)
private def box21891_6_gram33_run0 : Option (Grid 12) := box21891_6_gram33_run0Rows.map Grid.ofRows
private theorem box21891_6_gram33_run0_eq : (box21891_6_gram29_right.bind (run row21891Orientation.signs 13 0xa860a940a0519460a1548672617260727642a042704240515421)) = box21891_6_gram33_run0 := by decide +kernel

private theorem box21891_6_gram33_run : box21891_6_gram29_right.bind (run row21891Orientation.signs 13 0xa860a940a0519460a1548672617260727642a042704240515421) = box21891_6_gram33_run0 :=
  box21891_6_gram33_run0_eq

private def box21891_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram33_run0 0 0 1 2 (91416088391995) false).map Grid.toRows)
private def box21891_6_gram33_left : Option (Grid 12) := box21891_6_gram33_leftRows.map Grid.ofRows
private theorem box21891_6_gram33_left_eq : splitChild? row21891Orientation.signs box21891_6_gram33_run0 0 0 1 2 (91416088391995) false = box21891_6_gram33_left := by decide +kernel

private def box21891_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_6_gram33_run0 0 0 1 2 (91416088391995) true).map Grid.toRows)
private def box21891_6_gram33_right : Option (Grid 12) := box21891_6_gram33_rightRows.map Grid.ofRows
private theorem box21891_6_gram33_right_eq : splitChild? row21891Orientation.signs box21891_6_gram33_run0 0 0 1 2 (91416088391995) true = box21891_6_gram33_right := by decide +kernel

private def box21891_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram33_left.bind (run row21891Orientation.signs 27 0xa8b9a9b89871a821a94098ba9143976281328271a8219460a940a24092407164a154a054924390436142405182315421432150213210))).map Grid.toRows)
private def box21891_6_gram34_run0 : Option (Grid 12) := box21891_6_gram34_run0Rows.map Grid.ofRows
private theorem box21891_6_gram34_run0_eq : (box21891_6_gram33_left.bind (run row21891Orientation.signs 27 0xa8b9a9b89871a821a94098ba9143976281328271a8219460a940a24092407164a154a054924390436142405182315421432150213210)) = box21891_6_gram34_run0 := by decide +kernel

private theorem box21891_6_gram34_run : box21891_6_gram33_left.bind (run row21891Orientation.signs 27 0xa8b9a9b89871a821a94098ba9143976281328271a8219460a940a24092407164a154a054924390436142405182315421432150213210) = box21891_6_gram34_run0 :=
  box21891_6_gram34_run0_eq

def box21891_6_gram34 : Tree 12 := .close 27 0xa8b9a9b89871a821a94098ba9143976281328271a8219460a940a24092407164a154a054924390436142405182315421432150213210
private theorem box21891_6_gram34_checked : box21891_6_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box21891_6_gram34_run (by decide +kernel)

private def box21891_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram33_right.bind (run row21891Orientation.signs 32 0x976297819281924098baa8b9a9b891438132987182719761a821a9609460a640a2402130321098baa854a154a05491639043637260727342a14271426142704284328132827140518531823185215421732153214321502121303210))).map Grid.toRows)
private def box21891_6_gram35_run0 : Option (Grid 12) := box21891_6_gram35_run0Rows.map Grid.ofRows
private theorem box21891_6_gram35_run0_eq : (box21891_6_gram33_right.bind (run row21891Orientation.signs 32 0x976297819281924098baa8b9a9b891438132987182719761a821a9609460a640a2402130321098baa854a154a05491639043637260727342a14271426142704284328132827140518531823185215421732153214321502121303210)) = box21891_6_gram35_run0 := by decide +kernel

private def box21891_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram35_run0.bind (run row21891Orientation.signs 14 0x976297819281924098baa8b9a9b891438132987182719761a821a960))).map Grid.toRows)
private def box21891_6_gram35_run32 : Option (Grid 12) := box21891_6_gram35_run32Rows.map Grid.ofRows
private theorem box21891_6_gram35_run32_eq : (box21891_6_gram35_run0.bind (run row21891Orientation.signs 14 0x976297819281924098baa8b9a9b891438132987182719761a821a960)) = box21891_6_gram35_run32 := by decide +kernel

private theorem box21891_6_gram35_run : box21891_6_gram33_right.bind (run row21891Orientation.signs 46 0x976297819281924098baa8b9a9b891438132987182719761a821a9609460a640a2402130321098baa854a154a05491639043637260727342a14271426142704284328132827140518531823185215421732153214321502121303210) = box21891_6_gram35_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0x976297819281924098baa8b9a9b891438132987182719761a821a9609460a640a2402130321098baa854a154a05491639043637260727342a14271426142704284328132827140518531823185215421732153214321502121303210 box21891_6_gram35_run0_eq (box21891_6_gram35_run32_eq)

def box21891_6_gram35 : Tree 12 := .close 46 0x976297819281924098baa8b9a9b891438132987182719761a821a9609460a640a2402130321098baa854a154a05491639043637260727342a14271426142704284328132827140518531823185215421732153214321502121303210
private theorem box21891_6_gram35_checked : box21891_6_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box21891_6_gram35_run (by decide +kernel)

def box21891_6_gram33 : Tree 12 := .split 13 0xa860a940a0519460a1548672617260727642a042704240515421 1 2 (91416088391995) box21891_6_gram34 box21891_6_gram35
private theorem box21891_6_gram33_checked : box21891_6_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram33_run box21891_6_gram33_left_eq box21891_6_gram33_right_eq box21891_6_gram34_checked box21891_6_gram35_checked

def box21891_6_gram29 : Tree 12 := .split 2 0x54314321 2 4 (-73919788213392) box21891_6_gram30 box21891_6_gram33
private theorem box21891_6_gram29_checked : box21891_6_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram29_run box21891_6_gram29_left_eq box21891_6_gram29_right_eq box21891_6_gram30_checked box21891_6_gram33_checked

def box21891_6_gram23 : Tree 12 := .split 22 0x5021321075328132803270328271823173215321213032102130321021303210a34121303210a14221303210 2 4 (-84690924238874) box21891_6_gram24 box21891_6_gram29
private theorem box21891_6_gram23_checked : box21891_6_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram23_run box21891_6_gram23_left_eq box21891_6_gram23_right_eq box21891_6_gram24_checked box21891_6_gram29_checked

def box21891_6_gram11 : Tree 12 := .split 0 0x0 1 2 (81234017000083) box21891_6_gram12 box21891_6_gram23
private theorem box21891_6_gram11_checked : box21891_6_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_6_gram11_run box21891_6_gram11_left_eq box21891_6_gram11_right_eq box21891_6_gram12_checked box21891_6_gram23_checked

private def box21891_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_6_gram10_right.bind (run row21891Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21891_6_gram36_run0 : Option (Grid 12) := box21891_6_gram36_run0Rows.map Grid.ofRows
private theorem box21891_6_gram36_run0_eq : (box21891_6_gram10_right.bind (run row21891Orientation.signs 3 0x764242767642)) = box21891_6_gram36_run0 := by decide +kernel

private theorem box21891_6_gram36_run : box21891_6_gram10_right.bind (run row21891Orientation.signs 3 0x764242767642) = box21891_6_gram36_run0 :=
  box21891_6_gram36_run0_eq

def box21891_6_gram36 : Tree 12 := .close 3 0x764242767642
private theorem box21891_6_gram36_checked : box21891_6_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box21891_6_gram36_run (by decide +kernel)

def box21891_6_gram10 : Tree 12 := .split 3 0x215332102153 2 4 (-63148652187909) box21891_6_gram11 box21891_6_gram36
theorem box21891_6_gram10_checked : box21891_6_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_6_gram10_run box21891_6_gram10_left_eq box21891_6_gram10_right_eq box21891_6_gram11_checked box21891_6_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
