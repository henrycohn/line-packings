module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.Bounds

/-! # Gram checks for row 21891 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram11_left.bind (run row21891Orientation.signs 12 0xa14232102153532132102153705153215021321021533210))).map Grid.toRows)
private def box21891_9_gram12_run0 : Option (Grid 12) := box21891_9_gram12_run0Rows.map Grid.ofRows
private theorem box21891_9_gram12_run0_eq : (box21891_9_gram11_left.bind (run row21891Orientation.signs 12 0xa14232102153532132102153705153215021321021533210)) = box21891_9_gram12_run0 := by decide +kernel

private theorem box21891_9_gram12_run : box21891_9_gram11_left.bind (run row21891Orientation.signs 12 0xa14232102153532132102153705153215021321021533210) = box21891_9_gram12_run0 :=
  box21891_9_gram12_run0_eq

private def box21891_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram12_run0 0 0 2 4 (-85777541549179) false).map Grid.toRows)
private def box21891_9_gram12_left : Option (Grid 12) := box21891_9_gram12_leftRows.map Grid.ofRows
private theorem box21891_9_gram12_left_eq : splitChild? row21891Orientation.signs box21891_9_gram12_run0 0 0 2 4 (-85777541549179) false = box21891_9_gram12_left := by decide +kernel

private def box21891_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram12_run0 0 0 2 4 (-85777541549179) true).map Grid.toRows)
private def box21891_9_gram12_right : Option (Grid 12) := box21891_9_gram12_rightRows.map Grid.ofRows
private theorem box21891_9_gram12_right_eq : splitChild? row21891Orientation.signs box21891_9_gram12_run0 0 0 2 4 (-85777541549179) true = box21891_9_gram12_right := by decide +kernel

private def box21891_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram12_left.bind (run row21891Orientation.signs 6 0x5431432143727642a3414321))).map Grid.toRows)
private def box21891_9_gram13_run0 : Option (Grid 12) := box21891_9_gram13_run0Rows.map Grid.ofRows
private theorem box21891_9_gram13_run0_eq : (box21891_9_gram12_left.bind (run row21891Orientation.signs 6 0x5431432143727642a3414321)) = box21891_9_gram13_run0 := by decide +kernel

private theorem box21891_9_gram13_run : box21891_9_gram12_left.bind (run row21891Orientation.signs 6 0x5431432143727642a3414321) = box21891_9_gram13_run0 :=
  box21891_9_gram13_run0_eq

private def box21891_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram13_run0 0 0 1 2 (68291037184777) false).map Grid.toRows)
private def box21891_9_gram13_left : Option (Grid 12) := box21891_9_gram13_leftRows.map Grid.ofRows
private theorem box21891_9_gram13_left_eq : splitChild? row21891Orientation.signs box21891_9_gram13_run0 0 0 1 2 (68291037184777) false = box21891_9_gram13_left := by decide +kernel

private def box21891_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram13_run0 0 0 1 2 (68291037184777) true).map Grid.toRows)
private def box21891_9_gram13_right : Option (Grid 12) := box21891_9_gram13_rightRows.map Grid.ofRows
private theorem box21891_9_gram13_right_eq : splitChild? row21891Orientation.signs box21891_9_gram13_run0 0 0 1 2 (68291037184777) true = box21891_9_gram13_right := by decide +kernel

private def box21891_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram13_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_9_gram14_run0 : Option (Grid 12) := box21891_9_gram14_run0Rows.map Grid.ofRows
private theorem box21891_9_gram14_run0_eq : (box21891_9_gram13_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_9_gram14_run0 := by decide +kernel

private theorem box21891_9_gram14_run : box21891_9_gram13_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_9_gram14_run0 :=
  box21891_9_gram14_run0_eq

def box21891_9_gram14 : Tree 12 := .close 2 0x31203251
private theorem box21891_9_gram14_checked : box21891_9_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram14_run (by decide +kernel)

private def box21891_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram13_right.bind (run row21891Orientation.signs 10 0xa051946061726072a14270427321532140213210))).map Grid.toRows)
private def box21891_9_gram15_run0 : Option (Grid 12) := box21891_9_gram15_run0Rows.map Grid.ofRows
private theorem box21891_9_gram15_run0_eq : (box21891_9_gram13_right.bind (run row21891Orientation.signs 10 0xa051946061726072a14270427321532140213210)) = box21891_9_gram15_run0 := by decide +kernel

private theorem box21891_9_gram15_run : box21891_9_gram13_right.bind (run row21891Orientation.signs 10 0xa051946061726072a14270427321532140213210) = box21891_9_gram15_run0 :=
  box21891_9_gram15_run0_eq

private def box21891_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram15_run0 0 0 2 4 (-96187563997056) false).map Grid.toRows)
private def box21891_9_gram15_left : Option (Grid 12) := box21891_9_gram15_leftRows.map Grid.ofRows
private theorem box21891_9_gram15_left_eq : splitChild? row21891Orientation.signs box21891_9_gram15_run0 0 0 2 4 (-96187563997056) false = box21891_9_gram15_left := by decide +kernel

private def box21891_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram15_run0 0 0 2 4 (-96187563997056) true).map Grid.toRows)
private def box21891_9_gram15_right : Option (Grid 12) := box21891_9_gram15_rightRows.map Grid.ofRows
private theorem box21891_9_gram15_right_eq : splitChild? row21891Orientation.signs box21891_9_gram15_run0 0 0 2 4 (-96187563997056) true = box21891_9_gram15_right := by decide +kernel

private def box21891_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram15_left.bind (run row21891Orientation.signs 32 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b9928390839762987197609460a94098baa8b992839083976298718671a82197609460a94098baa8b9869392839083a2539871a821a32198baa8b99762803298718271a821a940a640716492839163a25363726172976298718271a051a3217321a960976094609260976471649163a2539243637260727642a342a1426142a0427042a32143214021a240))).map Grid.toRows)
private def box21891_9_gram16_run0 : Option (Grid 12) := box21891_9_gram16_run0Rows.map Grid.ofRows
private theorem box21891_9_gram16_run0_eq : (box21891_9_gram15_left.bind (run row21891Orientation.signs 32 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b9928390839762987197609460a94098baa8b992839083976298718671a82197609460a94098baa8b9869392839083a2539871a821a32198baa8b99762803298718271a821a940a640716492839163a25363726172976298718271a051a3217321a960976094609260976471649163a2539243637260727642a342a1426142a0427042a32143214021a240)) = box21891_9_gram16_run0 := by decide +kernel

private def box21891_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram16_run0.bind (run row21891Orientation.signs 32 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b9928390839762987197609460a94098baa8b992839083976298718671a82197609460a94098baa8b9869392839083a2539871a821a32198baa8b99762803298718271a821a940a6407164))).map Grid.toRows)
private def box21891_9_gram16_run32 : Option (Grid 12) := box21891_9_gram16_run32Rows.map Grid.ofRows
private theorem box21891_9_gram16_run32_eq : (box21891_9_gram16_run0.bind (run row21891Orientation.signs 32 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b9928390839762987197609460a94098baa8b992839083976298718671a82197609460a94098baa8b9869392839083a2539871a821a32198baa8b99762803298718271a821a940a6407164)) = box21891_9_gram16_run32 := by decide +kernel

private def box21891_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram16_run32.bind (run row21891Orientation.signs 32 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b992839083976298719760))).map Grid.toRows)
private def box21891_9_gram16_run64 : Option (Grid 12) := box21891_9_gram16_run64Rows.map Grid.ofRows
private theorem box21891_9_gram16_run64_eq : (box21891_9_gram16_run32.bind (run row21891Orientation.signs 32 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b992839083976298719760)) = box21891_9_gram16_run64 := by decide +kernel

private def box21891_9_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram16_run64.bind (run row21891Orientation.signs 23 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a253))).map Grid.toRows)
private def box21891_9_gram16_run96 : Option (Grid 12) := box21891_9_gram16_run96Rows.map Grid.ofRows
private theorem box21891_9_gram16_run96_eq : (box21891_9_gram16_run64.bind (run row21891Orientation.signs 23 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a253)) = box21891_9_gram16_run96 := by decide +kernel

private theorem box21891_9_gram16_run : box21891_9_gram15_left.bind (run row21891Orientation.signs 119 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b9928390839762987197609460a94098baa8b992839083976298718671a82197609460a94098baa8b9869392839083a2539871a821a32198baa8b99762803298718271a821a940a640716492839163a25363726172976298718271a051a3217321a960976094609260976471649163a2539243637260727642a342a1426142a0427042a32143214021a240) = box21891_9_gram16_run96 :=
  run_from_eq row21891Orientation.signs 32 87 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b9928390839762987197609460a94098baa8b992839083976298718671a82197609460a94098baa8b9869392839083a2539871a821a32198baa8b99762803298718271a821a940a640716492839163a25363726172976298718271a051a3217321a960976094609260976471649163a2539243637260727642a342a1426142a0427042a32143214021a240 box21891_9_gram16_run0_eq (run_from_eq row21891Orientation.signs 32 55 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b9928390839762987197609460a94098baa8b992839083976298718671a82197609460a94098baa8b9869392839083a2539871a821a32198baa8b99762803298718271a821a940a6407164 box21891_9_gram16_run32_eq (run_from_eq row21891Orientation.signs 32 23 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b992839083976298719760 box21891_9_gram16_run64_eq (box21891_9_gram16_run96_eq)))

def box21891_9_gram16 : Tree 12 := .close 119 0xa8628690a64098baa8b9a9b880a6a08686939083a253a3829871a8219760a94098baa8b9a9b880a686939083a2539143a3829781987197609460a94098baa8b9908391439781987197609460a94098baa8b9908391439762987197609460a94098baa8b9928390839762987197609460a94098baa8b992839083976298718671a82197609460a94098baa8b9869392839083a2539871a821a32198baa8b99762803298718271a821a940a640716492839163a25363726172976298718271a051a3217321a960976094609260976471649163a2539243637260727642a342a1426142a0427042a32143214021a240
private theorem box21891_9_gram16_checked : box21891_9_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram16_run (by decide +kernel)

private def box21891_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram15_right.bind (run row21891Orientation.signs 17 0x9871a9408571a96094609764716491439043607276426142a0427042a34143214021))).map Grid.toRows)
private def box21891_9_gram17_run0 : Option (Grid 12) := box21891_9_gram17_run0Rows.map Grid.ofRows
private theorem box21891_9_gram17_run0_eq : (box21891_9_gram15_right.bind (run row21891Orientation.signs 17 0x9871a9408571a96094609764716491439043607276426142a0427042a34143214021)) = box21891_9_gram17_run0 := by decide +kernel

private theorem box21891_9_gram17_run : box21891_9_gram15_right.bind (run row21891Orientation.signs 17 0x9871a9408571a96094609764716491439043607276426142a0427042a34143214021) = box21891_9_gram17_run0 :=
  box21891_9_gram17_run0_eq

private def box21891_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram17_run0 0 0 1 2 (75959815560404) false).map Grid.toRows)
private def box21891_9_gram17_left : Option (Grid 12) := box21891_9_gram17_leftRows.map Grid.ofRows
private theorem box21891_9_gram17_left_eq : splitChild? row21891Orientation.signs box21891_9_gram17_run0 0 0 1 2 (75959815560404) false = box21891_9_gram17_left := by decide +kernel

private def box21891_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram17_run0 0 0 1 2 (75959815560404) true).map Grid.toRows)
private def box21891_9_gram17_right : Option (Grid 12) := box21891_9_gram17_rightRows.map Grid.ofRows
private theorem box21891_9_gram17_right_eq : splitChild? row21891Orientation.signs box21891_9_gram17_run0 0 0 1 2 (75959815560404) true = box21891_9_gram17_right := by decide +kernel

private def box21891_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram17_left.bind (run row21891Orientation.signs 32 0x987198baa8b9a9b891439762a832813298718271a32197609460a940a240924098ba7164a854a354a154a0548493924391439043614270428532843281328271a85154215321432140213210))).map Grid.toRows)
private def box21891_9_gram18_run0 : Option (Grid 12) := box21891_9_gram18_run0Rows.map Grid.ofRows
private theorem box21891_9_gram18_run0_eq : (box21891_9_gram17_left.bind (run row21891Orientation.signs 32 0x987198baa8b9a9b891439762a832813298718271a32197609460a940a240924098ba7164a854a354a154a0548493924391439043614270428532843281328271a85154215321432140213210)) = box21891_9_gram18_run0 := by decide +kernel

private def box21891_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram18_run0.bind (run row21891Orientation.signs 6 0x987198baa8b9a9b891439762))).map Grid.toRows)
private def box21891_9_gram18_run32 : Option (Grid 12) := box21891_9_gram18_run32Rows.map Grid.ofRows
private theorem box21891_9_gram18_run32_eq : (box21891_9_gram18_run0.bind (run row21891Orientation.signs 6 0x987198baa8b9a9b891439762)) = box21891_9_gram18_run32 := by decide +kernel

private theorem box21891_9_gram18_run : box21891_9_gram17_left.bind (run row21891Orientation.signs 38 0x987198baa8b9a9b891439762a832813298718271a32197609460a940a240924098ba7164a854a354a154a0548493924391439043614270428532843281328271a85154215321432140213210) = box21891_9_gram18_run32 :=
  run_from_eq row21891Orientation.signs 32 6 0x987198baa8b9a9b891439762a832813298718271a32197609460a940a240924098ba7164a854a354a154a0548493924391439043614270428532843281328271a85154215321432140213210 box21891_9_gram18_run0_eq (box21891_9_gram18_run32_eq)

def box21891_9_gram18 : Tree 12 := .close 38 0x987198baa8b9a9b891439762a832813298718271a32197609460a940a240924098ba7164a854a354a154a0548493924391439043614270428532843281328271a85154215321432140213210
private theorem box21891_9_gram18_checked : box21891_9_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram18_run (by decide +kernel)

private def box21891_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram17_right.bind (run row21891Orientation.signs 31 0xa8b9a9b89871a821a94098baa8b9a2539143976281329871a82197609460a9409240a354a154a054a253924391439043a342827154214321502140213210))).map Grid.toRows)
private def box21891_9_gram19_run0 : Option (Grid 12) := box21891_9_gram19_run0Rows.map Grid.ofRows
private theorem box21891_9_gram19_run0_eq : (box21891_9_gram17_right.bind (run row21891Orientation.signs 31 0xa8b9a9b89871a821a94098baa8b9a2539143976281329871a82197609460a9409240a354a154a054a253924391439043a342827154214321502140213210)) = box21891_9_gram19_run0 := by decide +kernel

private theorem box21891_9_gram19_run : box21891_9_gram17_right.bind (run row21891Orientation.signs 31 0xa8b9a9b89871a821a94098baa8b9a2539143976281329871a82197609460a9409240a354a154a054a253924391439043a342827154214321502140213210) = box21891_9_gram19_run0 :=
  box21891_9_gram19_run0_eq

def box21891_9_gram19 : Tree 12 := .close 31 0xa8b9a9b89871a821a94098baa8b9a2539143976281329871a82197609460a9409240a354a154a054a253924391439043a342827154214321502140213210
private theorem box21891_9_gram19_checked : box21891_9_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box21891_9_gram19_run (by decide +kernel)

def box21891_9_gram17 : Tree 12 := .split 17 0x9871a9408571a96094609764716491439043607276426142a0427042a34143214021 1 2 (75959815560404) box21891_9_gram18 box21891_9_gram19
private theorem box21891_9_gram17_checked : box21891_9_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box21891_9_gram17_run box21891_9_gram17_left_eq box21891_9_gram17_right_eq box21891_9_gram18_checked box21891_9_gram19_checked

def box21891_9_gram15 : Tree 12 := .split 10 0xa051946061726072a14270427321532140213210 2 4 (-96187563997056) box21891_9_gram16 box21891_9_gram17
private theorem box21891_9_gram15_checked : box21891_9_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_9_gram15_run box21891_9_gram15_left_eq box21891_9_gram15_right_eq box21891_9_gram16_checked box21891_9_gram17_checked

def box21891_9_gram13 : Tree 12 := .split 6 0x5431432143727642a3414321 1 2 (68291037184777) box21891_9_gram14 box21891_9_gram15
private theorem box21891_9_gram13_checked : box21891_9_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_9_gram13_run box21891_9_gram13_left_eq box21891_9_gram13_right_eq box21891_9_gram14_checked box21891_9_gram15_checked

private def box21891_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram12_right.bind (run row21891Orientation.signs 4 0x6172764254314321))).map Grid.toRows)
private def box21891_9_gram20_run0 : Option (Grid 12) := box21891_9_gram20_run0Rows.map Grid.ofRows
private theorem box21891_9_gram20_run0_eq : (box21891_9_gram12_right.bind (run row21891Orientation.signs 4 0x6172764254314321)) = box21891_9_gram20_run0 := by decide +kernel

private theorem box21891_9_gram20_run : box21891_9_gram12_right.bind (run row21891Orientation.signs 4 0x6172764254314321) = box21891_9_gram20_run0 :=
  box21891_9_gram20_run0_eq

private def box21891_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram20_run0 0 0 1 2 (68291037184777) false).map Grid.toRows)
private def box21891_9_gram20_left : Option (Grid 12) := box21891_9_gram20_leftRows.map Grid.ofRows
private theorem box21891_9_gram20_left_eq : splitChild? row21891Orientation.signs box21891_9_gram20_run0 0 0 1 2 (68291037184777) false = box21891_9_gram20_left := by decide +kernel

private def box21891_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram20_run0 0 0 1 2 (68291037184777) true).map Grid.toRows)
private def box21891_9_gram20_right : Option (Grid 12) := box21891_9_gram20_rightRows.map Grid.ofRows
private theorem box21891_9_gram20_right_eq : splitChild? row21891Orientation.signs box21891_9_gram20_run0 0 0 1 2 (68291037184777) true = box21891_9_gram20_right := by decide +kernel

private def box21891_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram20_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_9_gram21_run0 : Option (Grid 12) := box21891_9_gram21_run0Rows.map Grid.ofRows
private theorem box21891_9_gram21_run0_eq : (box21891_9_gram20_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_9_gram21_run0 := by decide +kernel

private theorem box21891_9_gram21_run : box21891_9_gram20_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_9_gram21_run0 :=
  box21891_9_gram21_run0_eq

def box21891_9_gram21 : Tree 12 := .close 2 0x31203251
private theorem box21891_9_gram21_checked : box21891_9_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram21_run (by decide +kernel)

private def box21891_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram20_right.bind (run row21891Orientation.signs 4 0xa051946050213210))).map Grid.toRows)
private def box21891_9_gram22_run0 : Option (Grid 12) := box21891_9_gram22_run0Rows.map Grid.ofRows
private theorem box21891_9_gram22_run0_eq : (box21891_9_gram20_right.bind (run row21891Orientation.signs 4 0xa051946050213210)) = box21891_9_gram22_run0 := by decide +kernel

private theorem box21891_9_gram22_run : box21891_9_gram20_right.bind (run row21891Orientation.signs 4 0xa051946050213210) = box21891_9_gram22_run0 :=
  box21891_9_gram22_run0_eq

private def box21891_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram22_run0 0 0 2 4 (-75367519101302) false).map Grid.toRows)
private def box21891_9_gram22_left : Option (Grid 12) := box21891_9_gram22_leftRows.map Grid.ofRows
private theorem box21891_9_gram22_left_eq : splitChild? row21891Orientation.signs box21891_9_gram22_run0 0 0 2 4 (-75367519101302) false = box21891_9_gram22_left := by decide +kernel

private def box21891_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram22_run0 0 0 2 4 (-75367519101302) true).map Grid.toRows)
private def box21891_9_gram22_right : Option (Grid 12) := box21891_9_gram22_rightRows.map Grid.ofRows
private theorem box21891_9_gram22_right_eq : splitChild? row21891Orientation.signs box21891_9_gram22_run0 0 0 2 4 (-75367519101302) true = box21891_9_gram22_right := by decide +kernel

private def box21891_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram22_left.bind (run row21891Orientation.signs 23 0x98719762a940924091439460924390438571a05194607164a154904360727642a1426142a0427042405154214321))).map Grid.toRows)
private def box21891_9_gram23_run0 : Option (Grid 12) := box21891_9_gram23_run0Rows.map Grid.ofRows
private theorem box21891_9_gram23_run0_eq : (box21891_9_gram22_left.bind (run row21891Orientation.signs 23 0x98719762a940924091439460924390438571a05194607164a154904360727642a1426142a0427042405154214321)) = box21891_9_gram23_run0 := by decide +kernel

private theorem box21891_9_gram23_run : box21891_9_gram22_left.bind (run row21891Orientation.signs 23 0x98719762a940924091439460924390438571a05194607164a154904360727642a1426142a0427042405154214321) = box21891_9_gram23_run0 :=
  box21891_9_gram23_run0_eq

private def box21891_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram23_run0 0 0 1 2 (75959815560404) false).map Grid.toRows)
private def box21891_9_gram23_left : Option (Grid 12) := box21891_9_gram23_leftRows.map Grid.ofRows
private theorem box21891_9_gram23_left_eq : splitChild? row21891Orientation.signs box21891_9_gram23_run0 0 0 1 2 (75959815560404) false = box21891_9_gram23_left := by decide +kernel

private def box21891_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram23_run0 0 0 1 2 (75959815560404) true).map Grid.toRows)
private def box21891_9_gram23_right : Option (Grid 12) := box21891_9_gram23_rightRows.map Grid.ofRows
private theorem box21891_9_gram23_right_eq : splitChild? row21891Orientation.signs box21891_9_gram23_run0 0 0 1 2 (75959815560404) true = box21891_9_gram23_right := by decide +kernel

private def box21891_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram23_left.bind (run row21891Orientation.signs 32 0x98a5a98585a4849395839543853298718271a821a940a24098baa8b99143904397628432813298718271a051a8219460a940a240924098ba7164a854a154a05484939243914390436072614270428532843281328271a851405154215321432150213210))).map Grid.toRows)
private def box21891_9_gram24_run0 : Option (Grid 12) := box21891_9_gram24_run0Rows.map Grid.ofRows
private theorem box21891_9_gram24_run0_eq : (box21891_9_gram23_left.bind (run row21891Orientation.signs 32 0x98a5a98585a4849395839543853298718271a821a940a24098baa8b99143904397628432813298718271a051a8219460a940a240924098ba7164a854a154a05484939243914390436072614270428532843281328271a851405154215321432150213210)) = box21891_9_gram24_run0 := by decide +kernel

private def box21891_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram24_run0.bind (run row21891Orientation.signs 18 0x98a5a98585a4849395839543853298718271a821a940a24098baa8b99143904397628432))).map Grid.toRows)
private def box21891_9_gram24_run32 : Option (Grid 12) := box21891_9_gram24_run32Rows.map Grid.ofRows
private theorem box21891_9_gram24_run32_eq : (box21891_9_gram24_run0.bind (run row21891Orientation.signs 18 0x98a5a98585a4849395839543853298718271a821a940a24098baa8b99143904397628432)) = box21891_9_gram24_run32 := by decide +kernel

private theorem box21891_9_gram24_run : box21891_9_gram23_left.bind (run row21891Orientation.signs 50 0x98a5a98585a4849395839543853298718271a821a940a24098baa8b99143904397628432813298718271a051a8219460a940a240924098ba7164a854a154a05484939243914390436072614270428532843281328271a851405154215321432150213210) = box21891_9_gram24_run32 :=
  run_from_eq row21891Orientation.signs 32 18 0x98a5a98585a4849395839543853298718271a821a940a24098baa8b99143904397628432813298718271a051a8219460a940a240924098ba7164a854a154a05484939243914390436072614270428532843281328271a851405154215321432150213210 box21891_9_gram24_run0_eq (box21891_9_gram24_run32_eq)

def box21891_9_gram24 : Tree 12 := .close 50 0x98a5a98585a4849395839543853298718271a821a940a24098baa8b99143904397628432813298718271a051a8219460a940a240924098ba7164a854a154a05484939243914390436072614270428532843281328271a851405154215321432150213210
private theorem box21891_9_gram24_checked : box21891_9_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram24_run (by decide +kernel)

private def box21891_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram23_right.bind (run row21891Orientation.signs 28 0xa8b9a9b89871a821a940a24098baa8b9914397629871a051a8219460a940a2409240a154a054924391439043827154214321502140213210))).map Grid.toRows)
private def box21891_9_gram25_run0 : Option (Grid 12) := box21891_9_gram25_run0Rows.map Grid.ofRows
private theorem box21891_9_gram25_run0_eq : (box21891_9_gram23_right.bind (run row21891Orientation.signs 28 0xa8b9a9b89871a821a940a24098baa8b9914397629871a051a8219460a940a2409240a154a054924391439043827154214321502140213210)) = box21891_9_gram25_run0 := by decide +kernel

private theorem box21891_9_gram25_run : box21891_9_gram23_right.bind (run row21891Orientation.signs 28 0xa8b9a9b89871a821a940a24098baa8b9914397629871a051a8219460a940a2409240a154a054924391439043827154214321502140213210) = box21891_9_gram25_run0 :=
  box21891_9_gram25_run0_eq

def box21891_9_gram25 : Tree 12 := .close 28 0xa8b9a9b89871a821a940a24098baa8b9914397629871a051a8219460a940a2409240a154a054924391439043827154214321502140213210
private theorem box21891_9_gram25_checked : box21891_9_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box21891_9_gram25_run (by decide +kernel)

def box21891_9_gram23 : Tree 12 := .split 23 0x98719762a940924091439460924390438571a05194607164a154904360727642a1426142a0427042405154214321 1 2 (75959815560404) box21891_9_gram24 box21891_9_gram25
private theorem box21891_9_gram23_checked : box21891_9_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box21891_9_gram23_run box21891_9_gram23_left_eq box21891_9_gram23_right_eq box21891_9_gram24_checked box21891_9_gram25_checked

private def box21891_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram22_right.bind (run row21891Orientation.signs 26 0xa8b998719762a940924094609243914390439460904382719460a2657164a154a0549043607276426142a0427042405154214321))).map Grid.toRows)
private def box21891_9_gram26_run0 : Option (Grid 12) := box21891_9_gram26_run0Rows.map Grid.ofRows
private theorem box21891_9_gram26_run0_eq : (box21891_9_gram22_right.bind (run row21891Orientation.signs 26 0xa8b998719762a940924094609243914390439460904382719460a2657164a154a0549043607276426142a0427042405154214321)) = box21891_9_gram26_run0 := by decide +kernel

private theorem box21891_9_gram26_run : box21891_9_gram22_right.bind (run row21891Orientation.signs 26 0xa8b998719762a940924094609243914390439460904382719460a2657164a154a0549043607276426142a0427042405154214321) = box21891_9_gram26_run0 :=
  box21891_9_gram26_run0_eq

private def box21891_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram26_run0 0 0 1 2 (75959815560404) false).map Grid.toRows)
private def box21891_9_gram26_left : Option (Grid 12) := box21891_9_gram26_leftRows.map Grid.ofRows
private theorem box21891_9_gram26_left_eq : splitChild? row21891Orientation.signs box21891_9_gram26_run0 0 0 1 2 (75959815560404) false = box21891_9_gram26_left := by decide +kernel

private def box21891_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_9_gram26_run0 0 0 1 2 (75959815560404) true).map Grid.toRows)
private def box21891_9_gram26_right : Option (Grid 12) := box21891_9_gram26_rightRows.map Grid.ofRows
private theorem box21891_9_gram26_right_eq : splitChild? row21891Orientation.signs box21891_9_gram26_run0 0 0 1 2 (75959815560404) true = box21891_9_gram26_right := by decide +kernel

private def box21891_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram26_left.bind (run row21891Orientation.signs 24 0x98baa8b9a9b89871a821a940a24098baa854a154a054914390438532843281328271a821542153214321502140213210))).map Grid.toRows)
private def box21891_9_gram27_run0 : Option (Grid 12) := box21891_9_gram27_run0Rows.map Grid.ofRows
private theorem box21891_9_gram27_run0_eq : (box21891_9_gram26_left.bind (run row21891Orientation.signs 24 0x98baa8b9a9b89871a821a940a24098baa854a154a054914390438532843281328271a821542153214321502140213210)) = box21891_9_gram27_run0 := by decide +kernel

private theorem box21891_9_gram27_run : box21891_9_gram26_left.bind (run row21891Orientation.signs 24 0x98baa8b9a9b89871a821a940a24098baa854a154a054914390438532843281328271a821542153214321502140213210) = box21891_9_gram27_run0 :=
  box21891_9_gram27_run0_eq

def box21891_9_gram27 : Tree 12 := .close 24 0x98baa8b9a9b89871a821a940a24098baa854a154a054914390438532843281328271a821542153214321502140213210
private theorem box21891_9_gram27_checked : box21891_9_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box21891_9_gram27_run (by decide +kernel)

private def box21891_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_9_gram26_right.bind (run row21891Orientation.signs 26 0x98baa8b9a9b89871a821a940a24098ba7164a854a154a054849391439043614285328432813282714051a8215421432150213210))).map Grid.toRows)
private def box21891_9_gram28_run0 : Option (Grid 12) := box21891_9_gram28_run0Rows.map Grid.ofRows
private theorem box21891_9_gram28_run0_eq : (box21891_9_gram26_right.bind (run row21891Orientation.signs 26 0x98baa8b9a9b89871a821a940a24098ba7164a854a154a054849391439043614285328432813282714051a8215421432150213210)) = box21891_9_gram28_run0 := by decide +kernel

private theorem box21891_9_gram28_run : box21891_9_gram26_right.bind (run row21891Orientation.signs 26 0x98baa8b9a9b89871a821a940a24098ba7164a854a154a054849391439043614285328432813282714051a8215421432150213210) = box21891_9_gram28_run0 :=
  box21891_9_gram28_run0_eq

def box21891_9_gram28 : Tree 12 := .close 26 0x98baa8b9a9b89871a821a940a24098ba7164a854a154a054849391439043614285328432813282714051a8215421432150213210
private theorem box21891_9_gram28_checked : box21891_9_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box21891_9_gram28_run (by decide +kernel)

def box21891_9_gram26 : Tree 12 := .split 26 0xa8b998719762a940924094609243914390439460904382719460a2657164a154a0549043607276426142a0427042405154214321 1 2 (75959815560404) box21891_9_gram27 box21891_9_gram28
private theorem box21891_9_gram26_checked : box21891_9_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box21891_9_gram26_run box21891_9_gram26_left_eq box21891_9_gram26_right_eq box21891_9_gram27_checked box21891_9_gram28_checked

def box21891_9_gram22 : Tree 12 := .split 4 0xa051946050213210 2 4 (-75367519101302) box21891_9_gram23 box21891_9_gram26
private theorem box21891_9_gram22_checked : box21891_9_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box21891_9_gram22_run box21891_9_gram22_left_eq box21891_9_gram22_right_eq box21891_9_gram23_checked box21891_9_gram26_checked

def box21891_9_gram20 : Tree 12 := .split 4 0x6172764254314321 1 2 (68291037184777) box21891_9_gram21 box21891_9_gram22
private theorem box21891_9_gram20_checked : box21891_9_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_9_gram20_run box21891_9_gram20_left_eq box21891_9_gram20_right_eq box21891_9_gram21_checked box21891_9_gram22_checked

def box21891_9_gram12 : Tree 12 := .split 12 0xa14232102153532132102153705153215021321021533210 2 4 (-85777541549179) box21891_9_gram13 box21891_9_gram20
theorem box21891_9_gram12_checked : box21891_9_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_9_gram12_run box21891_9_gram12_left_eq box21891_9_gram12_right_eq box21891_9_gram13_checked box21891_9_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
