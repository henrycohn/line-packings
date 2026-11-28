module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.Bounds

/-! # Gram checks for row 21891 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram11_left.bind (run row21891Orientation.signs 13 0x3210215353213210215353213210215370515321502121533251))).map Grid.toRows)
private def box21891_12_gram12_run0 : Option (Grid 12) := box21891_12_gram12_run0Rows.map Grid.ofRows
private theorem box21891_12_gram12_run0_eq : (box21891_12_gram11_left.bind (run row21891Orientation.signs 13 0x3210215353213210215353213210215370515321502121533251)) = box21891_12_gram12_run0 := by decide +kernel

private theorem box21891_12_gram12_run : box21891_12_gram11_left.bind (run row21891Orientation.signs 13 0x3210215353213210215353213210215370515321502121533251) = box21891_12_gram12_run0 :=
  box21891_12_gram12_run0_eq

private def box21891_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram12_run0 0 0 2 4 (-86522636882455) false).map Grid.toRows)
private def box21891_12_gram12_left : Option (Grid 12) := box21891_12_gram12_leftRows.map Grid.ofRows
private theorem box21891_12_gram12_left_eq : splitChild? row21891Orientation.signs box21891_12_gram12_run0 0 0 2 4 (-86522636882455) false = box21891_12_gram12_left := by decide +kernel

private def box21891_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram12_run0 0 0 2 4 (-86522636882455) true).map Grid.toRows)
private def box21891_12_gram12_right : Option (Grid 12) := box21891_12_gram12_rightRows.map Grid.ofRows
private theorem box21891_12_gram12_right_eq : splitChild? row21891Orientation.signs box21891_12_gram12_run0 0 0 2 4 (-86522636882455) true = box21891_12_gram12_right := by decide +kernel

private def box21891_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram12_left.bind (run row21891Orientation.signs 3 0x543143214372))).map Grid.toRows)
private def box21891_12_gram13_run0 : Option (Grid 12) := box21891_12_gram13_run0Rows.map Grid.ofRows
private theorem box21891_12_gram13_run0_eq : (box21891_12_gram12_left.bind (run row21891Orientation.signs 3 0x543143214372)) = box21891_12_gram13_run0 := by decide +kernel

private theorem box21891_12_gram13_run : box21891_12_gram12_left.bind (run row21891Orientation.signs 3 0x543143214372) = box21891_12_gram13_run0 :=
  box21891_12_gram13_run0_eq

private def box21891_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram13_run0 0 0 1 2 (70848703931598) false).map Grid.toRows)
private def box21891_12_gram13_left : Option (Grid 12) := box21891_12_gram13_leftRows.map Grid.ofRows
private theorem box21891_12_gram13_left_eq : splitChild? row21891Orientation.signs box21891_12_gram13_run0 0 0 1 2 (70848703931598) false = box21891_12_gram13_left := by decide +kernel

private def box21891_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram13_run0 0 0 1 2 (70848703931598) true).map Grid.toRows)
private def box21891_12_gram13_right : Option (Grid 12) := box21891_12_gram13_rightRows.map Grid.ofRows
private theorem box21891_12_gram13_right_eq : splitChild? row21891Orientation.signs box21891_12_gram13_run0 0 0 1 2 (70848703931598) true = box21891_12_gram13_right := by decide +kernel

private def box21891_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram13_left.bind (run row21891Orientation.signs 2 0x52105021))).map Grid.toRows)
private def box21891_12_gram14_run0 : Option (Grid 12) := box21891_12_gram14_run0Rows.map Grid.ofRows
private theorem box21891_12_gram14_run0_eq : (box21891_12_gram13_left.bind (run row21891Orientation.signs 2 0x52105021)) = box21891_12_gram14_run0 := by decide +kernel

private theorem box21891_12_gram14_run : box21891_12_gram13_left.bind (run row21891Orientation.signs 2 0x52105021) = box21891_12_gram14_run0 :=
  box21891_12_gram14_run0_eq

def box21891_12_gram14 : Tree 12 := .close 2 0x52105021
private theorem box21891_12_gram14_checked : box21891_12_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram14_run (by decide +kernel)

private def box21891_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram13_right.bind (run row21891Orientation.signs 4 0xa051a14240314321))).map Grid.toRows)
private def box21891_12_gram15_run0 : Option (Grid 12) := box21891_12_gram15_run0Rows.map Grid.ofRows
private theorem box21891_12_gram15_run0_eq : (box21891_12_gram13_right.bind (run row21891Orientation.signs 4 0xa051a14240314321)) = box21891_12_gram15_run0 := by decide +kernel

private theorem box21891_12_gram15_run : box21891_12_gram13_right.bind (run row21891Orientation.signs 4 0xa051a14240314321) = box21891_12_gram15_run0 :=
  box21891_12_gram15_run0_eq

private def box21891_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram15_run0 0 0 2 4 (-96511716115454) false).map Grid.toRows)
private def box21891_12_gram15_left : Option (Grid 12) := box21891_12_gram15_leftRows.map Grid.ofRows
private theorem box21891_12_gram15_left_eq : splitChild? row21891Orientation.signs box21891_12_gram15_run0 0 0 2 4 (-96511716115454) false = box21891_12_gram15_left := by decide +kernel

private def box21891_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram15_run0 0 0 2 4 (-96511716115454) true).map Grid.toRows)
private def box21891_12_gram15_right : Option (Grid 12) := box21891_12_gram15_rightRows.map Grid.ofRows
private theorem box21891_12_gram15_right_eq : splitChild? row21891Orientation.signs box21891_12_gram15_run0 0 0 2 4 (-96511716115454) true = box21891_12_gram15_right := by decide +kernel

private def box21891_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram15_left.bind (run row21891Orientation.signs 15 0xb6a9a9409764a051a9609460617260727642a1427142a04270424021a240))).map Grid.toRows)
private def box21891_12_gram16_run0 : Option (Grid 12) := box21891_12_gram16_run0Rows.map Grid.ofRows
private theorem box21891_12_gram16_run0_eq : (box21891_12_gram15_left.bind (run row21891Orientation.signs 15 0xb6a9a9409764a051a9609460617260727642a1427142a04270424021a240)) = box21891_12_gram16_run0 := by decide +kernel

private theorem box21891_12_gram16_run : box21891_12_gram15_left.bind (run row21891Orientation.signs 15 0xb6a9a9409764a051a9609460617260727642a1427142a04270424021a240) = box21891_12_gram16_run0 :=
  box21891_12_gram16_run0_eq

private def box21891_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram16_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21891_12_gram16_left : Option (Grid 12) := box21891_12_gram16_leftRows.map Grid.ofRows
private theorem box21891_12_gram16_left_eq : splitChild? row21891Orientation.signs box21891_12_gram16_run0 0 0 1 2 (78468453228342) false = box21891_12_gram16_left := by decide +kernel

private def box21891_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram16_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21891_12_gram16_right : Option (Grid 12) := box21891_12_gram16_rightRows.map Grid.ofRows
private theorem box21891_12_gram16_right_eq : splitChild? row21891Orientation.signs box21891_12_gram16_run0 0 0 1 2 (78468453228342) true = box21891_12_gram16_right := by decide +kernel

private def box21891_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram16_left.bind (run row21891Orientation.signs 32 0x21a8a8b6b690b0a6b0868693b083b3a28032987186718271a32198baa8b9b6a9b2a6a674b283a2539143b3a263729762a832a732813298718271a3217321a96097609460b2a6a6747164a754a354a1548693a2539243914390436372607261427042a73275325421a32173215321432140213210))).map Grid.toRows)
private def box21891_12_gram17_run0 : Option (Grid 12) := box21891_12_gram17_run0Rows.map Grid.ofRows
private theorem box21891_12_gram17_run0_eq : (box21891_12_gram16_left.bind (run row21891Orientation.signs 32 0x21a8a8b6b690b0a6b0868693b083b3a28032987186718271a32198baa8b9b6a9b2a6a674b283a2539143b3a263729762a832a732813298718271a3217321a96097609460b2a6a6747164a754a354a1548693a2539243914390436372607261427042a73275325421a32173215321432140213210)) = box21891_12_gram17_run0 := by decide +kernel

private def box21891_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram17_run0.bind (run row21891Orientation.signs 26 0x21a8a8b6b690b0a6b0868693b083b3a28032987186718271a32198baa8b9b6a9b2a6a674b283a2539143b3a263729762a832a732))).map Grid.toRows)
private def box21891_12_gram17_run32 : Option (Grid 12) := box21891_12_gram17_run32Rows.map Grid.ofRows
private theorem box21891_12_gram17_run32_eq : (box21891_12_gram17_run0.bind (run row21891Orientation.signs 26 0x21a8a8b6b690b0a6b0868693b083b3a28032987186718271a32198baa8b9b6a9b2a6a674b283a2539143b3a263729762a832a732)) = box21891_12_gram17_run32 := by decide +kernel

private theorem box21891_12_gram17_run : box21891_12_gram16_left.bind (run row21891Orientation.signs 58 0x21a8a8b6b690b0a6b0868693b083b3a28032987186718271a32198baa8b9b6a9b2a6a674b283a2539143b3a263729762a832a732813298718271a3217321a96097609460b2a6a6747164a754a354a1548693a2539243914390436372607261427042a73275325421a32173215321432140213210) = box21891_12_gram17_run32 :=
  run_from_eq row21891Orientation.signs 32 26 0x21a8a8b6b690b0a6b0868693b083b3a28032987186718271a32198baa8b9b6a9b2a6a674b283a2539143b3a263729762a832a732813298718271a3217321a96097609460b2a6a6747164a754a354a1548693a2539243914390436372607261427042a73275325421a32173215321432140213210 box21891_12_gram17_run0_eq (box21891_12_gram17_run32_eq)

def box21891_12_gram17 : Tree 12 := .close 58 0x21a8a8b6b690b0a6b0868693b083b3a28032987186718271a32198baa8b9b6a9b2a6a674b283a2539143b3a263729762a832a732813298718271a3217321a96097609460b2a6a6747164a754a354a1548693a2539243914390436372607261427042a73275325421a32173215321432140213210
private theorem box21891_12_gram17_checked : box21891_12_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram17_run (by decide +kernel)

private def box21891_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram16_right.bind (run row21891Orientation.signs 32 0xb2a4b283a253b3a2a382b321b490b2a8a8b6b2a6b0a6b186b08686938671a821b69098baa8b9b0a6b086b1a5a6748693b283b083a253b3a2a73281328032987186718271a051a821a321a96097609460b2a6a6747164a75486939163a25363726072a342a14261427042a732753281328271a05140315421a32173215321432150213210))).map Grid.toRows)
private def box21891_12_gram18_run0 : Option (Grid 12) := box21891_12_gram18_run0Rows.map Grid.ofRows
private theorem box21891_12_gram18_run0_eq : (box21891_12_gram16_right.bind (run row21891Orientation.signs 32 0xb2a4b283a253b3a2a382b321b490b2a8a8b6b2a6b0a6b186b08686938671a821b69098baa8b9b0a6b086b1a5a6748693b283b083a253b3a2a73281328032987186718271a051a821a321a96097609460b2a6a6747164a75486939163a25363726072a342a14261427042a732753281328271a05140315421a32173215321432150213210)) = box21891_12_gram18_run0 := by decide +kernel

private def box21891_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram18_run0.bind (run row21891Orientation.signs 32 0xb2a4b283a253b3a2a382b321b490b2a8a8b6b2a6b0a6b186b08686938671a821b69098baa8b9b0a6b086b1a5a6748693b283b083a253b3a2a73281328032987186718271))).map Grid.toRows)
private def box21891_12_gram18_run32 : Option (Grid 12) := box21891_12_gram18_run32Rows.map Grid.ofRows
private theorem box21891_12_gram18_run32_eq : (box21891_12_gram18_run0.bind (run row21891Orientation.signs 32 0xb2a4b283a253b3a2a382b321b490b2a8a8b6b2a6b0a6b186b08686938671a821b69098baa8b9b0a6b086b1a5a6748693b283b083a253b3a2a73281328032987186718271)) = box21891_12_gram18_run32 := by decide +kernel

private def box21891_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram18_run32.bind (run row21891Orientation.signs 2 0xb2a4b283))).map Grid.toRows)
private def box21891_12_gram18_run64 : Option (Grid 12) := box21891_12_gram18_run64Rows.map Grid.ofRows
private theorem box21891_12_gram18_run64_eq : (box21891_12_gram18_run32.bind (run row21891Orientation.signs 2 0xb2a4b283)) = box21891_12_gram18_run64 := by decide +kernel

private theorem box21891_12_gram18_run : box21891_12_gram16_right.bind (run row21891Orientation.signs 66 0xb2a4b283a253b3a2a382b321b490b2a8a8b6b2a6b0a6b186b08686938671a821b69098baa8b9b0a6b086b1a5a6748693b283b083a253b3a2a73281328032987186718271a051a821a321a96097609460b2a6a6747164a75486939163a25363726072a342a14261427042a732753281328271a05140315421a32173215321432150213210) = box21891_12_gram18_run64 :=
  run_from_eq row21891Orientation.signs 32 34 0xb2a4b283a253b3a2a382b321b490b2a8a8b6b2a6b0a6b186b08686938671a821b69098baa8b9b0a6b086b1a5a6748693b283b083a253b3a2a73281328032987186718271a051a821a321a96097609460b2a6a6747164a75486939163a25363726072a342a14261427042a732753281328271a05140315421a32173215321432150213210 box21891_12_gram18_run0_eq (run_from_eq row21891Orientation.signs 32 2 0xb2a4b283a253b3a2a382b321b490b2a8a8b6b2a6b0a6b186b08686938671a821b69098baa8b9b0a6b086b1a5a6748693b283b083a253b3a2a73281328032987186718271 box21891_12_gram18_run32_eq (box21891_12_gram18_run64_eq))

def box21891_12_gram18 : Tree 12 := .close 66 0xb2a4b283a253b3a2a382b321b490b2a8a8b6b2a6b0a6b186b08686938671a821b69098baa8b9b0a6b086b1a5a6748693b283b083a253b3a2a73281328032987186718271a051a821a321a96097609460b2a6a6747164a75486939163a25363726072a342a14261427042a732753281328271a05140315421a32173215321432150213210
private theorem box21891_12_gram18_checked : box21891_12_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram18_run (by decide +kernel)

def box21891_12_gram16 : Tree 12 := .split 15 0xb6a9a9409764a051a9609460617260727642a1427142a04270424021a240 1 2 (78468453228342) box21891_12_gram17 box21891_12_gram18
private theorem box21891_12_gram16_checked : box21891_12_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram16_run box21891_12_gram16_left_eq box21891_12_gram16_right_eq box21891_12_gram17_checked box21891_12_gram18_checked

private def box21891_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram15_right.bind (run row21891Orientation.signs 9 0x976292439460926061726072764270424021))).map Grid.toRows)
private def box21891_12_gram19_run0 : Option (Grid 12) := box21891_12_gram19_run0Rows.map Grid.ofRows
private theorem box21891_12_gram19_run0_eq : (box21891_12_gram15_right.bind (run row21891Orientation.signs 9 0x976292439460926061726072764270424021)) = box21891_12_gram19_run0 := by decide +kernel

private theorem box21891_12_gram19_run : box21891_12_gram15_right.bind (run row21891Orientation.signs 9 0x976292439460926061726072764270424021) = box21891_12_gram19_run0 :=
  box21891_12_gram19_run0_eq

private def box21891_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram19_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21891_12_gram19_left : Option (Grid 12) := box21891_12_gram19_leftRows.map Grid.ofRows
private theorem box21891_12_gram19_left_eq : splitChild? row21891Orientation.signs box21891_12_gram19_run0 0 0 1 2 (78468453228342) false = box21891_12_gram19_left := by decide +kernel

private def box21891_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram19_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21891_12_gram19_right : Option (Grid 12) := box21891_12_gram19_rightRows.map Grid.ofRows
private theorem box21891_12_gram19_right_eq : splitChild? row21891Orientation.signs box21891_12_gram19_run0 0 0 1 2 (78468453228342) true = box21891_12_gram19_right := by decide +kernel

private def box21891_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram19_left.bind (run row21891Orientation.signs 32 0xa85185baa8b9b5a9a9b8b598b586869381939583987198baa8b9b6a99762a8328532813298718671a321a940924098baa8b9b5a69764a2539543914386729762a83298718271a051a321a96097609460a640a2407164a354a154a054924391439043654263426142a341542153214321502140213210))).map Grid.toRows)
private def box21891_12_gram20_run0 : Option (Grid 12) := box21891_12_gram20_run0Rows.map Grid.ofRows
private theorem box21891_12_gram20_run0_eq : (box21891_12_gram19_left.bind (run row21891Orientation.signs 32 0xa85185baa8b9b5a9a9b8b598b586869381939583987198baa8b9b6a99762a8328532813298718671a321a940924098baa8b9b5a69764a2539543914386729762a83298718271a051a321a96097609460a640a2407164a354a154a054924391439043654263426142a341542153214321502140213210)) = box21891_12_gram20_run0 := by decide +kernel

private def box21891_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram20_run0.bind (run row21891Orientation.signs 27 0xa85185baa8b9b5a9a9b8b598b586869381939583987198baa8b9b6a99762a8328532813298718671a321a940924098baa8b9b5a69764))).map Grid.toRows)
private def box21891_12_gram20_run32 : Option (Grid 12) := box21891_12_gram20_run32Rows.map Grid.ofRows
private theorem box21891_12_gram20_run32_eq : (box21891_12_gram20_run0.bind (run row21891Orientation.signs 27 0xa85185baa8b9b5a9a9b8b598b586869381939583987198baa8b9b6a99762a8328532813298718671a321a940924098baa8b9b5a69764)) = box21891_12_gram20_run32 := by decide +kernel

private theorem box21891_12_gram20_run : box21891_12_gram19_left.bind (run row21891Orientation.signs 59 0xa85185baa8b9b5a9a9b8b598b586869381939583987198baa8b9b6a99762a8328532813298718671a321a940924098baa8b9b5a69764a2539543914386729762a83298718271a051a321a96097609460a640a2407164a354a154a054924391439043654263426142a341542153214321502140213210) = box21891_12_gram20_run32 :=
  run_from_eq row21891Orientation.signs 32 27 0xa85185baa8b9b5a9a9b8b598b586869381939583987198baa8b9b6a99762a8328532813298718671a321a940924098baa8b9b5a69764a2539543914386729762a83298718271a051a321a96097609460a640a2407164a354a154a054924391439043654263426142a341542153214321502140213210 box21891_12_gram20_run0_eq (box21891_12_gram20_run32_eq)

def box21891_12_gram20 : Tree 12 := .close 59 0xa85185baa8b9b5a9a9b8b598b586869381939583987198baa8b9b6a99762a8328532813298718671a321a940924098baa8b9b5a69764a2539543914386729762a83298718271a051a321a96097609460a640a2407164a354a154a054924391439043654263426142a341542153214321502140213210
private theorem box21891_12_gram20_checked : box21891_12_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram20_run (by decide +kernel)

private def box21891_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram19_right.bind (run row21891Orientation.signs 32 0xb6a9b283b3a2a732853280328271a940b5a6b283a253b3a27532813282719460a354a054b283a2539043a342714281328271a3415421732153214321502140213210))).map Grid.toRows)
private def box21891_12_gram21_run0 : Option (Grid 12) := box21891_12_gram21_run0Rows.map Grid.ofRows
private theorem box21891_12_gram21_run0_eq : (box21891_12_gram19_right.bind (run row21891Orientation.signs 32 0xb6a9b283b3a2a732853280328271a940b5a6b283a253b3a27532813282719460a354a054b283a2539043a342714281328271a3415421732153214321502140213210)) = box21891_12_gram21_run0 := by decide +kernel

private def box21891_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram21_run0.bind (run row21891Orientation.signs 1 0xb6a9))).map Grid.toRows)
private def box21891_12_gram21_run32 : Option (Grid 12) := box21891_12_gram21_run32Rows.map Grid.ofRows
private theorem box21891_12_gram21_run32_eq : (box21891_12_gram21_run0.bind (run row21891Orientation.signs 1 0xb6a9)) = box21891_12_gram21_run32 := by decide +kernel

private theorem box21891_12_gram21_run : box21891_12_gram19_right.bind (run row21891Orientation.signs 33 0xb6a9b283b3a2a732853280328271a940b5a6b283a253b3a27532813282719460a354a054b283a2539043a342714281328271a3415421732153214321502140213210) = box21891_12_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 1 0xb6a9b283b3a2a732853280328271a940b5a6b283a253b3a27532813282719460a354a054b283a2539043a342714281328271a3415421732153214321502140213210 box21891_12_gram21_run0_eq (box21891_12_gram21_run32_eq)

private def box21891_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram21_run32 0 0 2 4 (-91517176498955) false).map Grid.toRows)
private def box21891_12_gram21_left : Option (Grid 12) := box21891_12_gram21_leftRows.map Grid.ofRows
private theorem box21891_12_gram21_left_eq : splitChild? row21891Orientation.signs box21891_12_gram21_run32 0 0 2 4 (-91517176498955) false = box21891_12_gram21_left := by decide +kernel

private def box21891_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram21_run32 0 0 2 4 (-91517176498955) true).map Grid.toRows)
private def box21891_12_gram21_right : Option (Grid 12) := box21891_12_gram21_rightRows.map Grid.ofRows
private theorem box21891_12_gram21_right_eq : splitChild? row21891Orientation.signs box21891_12_gram21_run32 0 0 2 4 (-91517176498955) true = box21891_12_gram21_right := by decide +kernel

private def box21891_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram21_left.bind (run row21891Orientation.signs 24 0x21a8a8b6a674a253a73286718271b690b0a6a6747164a754a154a054b083b3a2867260727642a3426142a04270425421))).map Grid.toRows)
private def box21891_12_gram22_run0 : Option (Grid 12) := box21891_12_gram22_run0Rows.map Grid.ofRows
private theorem box21891_12_gram22_run0_eq : (box21891_12_gram21_left.bind (run row21891Orientation.signs 24 0x21a8a8b6a674a253a73286718271b690b0a6a6747164a754a154a054b083b3a2867260727642a3426142a04270425421)) = box21891_12_gram22_run0 := by decide +kernel

private theorem box21891_12_gram22_run : box21891_12_gram21_left.bind (run row21891Orientation.signs 24 0x21a8a8b6a674a253a73286718271b690b0a6a6747164a754a154a054b083b3a2867260727642a3426142a04270425421) = box21891_12_gram22_run0 :=
  box21891_12_gram22_run0_eq

def box21891_12_gram22 : Tree 12 := .close 24 0x21a8a8b6a674a253a73286718271b690b0a6a6747164a754a154a054b083b3a2867260727642a3426142a04270425421
private theorem box21891_12_gram22_checked : box21891_12_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram22_run (by decide +kernel)

private def box21891_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram21_right.bind (run row21891Orientation.signs 29 0x21a8a8b6a25386718271b690b0a6b065a674a754a354a154a054b583b0839043b3a286726572607276426542a342714261427042542143214021))).map Grid.toRows)
private def box21891_12_gram23_run0 : Option (Grid 12) := box21891_12_gram23_run0Rows.map Grid.ofRows
private theorem box21891_12_gram23_run0_eq : (box21891_12_gram21_right.bind (run row21891Orientation.signs 29 0x21a8a8b6a25386718271b690b0a6b065a674a754a354a154a054b583b0839043b3a286726572607276426542a342714261427042542143214021)) = box21891_12_gram23_run0 := by decide +kernel

private theorem box21891_12_gram23_run : box21891_12_gram21_right.bind (run row21891Orientation.signs 29 0x21a8a8b6a25386718271b690b0a6b065a674a754a354a154a054b583b0839043b3a286726572607276426542a342714261427042542143214021) = box21891_12_gram23_run0 :=
  box21891_12_gram23_run0_eq

def box21891_12_gram23 : Tree 12 := .close 29 0x21a8a8b6a25386718271b690b0a6b065a674a754a354a154a054b583b0839043b3a286726572607276426542a342714261427042542143214021
private theorem box21891_12_gram23_checked : box21891_12_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram23_run (by decide +kernel)

def box21891_12_gram21 : Tree 12 := .split 33 0xb6a9b283b3a2a732853280328271a940b5a6b283a253b3a27532813282719460a354a054b283a2539043a342714281328271a3415421732153214321502140213210 2 4 (-91517176498955) box21891_12_gram22 box21891_12_gram23
private theorem box21891_12_gram21_checked : box21891_12_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram21_run box21891_12_gram21_left_eq box21891_12_gram21_right_eq box21891_12_gram22_checked box21891_12_gram23_checked

def box21891_12_gram19 : Tree 12 := .split 9 0x976292439460926061726072764270424021 1 2 (78468453228342) box21891_12_gram20 box21891_12_gram21
private theorem box21891_12_gram19_checked : box21891_12_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram19_run box21891_12_gram19_left_eq box21891_12_gram19_right_eq box21891_12_gram20_checked box21891_12_gram21_checked

def box21891_12_gram15 : Tree 12 := .split 4 0xa051a14240314321 2 4 (-96511716115454) box21891_12_gram16 box21891_12_gram19
private theorem box21891_12_gram15_checked : box21891_12_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram15_run box21891_12_gram15_left_eq box21891_12_gram15_right_eq box21891_12_gram16_checked box21891_12_gram19_checked

def box21891_12_gram13 : Tree 12 := .split 3 0x543143214372 1 2 (70848703931598) box21891_12_gram14 box21891_12_gram15
private theorem box21891_12_gram13_checked : box21891_12_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram13_run box21891_12_gram13_left_eq box21891_12_gram13_right_eq box21891_12_gram14_checked box21891_12_gram15_checked

private def box21891_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321))).map Grid.toRows)
private def box21891_12_gram24_run0 : Option (Grid 12) := box21891_12_gram24_run0Rows.map Grid.ofRows
private theorem box21891_12_gram24_run0_eq : (box21891_12_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321)) = box21891_12_gram24_run0 := by decide +kernel

private theorem box21891_12_gram24_run : box21891_12_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321) = box21891_12_gram24_run0 :=
  box21891_12_gram24_run0_eq

private def box21891_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram24_run0 0 0 1 2 (70848703931598) false).map Grid.toRows)
private def box21891_12_gram24_left : Option (Grid 12) := box21891_12_gram24_leftRows.map Grid.ofRows
private theorem box21891_12_gram24_left_eq : splitChild? row21891Orientation.signs box21891_12_gram24_run0 0 0 1 2 (70848703931598) false = box21891_12_gram24_left := by decide +kernel

private def box21891_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram24_run0 0 0 1 2 (70848703931598) true).map Grid.toRows)
private def box21891_12_gram24_right : Option (Grid 12) := box21891_12_gram24_rightRows.map Grid.ofRows
private theorem box21891_12_gram24_right_eq : splitChild? row21891Orientation.signs box21891_12_gram24_run0 0 0 1 2 (70848703931598) true = box21891_12_gram24_right := by decide +kernel

private def box21891_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram24_left.bind (run row21891Orientation.signs 2 0x52105021))).map Grid.toRows)
private def box21891_12_gram25_run0 : Option (Grid 12) := box21891_12_gram25_run0Rows.map Grid.ofRows
private theorem box21891_12_gram25_run0_eq : (box21891_12_gram24_left.bind (run row21891Orientation.signs 2 0x52105021)) = box21891_12_gram25_run0 := by decide +kernel

private theorem box21891_12_gram25_run : box21891_12_gram24_left.bind (run row21891Orientation.signs 2 0x52105021) = box21891_12_gram25_run0 :=
  box21891_12_gram25_run0_eq

def box21891_12_gram25 : Tree 12 := .close 2 0x52105021
private theorem box21891_12_gram25_checked : box21891_12_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram25_run (by decide +kernel)

private def box21891_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram24_right.bind (run row21891Orientation.signs 3 0x6172a3413210))).map Grid.toRows)
private def box21891_12_gram26_run0 : Option (Grid 12) := box21891_12_gram26_run0Rows.map Grid.ofRows
private theorem box21891_12_gram26_run0_eq : (box21891_12_gram24_right.bind (run row21891Orientation.signs 3 0x6172a3413210)) = box21891_12_gram26_run0 := by decide +kernel

private theorem box21891_12_gram26_run : box21891_12_gram24_right.bind (run row21891Orientation.signs 3 0x6172a3413210) = box21891_12_gram26_run0 :=
  box21891_12_gram26_run0_eq

private def box21891_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram26_run0 0 0 2 4 (-76533557649456) false).map Grid.toRows)
private def box21891_12_gram26_left : Option (Grid 12) := box21891_12_gram26_leftRows.map Grid.ofRows
private theorem box21891_12_gram26_left_eq : splitChild? row21891Orientation.signs box21891_12_gram26_run0 0 0 2 4 (-76533557649456) false = box21891_12_gram26_left := by decide +kernel

private def box21891_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram26_run0 0 0 2 4 (-76533557649456) true).map Grid.toRows)
private def box21891_12_gram26_right : Option (Grid 12) := box21891_12_gram26_rightRows.map Grid.ofRows
private theorem box21891_12_gram26_right_eq : splitChild? row21891Orientation.signs box21891_12_gram26_run0 0 0 2 4 (-76533557649456) true = box21891_12_gram26_right := by decide +kernel

private def box21891_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram26_left.bind (run row21891Orientation.signs 13 0x94609043946090439460a0516072a14271427042405154214321))).map Grid.toRows)
private def box21891_12_gram27_run0 : Option (Grid 12) := box21891_12_gram27_run0Rows.map Grid.ofRows
private theorem box21891_12_gram27_run0_eq : (box21891_12_gram26_left.bind (run row21891Orientation.signs 13 0x94609043946090439460a0516072a14271427042405154214321)) = box21891_12_gram27_run0 := by decide +kernel

private theorem box21891_12_gram27_run : box21891_12_gram26_left.bind (run row21891Orientation.signs 13 0x94609043946090439460a0516072a14271427042405154214321) = box21891_12_gram27_run0 :=
  box21891_12_gram27_run0_eq

private def box21891_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram27_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21891_12_gram27_left : Option (Grid 12) := box21891_12_gram27_leftRows.map Grid.ofRows
private theorem box21891_12_gram27_left_eq : splitChild? row21891Orientation.signs box21891_12_gram27_run0 0 0 1 2 (78468453228342) false = box21891_12_gram27_left := by decide +kernel

private def box21891_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram27_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21891_12_gram27_right : Option (Grid 12) := box21891_12_gram27_rightRows.map Grid.ofRows
private theorem box21891_12_gram27_right_eq : splitChild? row21891Orientation.signs box21891_12_gram27_run0 0 0 1 2 (78468453228342) true = box21891_12_gram27_right := by decide +kernel

private def box21891_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram27_left.bind (run row21891Orientation.signs 32 0xa283a253a382a281a8b9a9b89871a94098baa8b9914397629871a8219460a940a240924098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a05492439043714281328271405154215321432150213210))).map Grid.toRows)
private def box21891_12_gram28_run0 : Option (Grid 12) := box21891_12_gram28_run0Rows.map Grid.ofRows
private theorem box21891_12_gram28_run0_eq : (box21891_12_gram27_left.bind (run row21891Orientation.signs 32 0xa283a253a382a281a8b9a9b89871a94098baa8b9914397629871a8219460a940a240924098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a05492439043714281328271405154215321432150213210)) = box21891_12_gram28_run0 := by decide +kernel

private def box21891_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram28_run0.bind (run row21891Orientation.signs 14 0xa283a253a382a281a8b9a9b89871a94098baa8b9914397629871a821))).map Grid.toRows)
private def box21891_12_gram28_run32 : Option (Grid 12) := box21891_12_gram28_run32Rows.map Grid.ofRows
private theorem box21891_12_gram28_run32_eq : (box21891_12_gram28_run0.bind (run row21891Orientation.signs 14 0xa283a253a382a281a8b9a9b89871a94098baa8b9914397629871a821)) = box21891_12_gram28_run32 := by decide +kernel

private theorem box21891_12_gram28_run : box21891_12_gram27_left.bind (run row21891Orientation.signs 46 0xa283a253a382a281a8b9a9b89871a94098baa8b9914397629871a8219460a940a240924098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a05492439043714281328271405154215321432150213210) = box21891_12_gram28_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0xa283a253a382a281a8b9a9b89871a94098baa8b9914397629871a8219460a940a240924098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a05492439043714281328271405154215321432150213210 box21891_12_gram28_run0_eq (box21891_12_gram28_run32_eq)

def box21891_12_gram28 : Tree 12 := .close 46 0xa283a253a382a281a8b9a9b89871a94098baa8b9914397629871a8219460a940a240924098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a05492439043714281328271405154215321432150213210
private theorem box21891_12_gram28_checked : box21891_12_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram28_run (by decide +kernel)

private def box21891_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram27_right.bind (run row21891Orientation.signs 32 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821b69098baa8b9b065b2839183b083b3a2813298718271a821b69098baa8b9b065b583b283b083b3a2976285328132803298718271a821a940a640a240924098bab6a9b2839143976281328271a051a8219460a940a2409240a354a154a0549243904363726542a342734271426142813282715421732153214321502140213210))).map Grid.toRows)
private def box21891_12_gram29_run0 : Option (Grid 12) := box21891_12_gram29_run0Rows.map Grid.ofRows
private theorem box21891_12_gram29_run0_eq : (box21891_12_gram27_right.bind (run row21891Orientation.signs 32 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821b69098baa8b9b065b2839183b083b3a2813298718271a821b69098baa8b9b065b583b283b083b3a2976285328132803298718271a821a940a640a240924098bab6a9b2839143976281328271a051a8219460a940a2409240a354a154a0549243904363726542a342734271426142813282715421732153214321502140213210)) = box21891_12_gram29_run0 := by decide +kernel

private def box21891_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram29_run0.bind (run row21891Orientation.signs 32 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821b69098baa8b9b065b2839183b083b3a2813298718271a821b69098baa8b9b065b583b283b083b3a2976285328132803298718271a821a940a640a240924098ba))).map Grid.toRows)
private def box21891_12_gram29_run32 : Option (Grid 12) := box21891_12_gram29_run32Rows.map Grid.ofRows
private theorem box21891_12_gram29_run32_eq : (box21891_12_gram29_run0.bind (run row21891Orientation.signs 32 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821b69098baa8b9b065b2839183b083b3a2813298718271a821b69098baa8b9b065b583b283b083b3a2976285328132803298718271a821a940a640a240924098ba)) = box21891_12_gram29_run32 := by decide +kernel

private def box21891_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram29_run32.bind (run row21891Orientation.signs 32 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821))).map Grid.toRows)
private def box21891_12_gram29_run64 : Option (Grid 12) := box21891_12_gram29_run64Rows.map Grid.ofRows
private theorem box21891_12_gram29_run64_eq : (box21891_12_gram29_run32.bind (run row21891Orientation.signs 32 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821)) = box21891_12_gram29_run64 := by decide +kernel

private def box21891_12_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram29_run64.bind (run row21891Orientation.signs 6 0xb2a4b274b764a253a382b781))).map Grid.toRows)
private def box21891_12_gram29_run96 : Option (Grid 12) := box21891_12_gram29_run96Rows.map Grid.ofRows
private theorem box21891_12_gram29_run96_eq : (box21891_12_gram29_run64.bind (run row21891Orientation.signs 6 0xb2a4b274b764a253a382b781)) = box21891_12_gram29_run96 := by decide +kernel

private theorem box21891_12_gram29_run : box21891_12_gram27_right.bind (run row21891Orientation.signs 102 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821b69098baa8b9b065b2839183b083b3a2813298718271a821b69098baa8b9b065b583b283b083b3a2976285328132803298718271a821a940a640a240924098bab6a9b2839143976281328271a051a8219460a940a2409240a354a154a0549243904363726542a342734271426142813282715421732153214321502140213210) = box21891_12_gram29_run96 :=
  run_from_eq row21891Orientation.signs 32 70 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821b69098baa8b9b065b2839183b083b3a2813298718271a821b69098baa8b9b065b583b283b083b3a2976285328132803298718271a821a940a640a240924098bab6a9b2839143976281328271a051a8219460a940a2409240a354a154a0549243904363726542a342734271426142813282715421732153214321502140213210 box21891_12_gram29_run0_eq (run_from_eq row21891Orientation.signs 32 38 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821b69098baa8b9b065b2839183b083b3a2813298718271a821b69098baa8b9b065b583b283b083b3a2976285328132803298718271a821a940a640a240924098ba box21891_12_gram29_run32_eq (run_from_eq row21891Orientation.signs 32 6 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821 box21891_12_gram29_run64_eq (box21891_12_gram29_run96_eq)))

def box21891_12_gram29 : Tree 12 := .close 102 0xb2a4b274b764a253a382b781a251b4a0b690b490a150a240a8b9a0b9a9b8a8b6b1a6b0a6b186b086869398718671b690869098baa8b9b0a9a9b8b0a6b1a5b065b5839183b083b3a29871a821b69098baa8b9b065b2839183b083b3a2813298718271a821b69098baa8b9b065b583b283b083b3a2976285328132803298718271a821a940a640a240924098bab6a9b2839143976281328271a051a8219460a940a2409240a354a154a0549243904363726542a342734271426142813282715421732153214321502140213210
private theorem box21891_12_gram29_checked : box21891_12_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram29_run (by decide +kernel)

def box21891_12_gram27 : Tree 12 := .split 13 0x94609043946090439460a0516072a14271427042405154214321 1 2 (78468453228342) box21891_12_gram28 box21891_12_gram29
private theorem box21891_12_gram27_checked : box21891_12_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram27_run box21891_12_gram27_left_eq box21891_12_gram27_right_eq box21891_12_gram28_checked box21891_12_gram29_checked

private def box21891_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram26_right.bind (run row21891Orientation.signs 20 0xb6a997629460a9409243904394609043a05194607164a154607276426142a0427042405154214321))).map Grid.toRows)
private def box21891_12_gram30_run0 : Option (Grid 12) := box21891_12_gram30_run0Rows.map Grid.ofRows
private theorem box21891_12_gram30_run0_eq : (box21891_12_gram26_right.bind (run row21891Orientation.signs 20 0xb6a997629460a9409243904394609043a05194607164a154607276426142a0427042405154214321)) = box21891_12_gram30_run0 := by decide +kernel

private theorem box21891_12_gram30_run : box21891_12_gram26_right.bind (run row21891Orientation.signs 20 0xb6a997629460a9409243904394609043a05194607164a154607276426142a0427042405154214321) = box21891_12_gram30_run0 :=
  box21891_12_gram30_run0_eq

private def box21891_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram30_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21891_12_gram30_left : Option (Grid 12) := box21891_12_gram30_leftRows.map Grid.ofRows
private theorem box21891_12_gram30_left_eq : splitChild? row21891Orientation.signs box21891_12_gram30_run0 0 0 1 2 (78468453228342) false = box21891_12_gram30_left := by decide +kernel

private def box21891_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram30_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21891_12_gram30_right : Option (Grid 12) := box21891_12_gram30_rightRows.map Grid.ofRows
private theorem box21891_12_gram30_right_eq : splitChild? row21891Orientation.signs box21891_12_gram30_run0 0 0 1 2 (78468453228342) true = box21891_12_gram30_right := by decide +kernel

private def box21891_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram30_left.bind (run row21891Orientation.signs 32 0xa18585a3a853a382a8b9853298718271a940a24098baa8b9914390439762813298718271a051a82197609460a940a24092407164a354a154a0549243914390436072614270428271405154215321432150213210))).map Grid.toRows)
private def box21891_12_gram31_run0 : Option (Grid 12) := box21891_12_gram31_run0Rows.map Grid.ofRows
private theorem box21891_12_gram31_run0_eq : (box21891_12_gram30_left.bind (run row21891Orientation.signs 32 0xa18585a3a853a382a8b9853298718271a940a24098baa8b9914390439762813298718271a051a82197609460a940a24092407164a354a154a0549243914390436072614270428271405154215321432150213210)) = box21891_12_gram31_run0 := by decide +kernel

private def box21891_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram31_run0.bind (run row21891Orientation.signs 10 0xa18585a3a853a382a8b9853298718271a940a240))).map Grid.toRows)
private def box21891_12_gram31_run32 : Option (Grid 12) := box21891_12_gram31_run32Rows.map Grid.ofRows
private theorem box21891_12_gram31_run32_eq : (box21891_12_gram31_run0.bind (run row21891Orientation.signs 10 0xa18585a3a853a382a8b9853298718271a940a240)) = box21891_12_gram31_run32 := by decide +kernel

private theorem box21891_12_gram31_run : box21891_12_gram30_left.bind (run row21891Orientation.signs 42 0xa18585a3a853a382a8b9853298718271a940a24098baa8b9914390439762813298718271a051a82197609460a940a24092407164a354a154a0549243914390436072614270428271405154215321432150213210) = box21891_12_gram31_run32 :=
  run_from_eq row21891Orientation.signs 32 10 0xa18585a3a853a382a8b9853298718271a940a24098baa8b9914390439762813298718271a051a82197609460a940a24092407164a354a154a0549243914390436072614270428271405154215321432150213210 box21891_12_gram31_run0_eq (box21891_12_gram31_run32_eq)

def box21891_12_gram31 : Tree 12 := .close 42 0xa18585a3a853a382a8b9853298718271a940a24098baa8b9914390439762813298718271a051a82197609460a940a24092407164a354a154a0549243914390436072614270428271405154215321432150213210
private theorem box21891_12_gram31_checked : box21891_12_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram31_run (by decide +kernel)

private def box21891_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram30_right.bind (run row21891Orientation.signs 32 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098baa8b9a3b9a0b9b0a9a9b6b0a6b086b083b3a2976298718671a821b6909460a940a640a240924098ba8675b065b583b283b08391439043b3a26572976285327532813280328271a0516541a8219460a940a2409240b2967164a354a154a054b283924390436072a342734261427042813282714051542173215321432150213210))).map Grid.toRows)
private def box21891_12_gram32_run0 : Option (Grid 12) := box21891_12_gram32_run0Rows.map Grid.ofRows
private theorem box21891_12_gram32_run0_eq : (box21891_12_gram30_right.bind (run row21891Orientation.signs 32 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098baa8b9a3b9a0b9b0a9a9b6b0a6b086b083b3a2976298718671a821b6909460a940a640a240924098ba8675b065b583b283b08391439043b3a26572976285327532813280328271a0516541a8219460a940a2409240b2967164a354a154a054b283924390436072a342734261427042813282714051542173215321432150213210)) = box21891_12_gram32_run0 := by decide +kernel

private def box21891_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram32_run0.bind (run row21891Orientation.signs 32 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098baa8b9a3b9a0b9b0a9a9b6b0a6b086b083b3a2976298718671a821b6909460a940a640a240924098ba8675b065b583b283b08391439043b3a26572976285327532))).map Grid.toRows)
private def box21891_12_gram32_run32 : Option (Grid 12) := box21891_12_gram32_run32Rows.map Grid.ofRows
private theorem box21891_12_gram32_run32_eq : (box21891_12_gram32_run0.bind (run row21891Orientation.signs 32 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098baa8b9a3b9a0b9b0a9a9b6b0a6b086b083b3a2976298718671a821b6909460a940a640a240924098ba8675b065b583b283b08391439043b3a26572976285327532)) = box21891_12_gram32_run32 := by decide +kernel

private def box21891_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram32_run32.bind (run row21891Orientation.signs 14 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098ba))).map Grid.toRows)
private def box21891_12_gram32_run64 : Option (Grid 12) := box21891_12_gram32_run64Rows.map Grid.ofRows
private theorem box21891_12_gram32_run64_eq : (box21891_12_gram32_run32.bind (run row21891Orientation.signs 14 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098ba)) = box21891_12_gram32_run64 := by decide +kernel

private theorem box21891_12_gram32_run : box21891_12_gram30_right.bind (run row21891Orientation.signs 78 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098baa8b9a3b9a0b9b0a9a9b6b0a6b086b083b3a2976298718671a821b6909460a940a640a240924098ba8675b065b583b283b08391439043b3a26572976285327532813280328271a0516541a8219460a940a2409240b2967164a354a154a054b283924390436072a342734261427042813282714051542173215321432150213210) = box21891_12_gram32_run64 :=
  run_from_eq row21891Orientation.signs 32 46 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098baa8b9a3b9a0b9b0a9a9b6b0a6b086b083b3a2976298718671a821b6909460a940a640a240924098ba8675b065b583b283b08391439043b3a26572976285327532813280328271a0516541a8219460a940a2409240b2967164a354a154a054b283924390436072a342734261427042813282714051542173215321432150213210 box21891_12_gram32_run0_eq (run_from_eq row21891Orientation.signs 32 14 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098baa8b9a3b9a0b9b0a9a9b6b0a6b086b083b3a2976298718671a821b6909460a940a640a240924098ba8675b065b583b283b08391439043b3a26572976285327532 box21891_12_gram32_run32_eq (box21891_12_gram32_run64_eq))

def box21891_12_gram32 : Tree 12 := .close 78 0xb6858675b5a485a48493b583b3a29871b4a0b690b4908490b24098baa8b9a3b9a0b9b0a9a9b6b0a6b086b083b3a2976298718671a821b6909460a940a640a240924098ba8675b065b583b283b08391439043b3a26572976285327532813280328271a0516541a8219460a940a2409240b2967164a354a154a054b283924390436072a342734261427042813282714051542173215321432150213210
private theorem box21891_12_gram32_checked : box21891_12_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram32_run (by decide +kernel)

def box21891_12_gram30 : Tree 12 := .split 20 0xb6a997629460a9409243904394609043a05194607164a154607276426142a0427042405154214321 1 2 (78468453228342) box21891_12_gram31 box21891_12_gram32
private theorem box21891_12_gram30_checked : box21891_12_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram30_run box21891_12_gram30_left_eq box21891_12_gram30_right_eq box21891_12_gram31_checked box21891_12_gram32_checked

def box21891_12_gram26 : Tree 12 := .split 3 0x6172a3413210 2 4 (-76533557649456) box21891_12_gram27 box21891_12_gram30
private theorem box21891_12_gram26_checked : box21891_12_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram26_run box21891_12_gram26_left_eq box21891_12_gram26_right_eq box21891_12_gram27_checked box21891_12_gram30_checked

def box21891_12_gram24 : Tree 12 := .split 3 0x764254314321 1 2 (70848703931598) box21891_12_gram25 box21891_12_gram26
private theorem box21891_12_gram24_checked : box21891_12_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram24_run box21891_12_gram24_left_eq box21891_12_gram24_right_eq box21891_12_gram25_checked box21891_12_gram26_checked

def box21891_12_gram12 : Tree 12 := .split 13 0x3210215353213210215353213210215370515321502121533251 2 4 (-86522636882455) box21891_12_gram13 box21891_12_gram24
theorem box21891_12_gram12_checked : box21891_12_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram12_run box21891_12_gram12_left_eq box21891_12_gram12_right_eq box21891_12_gram13_checked box21891_12_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
