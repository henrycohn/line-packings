module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box11.Bounds

/-! # Gram checks for row 21891 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram11_left.bind (run row21891Orientation.signs 12 0x215370325321321021535321321021535321321021533210))).map Grid.toRows)
private def box21891_11_gram12_run0 : Option (Grid 12) := box21891_11_gram12_run0Rows.map Grid.ofRows
private theorem box21891_11_gram12_run0_eq : (box21891_11_gram11_left.bind (run row21891Orientation.signs 12 0x215370325321321021535321321021535321321021533210)) = box21891_11_gram12_run0 := by decide +kernel

private theorem box21891_11_gram12_run : box21891_11_gram11_left.bind (run row21891Orientation.signs 12 0x215370325321321021535321321021535321321021533210) = box21891_11_gram12_run0 :=
  box21891_11_gram12_run0_eq

private def box21891_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram12_run0 0 0 2 4 (-86318618300132) false).map Grid.toRows)
private def box21891_11_gram12_left : Option (Grid 12) := box21891_11_gram12_leftRows.map Grid.ofRows
private theorem box21891_11_gram12_left_eq : splitChild? row21891Orientation.signs box21891_11_gram12_run0 0 0 2 4 (-86318618300132) false = box21891_11_gram12_left := by decide +kernel

private def box21891_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram12_run0 0 0 2 4 (-86318618300132) true).map Grid.toRows)
private def box21891_11_gram12_right : Option (Grid 12) := box21891_11_gram12_rightRows.map Grid.ofRows
private theorem box21891_11_gram12_right_eq : splitChild? row21891Orientation.signs box21891_11_gram12_run0 0 0 2 4 (-86318618300132) true = box21891_11_gram12_right := by decide +kernel

private def box21891_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram12_left.bind (run row21891Orientation.signs 7 0x5431403143214372764243515421))).map Grid.toRows)
private def box21891_11_gram13_run0 : Option (Grid 12) := box21891_11_gram13_run0Rows.map Grid.ofRows
private theorem box21891_11_gram13_run0_eq : (box21891_11_gram12_left.bind (run row21891Orientation.signs 7 0x5431403143214372764243515421)) = box21891_11_gram13_run0 := by decide +kernel

private theorem box21891_11_gram13_run : box21891_11_gram12_left.bind (run row21891Orientation.signs 7 0x5431403143214372764243515421) = box21891_11_gram13_run0 :=
  box21891_11_gram13_run0_eq

private def box21891_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram13_run0 0 0 1 2 (69992577481521) false).map Grid.toRows)
private def box21891_11_gram13_left : Option (Grid 12) := box21891_11_gram13_leftRows.map Grid.ofRows
private theorem box21891_11_gram13_left_eq : splitChild? row21891Orientation.signs box21891_11_gram13_run0 0 0 1 2 (69992577481521) false = box21891_11_gram13_left := by decide +kernel

private def box21891_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram13_run0 0 0 1 2 (69992577481521) true).map Grid.toRows)
private def box21891_11_gram13_right : Option (Grid 12) := box21891_11_gram13_rightRows.map Grid.ofRows
private theorem box21891_11_gram13_right_eq : splitChild? row21891Orientation.signs box21891_11_gram13_run0 0 0 1 2 (69992577481521) true = box21891_11_gram13_right := by decide +kernel

private def box21891_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram13_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_11_gram14_run0 : Option (Grid 12) := box21891_11_gram14_run0Rows.map Grid.ofRows
private theorem box21891_11_gram14_run0_eq : (box21891_11_gram13_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_11_gram14_run0 := by decide +kernel

private theorem box21891_11_gram14_run : box21891_11_gram13_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_11_gram14_run0 :=
  box21891_11_gram14_run0_eq

def box21891_11_gram14 : Tree 12 := .close 2 0x31203251
private theorem box21891_11_gram14_checked : box21891_11_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram14_run (by decide +kernel)

private def box21891_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram13_right.bind (run row21891Orientation.signs 6 0xa0516172a142714250213210))).map Grid.toRows)
private def box21891_11_gram15_run0 : Option (Grid 12) := box21891_11_gram15_run0Rows.map Grid.ofRows
private theorem box21891_11_gram15_run0_eq : (box21891_11_gram13_right.bind (run row21891Orientation.signs 6 0xa0516172a142714250213210)) = box21891_11_gram15_run0 := by decide +kernel

private theorem box21891_11_gram15_run : box21891_11_gram13_right.bind (run row21891Orientation.signs 6 0xa0516172a142714250213210) = box21891_11_gram15_run0 :=
  box21891_11_gram15_run0_eq

private def box21891_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram15_run0 0 0 2 4 (-96455726282638) false).map Grid.toRows)
private def box21891_11_gram15_left : Option (Grid 12) := box21891_11_gram15_leftRows.map Grid.ofRows
private theorem box21891_11_gram15_left_eq : splitChild? row21891Orientation.signs box21891_11_gram15_run0 0 0 2 4 (-96455726282638) false = box21891_11_gram15_left := by decide +kernel

private def box21891_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram15_run0 0 0 2 4 (-96455726282638) true).map Grid.toRows)
private def box21891_11_gram15_right : Option (Grid 12) := box21891_11_gram15_rightRows.map Grid.ofRows
private theorem box21891_11_gram15_right_eq : splitChild? row21891Orientation.signs box21891_11_gram15_run0 0 0 2 4 (-96455726282638) true = box21891_11_gram15_right := by decide +kernel

private def box21891_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram15_left.bind (run row21891Orientation.signs 14 0xb6a99764a253a321a9609460a64060727642a142a04270424021a240))).map Grid.toRows)
private def box21891_11_gram16_run0 : Option (Grid 12) := box21891_11_gram16_run0Rows.map Grid.ofRows
private theorem box21891_11_gram16_run0_eq : (box21891_11_gram15_left.bind (run row21891Orientation.signs 14 0xb6a99764a253a321a9609460a64060727642a142a04270424021a240)) = box21891_11_gram16_run0 := by decide +kernel

private theorem box21891_11_gram16_run : box21891_11_gram15_left.bind (run row21891Orientation.signs 14 0xb6a99764a253a321a9609460a64060727642a142a04270424021a240) = box21891_11_gram16_run0 :=
  box21891_11_gram16_run0_eq

private def box21891_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram16_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21891_11_gram16_left : Option (Grid 12) := box21891_11_gram16_leftRows.map Grid.ofRows
private theorem box21891_11_gram16_left_eq : splitChild? row21891Orientation.signs box21891_11_gram16_run0 0 0 1 2 (77626467017982) false = box21891_11_gram16_left := by decide +kernel

private def box21891_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram16_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21891_11_gram16_right : Option (Grid 12) := box21891_11_gram16_rightRows.map Grid.ofRows
private theorem box21891_11_gram16_right_eq : splitChild? row21891Orientation.signs box21891_11_gram16_run0 0 0 1 2 (77626467017982) true = box21891_11_gram16_right := by decide +kernel

private def box21891_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram16_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a83298718271a3219760a94098baa8b9a25391439762a832813298718271a3217021a960976094609260a6747164a754a354a154a054a253924391439043a34261427042a7327532542173215321432140213210))).map Grid.toRows)
private def box21891_11_gram17_run0 : Option (Grid 12) := box21891_11_gram17_run0Rows.map Grid.ofRows
private theorem box21891_11_gram17_run0_eq : (box21891_11_gram16_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a83298718271a3219760a94098baa8b9a25391439762a832813298718271a3217021a960976094609260a6747164a754a354a154a054a253924391439043a34261427042a7327532542173215321432140213210)) = box21891_11_gram17_run0 := by decide +kernel

private def box21891_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram17_run0.bind (run row21891Orientation.signs 13 0x98baa8b9a9b8a83298718271a3219760a94098baa8b9a2539143))).map Grid.toRows)
private def box21891_11_gram17_run32 : Option (Grid 12) := box21891_11_gram17_run32Rows.map Grid.ofRows
private theorem box21891_11_gram17_run32_eq : (box21891_11_gram17_run0.bind (run row21891Orientation.signs 13 0x98baa8b9a9b8a83298718271a3219760a94098baa8b9a2539143)) = box21891_11_gram17_run32 := by decide +kernel

private theorem box21891_11_gram17_run : box21891_11_gram16_left.bind (run row21891Orientation.signs 45 0x98baa8b9a9b8a83298718271a3219760a94098baa8b9a25391439762a832813298718271a3217021a960976094609260a6747164a754a354a154a054a253924391439043a34261427042a7327532542173215321432140213210) = box21891_11_gram17_run32 :=
  run_from_eq row21891Orientation.signs 32 13 0x98baa8b9a9b8a83298718271a3219760a94098baa8b9a25391439762a832813298718271a3217021a960976094609260a6747164a754a354a154a054a253924391439043a34261427042a7327532542173215321432140213210 box21891_11_gram17_run0_eq (box21891_11_gram17_run32_eq)

def box21891_11_gram17 : Tree 12 := .close 45 0x98baa8b9a9b8a83298718271a3219760a94098baa8b9a25391439762a832813298718271a3217021a960976094609260a6747164a754a354a154a054a253924391439043a34261427042a7327532542173215321432140213210
private theorem box21891_11_gram17_checked : box21891_11_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram17_run (by decide +kernel)

private def box21891_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram16_right.bind (run row21891Orientation.signs 32 0x21a8a8b68671b690b0a6b086a6748693b083a253b3a2a73281328032987186718271a051a3219760b2a6a6747164a75486939163a2536372a3426142a7327532542173215321432150213210))).map Grid.toRows)
private def box21891_11_gram18_run0 : Option (Grid 12) := box21891_11_gram18_run0Rows.map Grid.ofRows
private theorem box21891_11_gram18_run0_eq : (box21891_11_gram16_right.bind (run row21891Orientation.signs 32 0x21a8a8b68671b690b0a6b086a6748693b083a253b3a2a73281328032987186718271a051a3219760b2a6a6747164a75486939163a2536372a3426142a7327532542173215321432150213210)) = box21891_11_gram18_run0 := by decide +kernel

private def box21891_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram18_run0.bind (run row21891Orientation.signs 6 0x21a8a8b68671b690b0a6b086))).map Grid.toRows)
private def box21891_11_gram18_run32 : Option (Grid 12) := box21891_11_gram18_run32Rows.map Grid.ofRows
private theorem box21891_11_gram18_run32_eq : (box21891_11_gram18_run0.bind (run row21891Orientation.signs 6 0x21a8a8b68671b690b0a6b086)) = box21891_11_gram18_run32 := by decide +kernel

private theorem box21891_11_gram18_run : box21891_11_gram16_right.bind (run row21891Orientation.signs 38 0x21a8a8b68671b690b0a6b086a6748693b083a253b3a2a73281328032987186718271a051a3219760b2a6a6747164a75486939163a2536372a3426142a7327532542173215321432150213210) = box21891_11_gram18_run32 :=
  run_from_eq row21891Orientation.signs 32 6 0x21a8a8b68671b690b0a6b086a6748693b083a253b3a2a73281328032987186718271a051a3219760b2a6a6747164a75486939163a2536372a3426142a7327532542173215321432150213210 box21891_11_gram18_run0_eq (box21891_11_gram18_run32_eq)

def box21891_11_gram18 : Tree 12 := .close 38 0x21a8a8b68671b690b0a6b086a6748693b083a253b3a2a73281328032987186718271a051a3219760b2a6a6747164a75486939163a2536372a3426142a7327532542173215321432150213210
private theorem box21891_11_gram18_checked : box21891_11_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram18_run (by decide +kernel)

def box21891_11_gram16 : Tree 12 := .split 14 0xb6a99764a253a321a9609460a64060727642a142a04270424021a240 1 2 (77626467017982) box21891_11_gram17 box21891_11_gram18
private theorem box21891_11_gram16_checked : box21891_11_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram16_run box21891_11_gram16_left_eq box21891_11_gram16_right_eq box21891_11_gram17_checked box21891_11_gram18_checked

private def box21891_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram15_right.bind (run row21891Orientation.signs 13 0x976294609243904394607164607276426142a042704243214021))).map Grid.toRows)
private def box21891_11_gram19_run0 : Option (Grid 12) := box21891_11_gram19_run0Rows.map Grid.ofRows
private theorem box21891_11_gram19_run0_eq : (box21891_11_gram15_right.bind (run row21891Orientation.signs 13 0x976294609243904394607164607276426142a042704243214021)) = box21891_11_gram19_run0 := by decide +kernel

private theorem box21891_11_gram19_run : box21891_11_gram15_right.bind (run row21891Orientation.signs 13 0x976294609243904394607164607276426142a042704243214021) = box21891_11_gram19_run0 :=
  box21891_11_gram19_run0_eq

private def box21891_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram19_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21891_11_gram19_left : Option (Grid 12) := box21891_11_gram19_leftRows.map Grid.ofRows
private theorem box21891_11_gram19_left_eq : splitChild? row21891Orientation.signs box21891_11_gram19_run0 0 0 1 2 (77626467017982) false = box21891_11_gram19_left := by decide +kernel

private def box21891_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram19_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21891_11_gram19_right : Option (Grid 12) := box21891_11_gram19_rightRows.map Grid.ofRows
private theorem box21891_11_gram19_right_eq : splitChild? row21891Orientation.signs box21891_11_gram19_run0 0 0 1 2 (77626467017982) true = box21891_11_gram19_right := by decide +kernel

private def box21891_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram19_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a83298718271a94098baa8b99764a2539143a832813298718271a321a96097609460a640a2407164a354a154a0549143904361427042a34154215321432140213210))).map Grid.toRows)
private def box21891_11_gram20_run0 : Option (Grid 12) := box21891_11_gram20_run0Rows.map Grid.ofRows
private theorem box21891_11_gram20_run0_eq : (box21891_11_gram19_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a83298718271a94098baa8b99764a2539143a832813298718271a321a96097609460a640a2407164a354a154a0549143904361427042a34154215321432140213210)) = box21891_11_gram20_run0 := by decide +kernel

private def box21891_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram20_run0.bind (run row21891Orientation.signs 4 0x98baa8b9a9b8a832))).map Grid.toRows)
private def box21891_11_gram20_run32 : Option (Grid 12) := box21891_11_gram20_run32Rows.map Grid.ofRows
private theorem box21891_11_gram20_run32_eq : (box21891_11_gram20_run0.bind (run row21891Orientation.signs 4 0x98baa8b9a9b8a832)) = box21891_11_gram20_run32 := by decide +kernel

private theorem box21891_11_gram20_run : box21891_11_gram19_left.bind (run row21891Orientation.signs 36 0x98baa8b9a9b8a83298718271a94098baa8b99764a2539143a832813298718271a321a96097609460a640a2407164a354a154a0549143904361427042a34154215321432140213210) = box21891_11_gram20_run32 :=
  run_from_eq row21891Orientation.signs 32 4 0x98baa8b9a9b8a83298718271a94098baa8b99764a2539143a832813298718271a321a96097609460a640a2407164a354a154a0549143904361427042a34154215321432140213210 box21891_11_gram20_run0_eq (box21891_11_gram20_run32_eq)

def box21891_11_gram20 : Tree 12 := .close 36 0x98baa8b9a9b8a83298718271a94098baa8b99764a2539143a832813298718271a321a96097609460a640a2407164a354a154a0549143904361427042a34154215321432140213210
private theorem box21891_11_gram20_checked : box21891_11_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram20_run (by decide +kernel)

private def box21891_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram19_right.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183b0839083b3a298718671a82198baa8b997628132803298718271a821a940924098baa8b9b6a9a674b283a2539143b3a286729762813298718271a051a821a96097609460a940b2967164a754a354a154a054b283a753a2539243914390436372a3427342a14261427042753281328271a3415421732153214321502140213210))).map Grid.toRows)
private def box21891_11_gram21_run0 : Option (Grid 12) := box21891_11_gram21_run0Rows.map Grid.ofRows
private theorem box21891_11_gram21_run0_eq : (box21891_11_gram19_right.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183b0839083b3a298718671a82198baa8b997628132803298718271a821a940924098baa8b9b6a9a674b283a2539143b3a286729762813298718271a051a821a96097609460a940b2967164a754a354a154a054b283a753a2539243914390436372a3427342a14261427042753281328271a3415421732153214321502140213210)) = box21891_11_gram21_run0 := by decide +kernel

private def box21891_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram21_run0.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183b0839083b3a298718671a82198baa8b997628132803298718271a821a940924098baa8b9b6a9a674b283a2539143b3a286729762813298718271a051a821a960))).map Grid.toRows)
private def box21891_11_gram21_run32 : Option (Grid 12) := box21891_11_gram21_run32Rows.map Grid.ofRows
private theorem box21891_11_gram21_run32_eq : (box21891_11_gram21_run0.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183b0839083b3a298718671a82198baa8b997628132803298718271a821a940924098baa8b9b6a9a674b283a2539143b3a286729762813298718271a051a821a960)) = box21891_11_gram21_run32 := by decide +kernel

private def box21891_11_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram21_run32.bind (run row21891Orientation.signs 25 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183))).map Grid.toRows)
private def box21891_11_gram21_run64 : Option (Grid 12) := box21891_11_gram21_run64Rows.map Grid.ofRows
private theorem box21891_11_gram21_run64_eq : (box21891_11_gram21_run32.bind (run row21891Orientation.signs 25 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183)) = box21891_11_gram21_run64 := by decide +kernel

private theorem box21891_11_gram21_run : box21891_11_gram19_right.bind (run row21891Orientation.signs 89 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183b0839083b3a298718671a82198baa8b997628132803298718271a821a940924098baa8b9b6a9a674b283a2539143b3a286729762813298718271a051a821a96097609460a940b2967164a754a354a154a054b283a753a2539243914390436372a3427342a14261427042753281328271a3415421732153214321502140213210) = box21891_11_gram21_run64 :=
  run_from_eq row21891Orientation.signs 32 57 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183b0839083b3a298718671a82198baa8b997628132803298718271a821a940924098baa8b9b6a9a674b283a2539143b3a286729762813298718271a051a821a96097609460a940b2967164a754a354a154a054b283a753a2539243914390436372a3427342a14261427042753281328271a3415421732153214321502140213210 box21891_11_gram21_run0_eq (run_from_eq row21891Orientation.signs 32 25 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183b0839083b3a298718671a82198baa8b997628132803298718271a821a940924098baa8b9b6a9a674b283a2539143b3a286729762813298718271a051a821a960 box21891_11_gram21_run32_eq (box21891_11_gram21_run64_eq))

def box21891_11_gram21 : Tree 12 := .close 89 0x86a08690a64098baa8b9a0b980b9b0a9a9b8b0a6b086a9748693908397819871b6909760946098baa8b9a9b8b08686939183b0839083b3a298718671a82198baa8b997628132803298718271a821a940924098baa8b9b6a9a674b283a2539143b3a286729762813298718271a051a821a96097609460a940b2967164a754a354a154a054b283a753a2539243914390436372a3427342a14261427042753281328271a3415421732153214321502140213210
private theorem box21891_11_gram21_checked : box21891_11_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram21_run (by decide +kernel)

def box21891_11_gram19 : Tree 12 := .split 13 0x976294609243904394607164607276426142a042704243214021 1 2 (77626467017982) box21891_11_gram20 box21891_11_gram21
private theorem box21891_11_gram19_checked : box21891_11_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram19_run box21891_11_gram19_left_eq box21891_11_gram19_right_eq box21891_11_gram20_checked box21891_11_gram21_checked

def box21891_11_gram15 : Tree 12 := .split 6 0xa0516172a142714250213210 2 4 (-96455726282638) box21891_11_gram16 box21891_11_gram19
private theorem box21891_11_gram15_checked : box21891_11_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram15_run box21891_11_gram15_left_eq box21891_11_gram15_right_eq box21891_11_gram16_checked box21891_11_gram19_checked

def box21891_11_gram13 : Tree 12 := .split 7 0x5431403143214372764243515421 1 2 (69992577481521) box21891_11_gram14 box21891_11_gram15
private theorem box21891_11_gram13_checked : box21891_11_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram13_run box21891_11_gram13_left_eq box21891_11_gram13_right_eq box21891_11_gram14_checked box21891_11_gram15_checked

private def box21891_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321))).map Grid.toRows)
private def box21891_11_gram22_run0 : Option (Grid 12) := box21891_11_gram22_run0Rows.map Grid.ofRows
private theorem box21891_11_gram22_run0_eq : (box21891_11_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321)) = box21891_11_gram22_run0 := by decide +kernel

private theorem box21891_11_gram22_run : box21891_11_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321) = box21891_11_gram22_run0 :=
  box21891_11_gram22_run0_eq

private def box21891_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram22_run0 0 0 1 2 (69992577481521) false).map Grid.toRows)
private def box21891_11_gram22_left : Option (Grid 12) := box21891_11_gram22_leftRows.map Grid.ofRows
private theorem box21891_11_gram22_left_eq : splitChild? row21891Orientation.signs box21891_11_gram22_run0 0 0 1 2 (69992577481521) false = box21891_11_gram22_left := by decide +kernel

private def box21891_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram22_run0 0 0 1 2 (69992577481521) true).map Grid.toRows)
private def box21891_11_gram22_right : Option (Grid 12) := box21891_11_gram22_rightRows.map Grid.ofRows
private theorem box21891_11_gram22_right_eq : splitChild? row21891Orientation.signs box21891_11_gram22_run0 0 0 1 2 (69992577481521) true = box21891_11_gram22_right := by decide +kernel

private def box21891_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram22_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_11_gram23_run0 : Option (Grid 12) := box21891_11_gram23_run0Rows.map Grid.ofRows
private theorem box21891_11_gram23_run0_eq : (box21891_11_gram22_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_11_gram23_run0 := by decide +kernel

private theorem box21891_11_gram23_run : box21891_11_gram22_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_11_gram23_run0 :=
  box21891_11_gram23_run0_eq

def box21891_11_gram23 : Tree 12 := .close 2 0x31203251
private theorem box21891_11_gram23_checked : box21891_11_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram23_run (by decide +kernel)

private def box21891_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram22_right.bind (run row21891Orientation.signs 4 0x6172a34150213210))).map Grid.toRows)
private def box21891_11_gram24_run0 : Option (Grid 12) := box21891_11_gram24_run0Rows.map Grid.ofRows
private theorem box21891_11_gram24_run0_eq : (box21891_11_gram22_right.bind (run row21891Orientation.signs 4 0x6172a34150213210)) = box21891_11_gram24_run0 := by decide +kernel

private theorem box21891_11_gram24_run : box21891_11_gram22_right.bind (run row21891Orientation.signs 4 0x6172a34150213210) = box21891_11_gram24_run0 :=
  box21891_11_gram24_run0_eq

private def box21891_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram24_run0 0 0 2 4 (-76181510317627) false).map Grid.toRows)
private def box21891_11_gram24_left : Option (Grid 12) := box21891_11_gram24_leftRows.map Grid.ofRows
private theorem box21891_11_gram24_left_eq : splitChild? row21891Orientation.signs box21891_11_gram24_run0 0 0 2 4 (-76181510317627) false = box21891_11_gram24_left := by decide +kernel

private def box21891_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram24_run0 0 0 2 4 (-76181510317627) true).map Grid.toRows)
private def box21891_11_gram24_right : Option (Grid 12) := box21891_11_gram24_rightRows.map Grid.ofRows
private theorem box21891_11_gram24_right_eq : splitChild? row21891Orientation.signs box21891_11_gram24_run0 0 0 2 4 (-76181510317627) true = box21891_11_gram24_right := by decide +kernel

private def box21891_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram24_left.bind (run row21891Orientation.signs 14 0x9460904394609043a051946060727642a14271427042405154214321))).map Grid.toRows)
private def box21891_11_gram25_run0 : Option (Grid 12) := box21891_11_gram25_run0Rows.map Grid.ofRows
private theorem box21891_11_gram25_run0_eq : (box21891_11_gram24_left.bind (run row21891Orientation.signs 14 0x9460904394609043a051946060727642a14271427042405154214321)) = box21891_11_gram25_run0 := by decide +kernel

private theorem box21891_11_gram25_run : box21891_11_gram24_left.bind (run row21891Orientation.signs 14 0x9460904394609043a051946060727642a14271427042405154214321) = box21891_11_gram25_run0 :=
  box21891_11_gram25_run0_eq

private def box21891_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram25_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21891_11_gram25_left : Option (Grid 12) := box21891_11_gram25_leftRows.map Grid.ofRows
private theorem box21891_11_gram25_left_eq : splitChild? row21891Orientation.signs box21891_11_gram25_run0 0 0 1 2 (77626467017982) false = box21891_11_gram25_left := by decide +kernel

private def box21891_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram25_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21891_11_gram25_right : Option (Grid 12) := box21891_11_gram25_rightRows.map Grid.ofRows
private theorem box21891_11_gram25_right_eq : splitChild? row21891Orientation.signs box21891_11_gram25_run0 0 0 1 2 (77626467017982) true = box21891_11_gram25_right := by decide +kernel

private def box21891_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram25_left.bind (run row21891Orientation.signs 32 0x9187918397629781924098baa8b99871a8219460a940a24098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a0549243904371428132827140515421432150213210))).map Grid.toRows)
private def box21891_11_gram26_run0 : Option (Grid 12) := box21891_11_gram26_run0Rows.map Grid.ofRows
private theorem box21891_11_gram26_run0_eq : (box21891_11_gram25_left.bind (run row21891Orientation.signs 32 0x9187918397629781924098baa8b99871a8219460a940a24098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a0549243904371428132827140515421432150213210)) = box21891_11_gram26_run0 := by decide +kernel

private def box21891_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram26_run0.bind (run row21891Orientation.signs 7 0x9187918397629781924098baa8b9))).map Grid.toRows)
private def box21891_11_gram26_run32 : Option (Grid 12) := box21891_11_gram26_run32Rows.map Grid.ofRows
private theorem box21891_11_gram26_run32_eq : (box21891_11_gram26_run0.bind (run row21891Orientation.signs 7 0x9187918397629781924098baa8b9)) = box21891_11_gram26_run32 := by decide +kernel

private theorem box21891_11_gram26_run : box21891_11_gram25_left.bind (run row21891Orientation.signs 39 0x9187918397629781924098baa8b99871a8219460a940a24098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a0549243904371428132827140515421432150213210) = box21891_11_gram26_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0x9187918397629781924098baa8b99871a8219460a940a24098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a0549243904371428132827140515421432150213210 box21891_11_gram26_run0_eq (box21891_11_gram26_run32_eq)

def box21891_11_gram26 : Tree 12 := .close 39 0x9187918397629781924098baa8b99871a8219460a940a24098ba9243914390439762a83281328271a051a3219460a940a2409240a354a154a0549243904371428132827140515421432150213210
private theorem box21891_11_gram26_checked : box21891_11_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram26_run (by decide +kernel)

private def box21891_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram25_right.bind (run row21891Orientation.signs 32 0xa283a253a382a352a281a8b9a9b8a3b8b398987198baa8b997629871a821a940a240924098ba9143976281328271a051a8219460a940a2409240a154a0549243904371428271542153214321502140213210))).map Grid.toRows)
private def box21891_11_gram27_run0 : Option (Grid 12) := box21891_11_gram27_run0Rows.map Grid.ofRows
private theorem box21891_11_gram27_run0_eq : (box21891_11_gram25_right.bind (run row21891Orientation.signs 32 0xa283a253a382a352a281a8b9a9b8a3b8b398987198baa8b997629871a821a940a240924098ba9143976281328271a051a8219460a940a2409240a154a0549243904371428271542153214321502140213210)) = box21891_11_gram27_run0 := by decide +kernel

private def box21891_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram27_run0.bind (run row21891Orientation.signs 9 0xa283a253a382a352a281a8b9a9b8a3b8b398))).map Grid.toRows)
private def box21891_11_gram27_run32 : Option (Grid 12) := box21891_11_gram27_run32Rows.map Grid.ofRows
private theorem box21891_11_gram27_run32_eq : (box21891_11_gram27_run0.bind (run row21891Orientation.signs 9 0xa283a253a382a352a281a8b9a9b8a3b8b398)) = box21891_11_gram27_run32 := by decide +kernel

private theorem box21891_11_gram27_run : box21891_11_gram25_right.bind (run row21891Orientation.signs 41 0xa283a253a382a352a281a8b9a9b8a3b8b398987198baa8b997629871a821a940a240924098ba9143976281328271a051a8219460a940a2409240a154a0549243904371428271542153214321502140213210) = box21891_11_gram27_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0xa283a253a382a352a281a8b9a9b8a3b8b398987198baa8b997629871a821a940a240924098ba9143976281328271a051a8219460a940a2409240a154a0549243904371428271542153214321502140213210 box21891_11_gram27_run0_eq (box21891_11_gram27_run32_eq)

def box21891_11_gram27 : Tree 12 := .close 41 0xa283a253a382a352a281a8b9a9b8a3b8b398987198baa8b997629871a821a940a240924098ba9143976281328271a051a8219460a940a2409240a154a0549243904371428271542153214321502140213210
private theorem box21891_11_gram27_checked : box21891_11_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram27_run (by decide +kernel)

def box21891_11_gram25 : Tree 12 := .split 14 0x9460904394609043a051946060727642a14271427042405154214321 1 2 (77626467017982) box21891_11_gram26 box21891_11_gram27
private theorem box21891_11_gram25_checked : box21891_11_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram25_run box21891_11_gram25_left_eq box21891_11_gram25_right_eq box21891_11_gram26_checked box21891_11_gram27_checked

private def box21891_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram24_right.bind (run row21891Orientation.signs 19 0x97629460924092439043946090439460904394607164a1546072764261427042405154214321))).map Grid.toRows)
private def box21891_11_gram28_run0 : Option (Grid 12) := box21891_11_gram28_run0Rows.map Grid.ofRows
private theorem box21891_11_gram28_run0_eq : (box21891_11_gram24_right.bind (run row21891Orientation.signs 19 0x97629460924092439043946090439460904394607164a1546072764261427042405154214321)) = box21891_11_gram28_run0 := by decide +kernel

private theorem box21891_11_gram28_run : box21891_11_gram24_right.bind (run row21891Orientation.signs 19 0x97629460924092439043946090439460904394607164a1546072764261427042405154214321) = box21891_11_gram28_run0 :=
  box21891_11_gram28_run0_eq

private def box21891_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram28_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21891_11_gram28_left : Option (Grid 12) := box21891_11_gram28_leftRows.map Grid.ofRows
private theorem box21891_11_gram28_left_eq : splitChild? row21891Orientation.signs box21891_11_gram28_run0 0 0 1 2 (77626467017982) false = box21891_11_gram28_left := by decide +kernel

private def box21891_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram28_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21891_11_gram28_right : Option (Grid 12) := box21891_11_gram28_rightRows.map Grid.ofRows
private theorem box21891_11_gram28_right_eq : splitChild? row21891Orientation.signs box21891_11_gram28_run0 0 0 1 2 (77626467017982) true = box21891_11_gram28_right := by decide +kernel

private def box21891_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram28_left.bind (run row21891Orientation.signs 32 0xa8b9a9b89871a821a940a24098baa8b9914390439762813298718271a051a8219460a940a24092407164a154a054924391439043614281328271a05140515421432150213210))).map Grid.toRows)
private def box21891_11_gram29_run0 : Option (Grid 12) := box21891_11_gram29_run0Rows.map Grid.ofRows
private theorem box21891_11_gram29_run0_eq : (box21891_11_gram28_left.bind (run row21891Orientation.signs 32 0xa8b9a9b89871a821a940a24098baa8b9914390439762813298718271a051a8219460a940a24092407164a154a054924391439043614281328271a05140515421432150213210)) = box21891_11_gram29_run0 := by decide +kernel

private def box21891_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram29_run0.bind (run row21891Orientation.signs 3 0xa8b9a9b89871))).map Grid.toRows)
private def box21891_11_gram29_run32 : Option (Grid 12) := box21891_11_gram29_run32Rows.map Grid.ofRows
private theorem box21891_11_gram29_run32_eq : (box21891_11_gram29_run0.bind (run row21891Orientation.signs 3 0xa8b9a9b89871)) = box21891_11_gram29_run32 := by decide +kernel

private theorem box21891_11_gram29_run : box21891_11_gram28_left.bind (run row21891Orientation.signs 35 0xa8b9a9b89871a821a940a24098baa8b9914390439762813298718271a051a8219460a940a24092407164a154a054924391439043614281328271a05140515421432150213210) = box21891_11_gram29_run32 :=
  run_from_eq row21891Orientation.signs 32 3 0xa8b9a9b89871a821a940a24098baa8b9914390439762813298718271a051a8219460a940a24092407164a154a054924391439043614281328271a05140515421432150213210 box21891_11_gram29_run0_eq (box21891_11_gram29_run32_eq)

def box21891_11_gram29 : Tree 12 := .close 35 0xa8b9a9b89871a821a940a24098baa8b9914390439762813298718271a051a8219460a940a24092407164a154a054924391439043614281328271a05140515421432150213210
private theorem box21891_11_gram29_checked : box21891_11_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram29_run (by decide +kernel)

private def box21891_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram28_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b89871a821a94098baa8b99762813298718271a051a8219460a940a24092407164a154a05492439143904361428271a05140515421432150213210))).map Grid.toRows)
private def box21891_11_gram30_run0 : Option (Grid 12) := box21891_11_gram30_run0Rows.map Grid.ofRows
private theorem box21891_11_gram30_run0_eq : (box21891_11_gram28_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b89871a821a94098baa8b99762813298718271a051a8219460a940a24092407164a154a05492439143904361428271a05140515421432150213210)) = box21891_11_gram30_run0 := by decide +kernel

private theorem box21891_11_gram30_run : box21891_11_gram28_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b89871a821a94098baa8b99762813298718271a051a8219460a940a24092407164a154a05492439143904361428271a05140515421432150213210) = box21891_11_gram30_run0 :=
  box21891_11_gram30_run0_eq

def box21891_11_gram30 : Tree 12 := .close 32 0x98baa8b9a9b89871a821a94098baa8b99762813298718271a051a8219460a940a24092407164a154a05492439143904361428271a05140515421432150213210
private theorem box21891_11_gram30_checked : box21891_11_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram30_run (by decide +kernel)

def box21891_11_gram28 : Tree 12 := .split 19 0x97629460924092439043946090439460904394607164a1546072764261427042405154214321 1 2 (77626467017982) box21891_11_gram29 box21891_11_gram30
private theorem box21891_11_gram28_checked : box21891_11_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram28_run box21891_11_gram28_left_eq box21891_11_gram28_right_eq box21891_11_gram29_checked box21891_11_gram30_checked

def box21891_11_gram24 : Tree 12 := .split 4 0x6172a34150213210 2 4 (-76181510317627) box21891_11_gram25 box21891_11_gram28
private theorem box21891_11_gram24_checked : box21891_11_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram24_run box21891_11_gram24_left_eq box21891_11_gram24_right_eq box21891_11_gram25_checked box21891_11_gram28_checked

def box21891_11_gram22 : Tree 12 := .split 3 0x764254314321 1 2 (69992577481521) box21891_11_gram23 box21891_11_gram24
private theorem box21891_11_gram22_checked : box21891_11_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram22_run box21891_11_gram22_left_eq box21891_11_gram22_right_eq box21891_11_gram23_checked box21891_11_gram24_checked

def box21891_11_gram12 : Tree 12 := .split 12 0x215370325321321021535321321021535321321021533210 2 4 (-86318618300132) box21891_11_gram13 box21891_11_gram22
theorem box21891_11_gram12_checked : box21891_11_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram12_run box21891_11_gram12_left_eq box21891_11_gram12_right_eq box21891_11_gram13_checked box21891_11_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
