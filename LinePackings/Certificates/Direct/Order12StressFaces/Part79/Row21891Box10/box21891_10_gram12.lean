module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.Bounds

/-! # Gram checks for row 21891 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram11_left.bind (run row21891Orientation.signs 12 0x321021537051532150213210215332102153532132102153))).map Grid.toRows)
private def box21891_10_gram12_run0 : Option (Grid 12) := box21891_10_gram12_run0Rows.map Grid.ofRows
private theorem box21891_10_gram12_run0_eq : (box21891_10_gram11_left.bind (run row21891Orientation.signs 12 0x321021537051532150213210215332102153532132102153)) = box21891_10_gram12_run0 := by decide +kernel

private theorem box21891_10_gram12_run : box21891_10_gram11_left.bind (run row21891Orientation.signs 12 0x321021537051532150213210215332102153532132102153) = box21891_10_gram12_run0 :=
  box21891_10_gram12_run0_eq

private def box21891_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram12_run0 0 0 2 4 (-86068902480379) false).map Grid.toRows)
private def box21891_10_gram12_left : Option (Grid 12) := box21891_10_gram12_leftRows.map Grid.ofRows
private theorem box21891_10_gram12_left_eq : splitChild? row21891Orientation.signs box21891_10_gram12_run0 0 0 2 4 (-86068902480379) false = box21891_10_gram12_left := by decide +kernel

private def box21891_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram12_run0 0 0 2 4 (-86068902480379) true).map Grid.toRows)
private def box21891_10_gram12_right : Option (Grid 12) := box21891_10_gram12_rightRows.map Grid.ofRows
private theorem box21891_10_gram12_right_eq : splitChild? row21891Orientation.signs box21891_10_gram12_run0 0 0 2 4 (-86068902480379) true = box21891_10_gram12_right := by decide +kernel

private def box21891_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram12_left.bind (run row21891Orientation.signs 4 0x5431432143727642))).map Grid.toRows)
private def box21891_10_gram13_run0 : Option (Grid 12) := box21891_10_gram13_run0Rows.map Grid.ofRows
private theorem box21891_10_gram13_run0_eq : (box21891_10_gram12_left.bind (run row21891Orientation.signs 4 0x5431432143727642)) = box21891_10_gram13_run0 := by decide +kernel

private theorem box21891_10_gram13_run : box21891_10_gram12_left.bind (run row21891Orientation.signs 4 0x5431432143727642) = box21891_10_gram13_run0 :=
  box21891_10_gram13_run0_eq

private def box21891_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram13_run0 0 0 1 2 (69140022562974) false).map Grid.toRows)
private def box21891_10_gram13_left : Option (Grid 12) := box21891_10_gram13_leftRows.map Grid.ofRows
private theorem box21891_10_gram13_left_eq : splitChild? row21891Orientation.signs box21891_10_gram13_run0 0 0 1 2 (69140022562974) false = box21891_10_gram13_left := by decide +kernel

private def box21891_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram13_run0 0 0 1 2 (69140022562974) true).map Grid.toRows)
private def box21891_10_gram13_right : Option (Grid 12) := box21891_10_gram13_rightRows.map Grid.ofRows
private theorem box21891_10_gram13_right_eq : splitChild? row21891Orientation.signs box21891_10_gram13_run0 0 0 1 2 (69140022562974) true = box21891_10_gram13_right := by decide +kernel

private def box21891_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram13_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_10_gram14_run0 : Option (Grid 12) := box21891_10_gram14_run0Rows.map Grid.ofRows
private theorem box21891_10_gram14_run0_eq : (box21891_10_gram13_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_10_gram14_run0 := by decide +kernel

private theorem box21891_10_gram14_run : box21891_10_gram13_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_10_gram14_run0 :=
  box21891_10_gram14_run0_eq

def box21891_10_gram14 : Tree 12 := .close 2 0x31203251
private theorem box21891_10_gram14_checked : box21891_10_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram14_run (by decide +kernel)

private def box21891_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram13_right.bind (run row21891Orientation.signs 6 0xa0516172a142753273213210))).map Grid.toRows)
private def box21891_10_gram15_run0 : Option (Grid 12) := box21891_10_gram15_run0Rows.map Grid.ofRows
private theorem box21891_10_gram15_run0_eq : (box21891_10_gram13_right.bind (run row21891Orientation.signs 6 0xa0516172a142753273213210)) = box21891_10_gram15_run0 := by decide +kernel

private theorem box21891_10_gram15_run : box21891_10_gram13_right.bind (run row21891Orientation.signs 6 0xa0516172a142753273213210) = box21891_10_gram15_run0 :=
  box21891_10_gram15_run0_eq

private def box21891_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram15_run0 0 0 2 4 (-96346099749734) false).map Grid.toRows)
private def box21891_10_gram15_left : Option (Grid 12) := box21891_10_gram15_leftRows.map Grid.ofRows
private theorem box21891_10_gram15_left_eq : splitChild? row21891Orientation.signs box21891_10_gram15_run0 0 0 2 4 (-96346099749734) false = box21891_10_gram15_left := by decide +kernel

private def box21891_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram15_run0 0 0 2 4 (-96346099749734) true).map Grid.toRows)
private def box21891_10_gram15_right : Option (Grid 12) := box21891_10_gram15_rightRows.map Grid.ofRows
private theorem box21891_10_gram15_right_eq : splitChild? row21891Orientation.signs box21891_10_gram15_run0 0 0 2 4 (-96346099749734) true = box21891_10_gram15_right := by decide +kernel

private def box21891_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram15_left.bind (run row21891Orientation.signs 14 0xa751b6a9a940a9609460926060727642a1427142a04270424021a240))).map Grid.toRows)
private def box21891_10_gram16_run0 : Option (Grid 12) := box21891_10_gram16_run0Rows.map Grid.ofRows
private theorem box21891_10_gram16_run0_eq : (box21891_10_gram15_left.bind (run row21891Orientation.signs 14 0xa751b6a9a940a9609460926060727642a1427142a04270424021a240)) = box21891_10_gram16_run0 := by decide +kernel

private theorem box21891_10_gram16_run : box21891_10_gram15_left.bind (run row21891Orientation.signs 14 0xa751b6a9a940a9609460926060727642a1427142a04270424021a240) = box21891_10_gram16_run0 :=
  box21891_10_gram16_run0_eq

private def box21891_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram16_run0 0 0 1 2 (76790338649063) false).map Grid.toRows)
private def box21891_10_gram16_left : Option (Grid 12) := box21891_10_gram16_leftRows.map Grid.ofRows
private theorem box21891_10_gram16_left_eq : splitChild? row21891Orientation.signs box21891_10_gram16_run0 0 0 1 2 (76790338649063) false = box21891_10_gram16_left := by decide +kernel

private def box21891_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram16_run0 0 0 1 2 (76790338649063) true).map Grid.toRows)
private def box21891_10_gram16_right : Option (Grid 12) := box21891_10_gram16_rightRows.map Grid.ofRows
private theorem box21891_10_gram16_right_eq : splitChild? row21891Orientation.signs box21891_10_gram16_run0 0 0 1 2 (76790338649063) true = box21891_10_gram16_right := by decide +kernel

private def box21891_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram16_left.bind (run row21891Orientation.signs 32 0x7186817671648693619391839873637297628132978192818671827173218690924098baa8b99143a832813298718271a321a96097609460a6747164a754a354a154a054a253914390439762a3426142a73275325421a32173215321432140213210))).map Grid.toRows)
private def box21891_10_gram17_run0 : Option (Grid 12) := box21891_10_gram17_run0Rows.map Grid.ofRows
private theorem box21891_10_gram17_run0_eq : (box21891_10_gram16_left.bind (run row21891Orientation.signs 32 0x7186817671648693619391839873637297628132978192818671827173218690924098baa8b99143a832813298718271a321a96097609460a6747164a754a354a154a054a253914390439762a3426142a73275325421a32173215321432140213210)) = box21891_10_gram17_run0 := by decide +kernel

private def box21891_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram17_run0.bind (run row21891Orientation.signs 17 0x71868176716486936193918398736372976281329781928186718271732186909240))).map Grid.toRows)
private def box21891_10_gram17_run32 : Option (Grid 12) := box21891_10_gram17_run32Rows.map Grid.ofRows
private theorem box21891_10_gram17_run32_eq : (box21891_10_gram17_run0.bind (run row21891Orientation.signs 17 0x71868176716486936193918398736372976281329781928186718271732186909240)) = box21891_10_gram17_run32 := by decide +kernel

private theorem box21891_10_gram17_run : box21891_10_gram16_left.bind (run row21891Orientation.signs 49 0x7186817671648693619391839873637297628132978192818671827173218690924098baa8b99143a832813298718271a321a96097609460a6747164a754a354a154a054a253914390439762a3426142a73275325421a32173215321432140213210) = box21891_10_gram17_run32 :=
  run_from_eq row21891Orientation.signs 32 17 0x7186817671648693619391839873637297628132978192818671827173218690924098baa8b99143a832813298718271a321a96097609460a6747164a754a354a154a054a253914390439762a3426142a73275325421a32173215321432140213210 box21891_10_gram17_run0_eq (box21891_10_gram17_run32_eq)

def box21891_10_gram17 : Tree 12 := .close 49 0x7186817671648693619391839873637297628132978192818671827173218690924098baa8b99143a832813298718271a321a96097609460a6747164a754a354a154a054a253914390439762a3426142a73275325421a32173215321432140213210
private theorem box21891_10_gram17_checked : box21891_10_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram17_run (by decide +kernel)

private def box21891_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram16_right.bind (run row21891Orientation.signs 32 0xb0a6b08686939871b69098baa8b9b0a6b086a6748693b083b3a263729762a73298718671a051a8217321a9609760b2a6a6747164a75486939163a253924363729762a342a14261427042a7327532813280328271a05140315421a3217321432150213210))).map Grid.toRows)
private def box21891_10_gram18_run0 : Option (Grid 12) := box21891_10_gram18_run0Rows.map Grid.ofRows
private theorem box21891_10_gram18_run0_eq : (box21891_10_gram16_right.bind (run row21891Orientation.signs 32 0xb0a6b08686939871b69098baa8b9b0a6b086a6748693b083b3a263729762a73298718671a051a8217321a9609760b2a6a6747164a75486939163a253924363729762a342a14261427042a7327532813280328271a05140315421a3217321432150213210)) = box21891_10_gram18_run0 := by decide +kernel

private def box21891_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram18_run0.bind (run row21891Orientation.signs 18 0xb0a6b08686939871b69098baa8b9b0a6b086a6748693b083b3a263729762a73298718671))).map Grid.toRows)
private def box21891_10_gram18_run32 : Option (Grid 12) := box21891_10_gram18_run32Rows.map Grid.ofRows
private theorem box21891_10_gram18_run32_eq : (box21891_10_gram18_run0.bind (run row21891Orientation.signs 18 0xb0a6b08686939871b69098baa8b9b0a6b086a6748693b083b3a263729762a73298718671)) = box21891_10_gram18_run32 := by decide +kernel

private theorem box21891_10_gram18_run : box21891_10_gram16_right.bind (run row21891Orientation.signs 50 0xb0a6b08686939871b69098baa8b9b0a6b086a6748693b083b3a263729762a73298718671a051a8217321a9609760b2a6a6747164a75486939163a253924363729762a342a14261427042a7327532813280328271a05140315421a3217321432150213210) = box21891_10_gram18_run32 :=
  run_from_eq row21891Orientation.signs 32 18 0xb0a6b08686939871b69098baa8b9b0a6b086a6748693b083b3a263729762a73298718671a051a8217321a9609760b2a6a6747164a75486939163a253924363729762a342a14261427042a7327532813280328271a05140315421a3217321432150213210 box21891_10_gram18_run0_eq (box21891_10_gram18_run32_eq)

def box21891_10_gram18 : Tree 12 := .close 50 0xb0a6b08686939871b69098baa8b9b0a6b086a6748693b083b3a263729762a73298718671a051a8217321a9609760b2a6a6747164a75486939163a253924363729762a342a14261427042a7327532813280328271a05140315421a3217321432150213210
private theorem box21891_10_gram18_checked : box21891_10_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram18_run (by decide +kernel)

def box21891_10_gram16 : Tree 12 := .split 14 0xa751b6a9a940a9609460926060727642a1427142a04270424021a240 1 2 (76790338649063) box21891_10_gram17 box21891_10_gram18
private theorem box21891_10_gram16_checked : box21891_10_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram16_run box21891_10_gram16_left_eq box21891_10_gram16_right_eq box21891_10_gram17_checked box21891_10_gram18_checked

private def box21891_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram15_right.bind (run row21891Orientation.signs 16 0x976294609243904394607164a354607276426142a0427042a341542143214021))).map Grid.toRows)
private def box21891_10_gram19_run0 : Option (Grid 12) := box21891_10_gram19_run0Rows.map Grid.ofRows
private theorem box21891_10_gram19_run0_eq : (box21891_10_gram15_right.bind (run row21891Orientation.signs 16 0x976294609243904394607164a354607276426142a0427042a341542143214021)) = box21891_10_gram19_run0 := by decide +kernel

private theorem box21891_10_gram19_run : box21891_10_gram15_right.bind (run row21891Orientation.signs 16 0x976294609243904394607164a354607276426142a0427042a341542143214021) = box21891_10_gram19_run0 :=
  box21891_10_gram19_run0_eq

private def box21891_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram19_run0 0 0 1 2 (76790338649063) false).map Grid.toRows)
private def box21891_10_gram19_left : Option (Grid 12) := box21891_10_gram19_leftRows.map Grid.ofRows
private theorem box21891_10_gram19_left_eq : splitChild? row21891Orientation.signs box21891_10_gram19_run0 0 0 1 2 (76790338649063) false = box21891_10_gram19_left := by decide +kernel

private def box21891_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram19_run0 0 0 1 2 (76790338649063) true).map Grid.toRows)
private def box21891_10_gram19_right : Option (Grid 12) := box21891_10_gram19_rightRows.map Grid.ofRows
private theorem box21891_10_gram19_right_eq : splitChild? row21891Orientation.signs box21891_10_gram19_run0 0 0 1 2 (76790338649063) true = box21891_10_gram19_right := by decide +kernel

private def box21891_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram19_left.bind (run row21891Orientation.signs 32 0x40a9a9b8987198baa8b991439762a832813298718271a051a321a96097609460a640a24092407164a354a154a0549243914390436142704254214321502140213210))).map Grid.toRows)
private def box21891_10_gram20_run0 : Option (Grid 12) := box21891_10_gram20_run0Rows.map Grid.ofRows
private theorem box21891_10_gram20_run0_eq : (box21891_10_gram19_left.bind (run row21891Orientation.signs 32 0x40a9a9b8987198baa8b991439762a832813298718271a051a321a96097609460a640a24092407164a354a154a0549243914390436142704254214321502140213210)) = box21891_10_gram20_run0 := by decide +kernel

private def box21891_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram20_run0.bind (run row21891Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box21891_10_gram20_run32 : Option (Grid 12) := box21891_10_gram20_run32Rows.map Grid.ofRows
private theorem box21891_10_gram20_run32_eq : (box21891_10_gram20_run0.bind (run row21891Orientation.signs 1 0x40a9)) = box21891_10_gram20_run32 := by decide +kernel

private theorem box21891_10_gram20_run : box21891_10_gram19_left.bind (run row21891Orientation.signs 33 0x40a9a9b8987198baa8b991439762a832813298718271a051a321a96097609460a640a24092407164a354a154a0549243914390436142704254214321502140213210) = box21891_10_gram20_run32 :=
  run_from_eq row21891Orientation.signs 32 1 0x40a9a9b8987198baa8b991439762a832813298718271a051a321a96097609460a640a24092407164a354a154a0549243914390436142704254214321502140213210 box21891_10_gram20_run0_eq (box21891_10_gram20_run32_eq)

def box21891_10_gram20 : Tree 12 := .close 33 0x40a9a9b8987198baa8b991439762a832813298718271a051a321a96097609460a640a24092407164a354a154a0549243914390436142704254214321502140213210
private theorem box21891_10_gram20_checked : box21891_10_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram20_run (by decide +kernel)

private def box21891_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram19_right.bind (run row21891Orientation.signs 32 0x97649472978192819871946098baa8b9a9b8918390838132803298718271a821a940924098baa8b9a25391439762813298718271a051a821a96097609460a94092407164a354a154a054a253924391439043a3426142704281328271542153214321502140213210))).map Grid.toRows)
private def box21891_10_gram21_run0 : Option (Grid 12) := box21891_10_gram21_run0Rows.map Grid.ofRows
private theorem box21891_10_gram21_run0_eq : (box21891_10_gram19_right.bind (run row21891Orientation.signs 32 0x97649472978192819871946098baa8b9a9b8918390838132803298718271a821a940924098baa8b9a25391439762813298718271a051a821a96097609460a94092407164a354a154a054a253924391439043a3426142704281328271542153214321502140213210)) = box21891_10_gram21_run0 := by decide +kernel

private def box21891_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram21_run0.bind (run row21891Orientation.signs 20 0x97649472978192819871946098baa8b9a9b8918390838132803298718271a821a940924098baa8b9))).map Grid.toRows)
private def box21891_10_gram21_run32 : Option (Grid 12) := box21891_10_gram21_run32Rows.map Grid.ofRows
private theorem box21891_10_gram21_run32_eq : (box21891_10_gram21_run0.bind (run row21891Orientation.signs 20 0x97649472978192819871946098baa8b9a9b8918390838132803298718271a821a940924098baa8b9)) = box21891_10_gram21_run32 := by decide +kernel

private theorem box21891_10_gram21_run : box21891_10_gram19_right.bind (run row21891Orientation.signs 52 0x97649472978192819871946098baa8b9a9b8918390838132803298718271a821a940924098baa8b9a25391439762813298718271a051a821a96097609460a94092407164a354a154a054a253924391439043a3426142704281328271542153214321502140213210) = box21891_10_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 20 0x97649472978192819871946098baa8b9a9b8918390838132803298718271a821a940924098baa8b9a25391439762813298718271a051a821a96097609460a94092407164a354a154a054a253924391439043a3426142704281328271542153214321502140213210 box21891_10_gram21_run0_eq (box21891_10_gram21_run32_eq)

def box21891_10_gram21 : Tree 12 := .close 52 0x97649472978192819871946098baa8b9a9b8918390838132803298718271a821a940924098baa8b9a25391439762813298718271a051a821a96097609460a94092407164a354a154a054a253924391439043a3426142704281328271542153214321502140213210
private theorem box21891_10_gram21_checked : box21891_10_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram21_run (by decide +kernel)

def box21891_10_gram19 : Tree 12 := .split 16 0x976294609243904394607164a354607276426142a0427042a341542143214021 1 2 (76790338649063) box21891_10_gram20 box21891_10_gram21
private theorem box21891_10_gram19_checked : box21891_10_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram19_run box21891_10_gram19_left_eq box21891_10_gram19_right_eq box21891_10_gram20_checked box21891_10_gram21_checked

def box21891_10_gram15 : Tree 12 := .split 6 0xa0516172a142753273213210 2 4 (-96346099749734) box21891_10_gram16 box21891_10_gram19
private theorem box21891_10_gram15_checked : box21891_10_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram15_run box21891_10_gram15_left_eq box21891_10_gram15_right_eq box21891_10_gram16_checked box21891_10_gram19_checked

def box21891_10_gram13 : Tree 12 := .split 4 0x5431432143727642 1 2 (69140022562974) box21891_10_gram14 box21891_10_gram15
private theorem box21891_10_gram13_checked : box21891_10_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram13_run box21891_10_gram13_left_eq box21891_10_gram13_right_eq box21891_10_gram14_checked box21891_10_gram15_checked

private def box21891_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram12_right.bind (run row21891Orientation.signs 4 0x7642a34154314321))).map Grid.toRows)
private def box21891_10_gram22_run0 : Option (Grid 12) := box21891_10_gram22_run0Rows.map Grid.ofRows
private theorem box21891_10_gram22_run0_eq : (box21891_10_gram12_right.bind (run row21891Orientation.signs 4 0x7642a34154314321)) = box21891_10_gram22_run0 := by decide +kernel

private theorem box21891_10_gram22_run : box21891_10_gram12_right.bind (run row21891Orientation.signs 4 0x7642a34154314321) = box21891_10_gram22_run0 :=
  box21891_10_gram22_run0_eq

private def box21891_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram22_run0 0 0 1 2 (69140022562974) false).map Grid.toRows)
private def box21891_10_gram22_left : Option (Grid 12) := box21891_10_gram22_leftRows.map Grid.ofRows
private theorem box21891_10_gram22_left_eq : splitChild? row21891Orientation.signs box21891_10_gram22_run0 0 0 1 2 (69140022562974) false = box21891_10_gram22_left := by decide +kernel

private def box21891_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram22_run0 0 0 1 2 (69140022562974) true).map Grid.toRows)
private def box21891_10_gram22_right : Option (Grid 12) := box21891_10_gram22_rightRows.map Grid.ofRows
private theorem box21891_10_gram22_right_eq : splitChild? row21891Orientation.signs box21891_10_gram22_run0 0 0 1 2 (69140022562974) true = box21891_10_gram22_right := by decide +kernel

private def box21891_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram22_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_10_gram23_run0 : Option (Grid 12) := box21891_10_gram23_run0Rows.map Grid.ofRows
private theorem box21891_10_gram23_run0_eq : (box21891_10_gram22_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_10_gram23_run0 := by decide +kernel

private theorem box21891_10_gram23_run : box21891_10_gram22_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_10_gram23_run0 :=
  box21891_10_gram23_run0_eq

def box21891_10_gram23 : Tree 12 := .close 2 0x31203251
private theorem box21891_10_gram23_checked : box21891_10_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram23_run (by decide +kernel)

private def box21891_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram22_right.bind (run row21891Orientation.signs 11 0x94609043a05194606172a14240515421432150213210))).map Grid.toRows)
private def box21891_10_gram24_run0 : Option (Grid 12) := box21891_10_gram24_run0Rows.map Grid.ofRows
private theorem box21891_10_gram24_run0_eq : (box21891_10_gram22_right.bind (run row21891Orientation.signs 11 0x94609043a05194606172a14240515421432150213210)) = box21891_10_gram24_run0 := by decide +kernel

private theorem box21891_10_gram24_run : box21891_10_gram22_right.bind (run row21891Orientation.signs 11 0x94609043a05194606172a14240515421432150213210) = box21891_10_gram24_run0 :=
  box21891_10_gram24_run0_eq

private def box21891_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram24_run0 0 0 2 4 (-75791705211024) false).map Grid.toRows)
private def box21891_10_gram24_left : Option (Grid 12) := box21891_10_gram24_leftRows.map Grid.ofRows
private theorem box21891_10_gram24_left_eq : splitChild? row21891Orientation.signs box21891_10_gram24_run0 0 0 2 4 (-75791705211024) false = box21891_10_gram24_left := by decide +kernel

private def box21891_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram24_run0 0 0 2 4 (-75791705211024) true).map Grid.toRows)
private def box21891_10_gram24_right : Option (Grid 12) := box21891_10_gram24_rightRows.map Grid.ofRows
private theorem box21891_10_gram24_right_eq : splitChild? row21891Orientation.signs box21891_10_gram24_run0 0 0 2 4 (-75791705211024) true = box21891_10_gram24_right := by decide +kernel

private def box21891_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram24_left.bind (run row21891Orientation.signs 21 0x9762a94092409460924390438271a05194607164a154904360727642a1426142a0427042405154214321))).map Grid.toRows)
private def box21891_10_gram25_run0 : Option (Grid 12) := box21891_10_gram25_run0Rows.map Grid.ofRows
private theorem box21891_10_gram25_run0_eq : (box21891_10_gram24_left.bind (run row21891Orientation.signs 21 0x9762a94092409460924390438271a05194607164a154904360727642a1426142a0427042405154214321)) = box21891_10_gram25_run0 := by decide +kernel

private theorem box21891_10_gram25_run : box21891_10_gram24_left.bind (run row21891Orientation.signs 21 0x9762a94092409460924390438271a05194607164a154904360727642a1426142a0427042405154214321) = box21891_10_gram25_run0 :=
  box21891_10_gram25_run0_eq

private def box21891_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram25_run0 0 0 1 2 (76790338649063) false).map Grid.toRows)
private def box21891_10_gram25_left : Option (Grid 12) := box21891_10_gram25_leftRows.map Grid.ofRows
private theorem box21891_10_gram25_left_eq : splitChild? row21891Orientation.signs box21891_10_gram25_run0 0 0 1 2 (76790338649063) false = box21891_10_gram25_left := by decide +kernel

private def box21891_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram25_run0 0 0 1 2 (76790338649063) true).map Grid.toRows)
private def box21891_10_gram25_right : Option (Grid 12) := box21891_10_gram25_rightRows.map Grid.ofRows
private theorem box21891_10_gram25_right_eq : splitChild? row21891Orientation.signs box21891_10_gram25_run0 0 0 1 2 (76790338649063) true = box21891_10_gram25_right := by decide +kernel

private def box21891_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram25_left.bind (run row21891Orientation.signs 32 0xa8b9a9b89871a821a940a24098baa8b991439762a832813298718271a051a3219460a940a240924098ba7164a854a354a154a05492439143904361428532843281328271a851405185215421432150213210))).map Grid.toRows)
private def box21891_10_gram26_run0 : Option (Grid 12) := box21891_10_gram26_run0Rows.map Grid.ofRows
private theorem box21891_10_gram26_run0_eq : (box21891_10_gram25_left.bind (run row21891Orientation.signs 32 0xa8b9a9b89871a821a940a24098baa8b991439762a832813298718271a051a3219460a940a240924098ba7164a854a354a154a05492439143904361428532843281328271a851405185215421432150213210)) = box21891_10_gram26_run0 := by decide +kernel

private def box21891_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram26_run0.bind (run row21891Orientation.signs 9 0xa8b9a9b89871a821a940a24098baa8b99143))).map Grid.toRows)
private def box21891_10_gram26_run32 : Option (Grid 12) := box21891_10_gram26_run32Rows.map Grid.ofRows
private theorem box21891_10_gram26_run32_eq : (box21891_10_gram26_run0.bind (run row21891Orientation.signs 9 0xa8b9a9b89871a821a940a24098baa8b99143)) = box21891_10_gram26_run32 := by decide +kernel

private theorem box21891_10_gram26_run : box21891_10_gram25_left.bind (run row21891Orientation.signs 41 0xa8b9a9b89871a821a940a24098baa8b991439762a832813298718271a051a3219460a940a240924098ba7164a854a354a154a05492439143904361428532843281328271a851405185215421432150213210) = box21891_10_gram26_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0xa8b9a9b89871a821a940a24098baa8b991439762a832813298718271a051a3219460a940a240924098ba7164a854a354a154a05492439143904361428532843281328271a851405185215421432150213210 box21891_10_gram26_run0_eq (box21891_10_gram26_run32_eq)

def box21891_10_gram26 : Tree 12 := .close 41 0xa8b9a9b89871a821a940a24098baa8b991439762a832813298718271a051a3219460a940a240924098ba7164a854a354a154a05492439143904361428532843281328271a851405185215421432150213210
private theorem box21891_10_gram26_checked : box21891_10_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram26_run (by decide +kernel)

private def box21891_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram25_right.bind (run row21891Orientation.signs 32 0xa283a253a382a352a342a281a8b9a9b89871a821a940a24098baa8b991439762813298718271a051a8219460a940a2409240a154a05492439143904371428132827154214321502140213210))).map Grid.toRows)
private def box21891_10_gram27_run0 : Option (Grid 12) := box21891_10_gram27_run0Rows.map Grid.ofRows
private theorem box21891_10_gram27_run0_eq : (box21891_10_gram25_right.bind (run row21891Orientation.signs 32 0xa283a253a382a352a342a281a8b9a9b89871a821a940a24098baa8b991439762813298718271a051a8219460a940a2409240a154a05492439143904371428132827154214321502140213210)) = box21891_10_gram27_run0 := by decide +kernel

private def box21891_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram27_run0.bind (run row21891Orientation.signs 6 0xa283a253a382a352a342a281))).map Grid.toRows)
private def box21891_10_gram27_run32 : Option (Grid 12) := box21891_10_gram27_run32Rows.map Grid.ofRows
private theorem box21891_10_gram27_run32_eq : (box21891_10_gram27_run0.bind (run row21891Orientation.signs 6 0xa283a253a382a352a342a281)) = box21891_10_gram27_run32 := by decide +kernel

private theorem box21891_10_gram27_run : box21891_10_gram25_right.bind (run row21891Orientation.signs 38 0xa283a253a382a352a342a281a8b9a9b89871a821a940a24098baa8b991439762813298718271a051a8219460a940a2409240a154a05492439143904371428132827154214321502140213210) = box21891_10_gram27_run32 :=
  run_from_eq row21891Orientation.signs 32 6 0xa283a253a382a352a342a281a8b9a9b89871a821a940a24098baa8b991439762813298718271a051a8219460a940a2409240a154a05492439143904371428132827154214321502140213210 box21891_10_gram27_run0_eq (box21891_10_gram27_run32_eq)

def box21891_10_gram27 : Tree 12 := .close 38 0xa283a253a382a352a342a281a8b9a9b89871a821a940a24098baa8b991439762813298718271a051a8219460a940a2409240a154a05492439143904371428132827154214321502140213210
private theorem box21891_10_gram27_checked : box21891_10_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram27_run (by decide +kernel)

def box21891_10_gram25 : Tree 12 := .split 21 0x9762a94092409460924390438271a05194607164a154904360727642a1426142a0427042405154214321 1 2 (76790338649063) box21891_10_gram26 box21891_10_gram27
private theorem box21891_10_gram25_checked : box21891_10_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram25_run box21891_10_gram25_left_eq box21891_10_gram25_right_eq box21891_10_gram26_checked box21891_10_gram27_checked

private def box21891_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram24_right.bind (run row21891Orientation.signs 23 0x9762a94092409460924390439460904382719460a2657164a154a0549043607276426142a0427042405154214321))).map Grid.toRows)
private def box21891_10_gram28_run0 : Option (Grid 12) := box21891_10_gram28_run0Rows.map Grid.ofRows
private theorem box21891_10_gram28_run0_eq : (box21891_10_gram24_right.bind (run row21891Orientation.signs 23 0x9762a94092409460924390439460904382719460a2657164a154a0549043607276426142a0427042405154214321)) = box21891_10_gram28_run0 := by decide +kernel

private theorem box21891_10_gram28_run : box21891_10_gram24_right.bind (run row21891Orientation.signs 23 0x9762a94092409460924390439460904382719460a2657164a154a0549043607276426142a0427042405154214321) = box21891_10_gram28_run0 :=
  box21891_10_gram28_run0_eq

private def box21891_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram28_run0 0 0 1 2 (76790338649063) false).map Grid.toRows)
private def box21891_10_gram28_left : Option (Grid 12) := box21891_10_gram28_leftRows.map Grid.ofRows
private theorem box21891_10_gram28_left_eq : splitChild? row21891Orientation.signs box21891_10_gram28_run0 0 0 1 2 (76790338649063) false = box21891_10_gram28_left := by decide +kernel

private def box21891_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram28_run0 0 0 1 2 (76790338649063) true).map Grid.toRows)
private def box21891_10_gram28_right : Option (Grid 12) := box21891_10_gram28_rightRows.map Grid.ofRows
private theorem box21891_10_gram28_right_eq : splitChild? row21891Orientation.signs box21891_10_gram28_run0 0 0 1 2 (76790338649063) true = box21891_10_gram28_right := by decide +kernel

private def box21891_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram28_left.bind (run row21891Orientation.signs 32 0xa9859875a86585a4867484939583954397628532843298718271a82186909460a940a640924098baa8b9a0658674924391439043976281328032987182716541a8219460a940a640a240924098ba7164a854a154a05492439143904360726142704285327532843281328271a85140518521542173215321432150213210))).map Grid.toRows)
private def box21891_10_gram29_run0 : Option (Grid 12) := box21891_10_gram29_run0Rows.map Grid.ofRows
private theorem box21891_10_gram29_run0_eq : (box21891_10_gram28_left.bind (run row21891Orientation.signs 32 0xa9859875a86585a4867484939583954397628532843298718271a82186909460a940a640924098baa8b9a0658674924391439043976281328032987182716541a8219460a940a640a240924098ba7164a854a154a05492439143904360726142704285327532843281328271a85140518521542173215321432150213210)) = box21891_10_gram29_run0 := by decide +kernel

private def box21891_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram29_run0.bind (run row21891Orientation.signs 31 0xa9859875a86585a4867484939583954397628532843298718271a82186909460a940a640924098baa8b9a065867492439143904397628132803298718271))).map Grid.toRows)
private def box21891_10_gram29_run32 : Option (Grid 12) := box21891_10_gram29_run32Rows.map Grid.ofRows
private theorem box21891_10_gram29_run32_eq : (box21891_10_gram29_run0.bind (run row21891Orientation.signs 31 0xa9859875a86585a4867484939583954397628532843298718271a82186909460a940a640924098baa8b9a065867492439143904397628132803298718271)) = box21891_10_gram29_run32 := by decide +kernel

private theorem box21891_10_gram29_run : box21891_10_gram28_left.bind (run row21891Orientation.signs 63 0xa9859875a86585a4867484939583954397628532843298718271a82186909460a940a640924098baa8b9a0658674924391439043976281328032987182716541a8219460a940a640a240924098ba7164a854a154a05492439143904360726142704285327532843281328271a85140518521542173215321432150213210) = box21891_10_gram29_run32 :=
  run_from_eq row21891Orientation.signs 32 31 0xa9859875a86585a4867484939583954397628532843298718271a82186909460a940a640924098baa8b9a0658674924391439043976281328032987182716541a8219460a940a640a240924098ba7164a854a154a05492439143904360726142704285327532843281328271a85140518521542173215321432150213210 box21891_10_gram29_run0_eq (box21891_10_gram29_run32_eq)

def box21891_10_gram29 : Tree 12 := .close 63 0xa9859875a86585a4867484939583954397628532843298718271a82186909460a940a640924098baa8b9a0658674924391439043976281328032987182716541a8219460a940a640a240924098ba7164a854a154a05492439143904360726142704285327532843281328271a85140518521542173215321432150213210
private theorem box21891_10_gram29_checked : box21891_10_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram29_run (by decide +kernel)

private def box21891_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram28_right.bind (run row21891Orientation.signs 32 0xa9b89871a821a94098baa8b99762813298718271a051a8219460a940a240924098ba7164a854a154a054924391439043614285328432813282714051a82154215321432150213210))).map Grid.toRows)
private def box21891_10_gram30_run0 : Option (Grid 12) := box21891_10_gram30_run0Rows.map Grid.ofRows
private theorem box21891_10_gram30_run0_eq : (box21891_10_gram28_right.bind (run row21891Orientation.signs 32 0xa9b89871a821a94098baa8b99762813298718271a051a8219460a940a240924098ba7164a854a154a054924391439043614285328432813282714051a82154215321432150213210)) = box21891_10_gram30_run0 := by decide +kernel

private def box21891_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram30_run0.bind (run row21891Orientation.signs 4 0xa9b89871a821a940))).map Grid.toRows)
private def box21891_10_gram30_run32 : Option (Grid 12) := box21891_10_gram30_run32Rows.map Grid.ofRows
private theorem box21891_10_gram30_run32_eq : (box21891_10_gram30_run0.bind (run row21891Orientation.signs 4 0xa9b89871a821a940)) = box21891_10_gram30_run32 := by decide +kernel

private theorem box21891_10_gram30_run : box21891_10_gram28_right.bind (run row21891Orientation.signs 36 0xa9b89871a821a94098baa8b99762813298718271a051a8219460a940a240924098ba7164a854a154a054924391439043614285328432813282714051a82154215321432150213210) = box21891_10_gram30_run32 :=
  run_from_eq row21891Orientation.signs 32 4 0xa9b89871a821a94098baa8b99762813298718271a051a8219460a940a240924098ba7164a854a154a054924391439043614285328432813282714051a82154215321432150213210 box21891_10_gram30_run0_eq (box21891_10_gram30_run32_eq)

def box21891_10_gram30 : Tree 12 := .close 36 0xa9b89871a821a94098baa8b99762813298718271a051a8219460a940a240924098ba7164a854a154a054924391439043614285328432813282714051a82154215321432150213210
private theorem box21891_10_gram30_checked : box21891_10_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram30_run (by decide +kernel)

def box21891_10_gram28 : Tree 12 := .split 23 0x9762a94092409460924390439460904382719460a2657164a154a0549043607276426142a0427042405154214321 1 2 (76790338649063) box21891_10_gram29 box21891_10_gram30
private theorem box21891_10_gram28_checked : box21891_10_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram28_run box21891_10_gram28_left_eq box21891_10_gram28_right_eq box21891_10_gram29_checked box21891_10_gram30_checked

def box21891_10_gram24 : Tree 12 := .split 11 0x94609043a05194606172a14240515421432150213210 2 4 (-75791705211024) box21891_10_gram25 box21891_10_gram28
private theorem box21891_10_gram24_checked : box21891_10_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram24_run box21891_10_gram24_left_eq box21891_10_gram24_right_eq box21891_10_gram25_checked box21891_10_gram28_checked

def box21891_10_gram22 : Tree 12 := .split 4 0x7642a34154314321 1 2 (69140022562974) box21891_10_gram23 box21891_10_gram24
private theorem box21891_10_gram22_checked : box21891_10_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram22_run box21891_10_gram22_left_eq box21891_10_gram22_right_eq box21891_10_gram23_checked box21891_10_gram24_checked

def box21891_10_gram12 : Tree 12 := .split 12 0x321021537051532150213210215332102153532132102153 2 4 (-86068902480379) box21891_10_gram13 box21891_10_gram22
theorem box21891_10_gram12_checked : box21891_10_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram12_run box21891_10_gram12_left_eq box21891_10_gram12_right_eq box21891_10_gram13_checked box21891_10_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
