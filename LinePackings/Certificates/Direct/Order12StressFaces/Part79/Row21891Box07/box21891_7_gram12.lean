module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box07.Bounds

/-! # Gram checks for row 21891 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram11_left.bind (run row21891Orientation.signs 8 0x32102153532195302153325170515021))).map Grid.toRows)
private def box21891_7_gram12_run0 : Option (Grid 12) := box21891_7_gram12_run0Rows.map Grid.ofRows
private theorem box21891_7_gram12_run0_eq : (box21891_7_gram11_left.bind (run row21891Orientation.signs 8 0x32102153532195302153325170515021)) = box21891_7_gram12_run0 := by decide +kernel

private theorem box21891_7_gram12_run : box21891_7_gram11_left.bind (run row21891Orientation.signs 8 0x32102153532195302153325170515021) = box21891_7_gram12_run0 :=
  box21891_7_gram12_run0_eq

private def box21891_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram12_run0 0 0 2 4 (-85085031512430) false).map Grid.toRows)
private def box21891_7_gram12_left : Option (Grid 12) := box21891_7_gram12_leftRows.map Grid.ofRows
private theorem box21891_7_gram12_left_eq : splitChild? row21891Orientation.signs box21891_7_gram12_run0 0 0 2 4 (-85085031512430) false = box21891_7_gram12_left := by decide +kernel

private def box21891_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram12_run0 0 0 2 4 (-85085031512430) true).map Grid.toRows)
private def box21891_7_gram12_right : Option (Grid 12) := box21891_7_gram12_rightRows.map Grid.ofRows
private theorem box21891_7_gram12_right_eq : splitChild? row21891Orientation.signs box21891_7_gram12_run0 0 0 2 4 (-85085031512430) true = box21891_7_gram12_right := by decide +kernel

private def box21891_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram12_left.bind (run row21891Orientation.signs 6 0x543143214372607276427042))).map Grid.toRows)
private def box21891_7_gram13_run0 : Option (Grid 12) := box21891_7_gram13_run0Rows.map Grid.ofRows
private theorem box21891_7_gram13_run0_eq : (box21891_7_gram12_left.bind (run row21891Orientation.signs 6 0x543143214372607276427042)) = box21891_7_gram13_run0 := by decide +kernel

private theorem box21891_7_gram13_run : box21891_7_gram12_left.bind (run row21891Orientation.signs 6 0x543143214372607276427042) = box21891_7_gram13_run0 :=
  box21891_7_gram13_run0_eq

private def box21891_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram13_run0 0 0 1 2 (66603767591565) false).map Grid.toRows)
private def box21891_7_gram13_left : Option (Grid 12) := box21891_7_gram13_leftRows.map Grid.ofRows
private theorem box21891_7_gram13_left_eq : splitChild? row21891Orientation.signs box21891_7_gram13_run0 0 0 1 2 (66603767591565) false = box21891_7_gram13_left := by decide +kernel

private def box21891_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram13_run0 0 0 1 2 (66603767591565) true).map Grid.toRows)
private def box21891_7_gram13_right : Option (Grid 12) := box21891_7_gram13_rightRows.map Grid.ofRows
private theorem box21891_7_gram13_right_eq : splitChild? row21891Orientation.signs box21891_7_gram13_run0 0 0 1 2 (66603767591565) true = box21891_7_gram13_right := by decide +kernel

private def box21891_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram13_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_7_gram14_run0 : Option (Grid 12) := box21891_7_gram14_run0Rows.map Grid.ofRows
private theorem box21891_7_gram14_run0_eq : (box21891_7_gram13_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_7_gram14_run0 := by decide +kernel

private theorem box21891_7_gram14_run : box21891_7_gram13_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_7_gram14_run0 :=
  box21891_7_gram14_run0_eq

def box21891_7_gram14 : Tree 12 := .close 2 0x31203251
private theorem box21891_7_gram14_checked : box21891_7_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram14_run (by decide +kernel)

private def box21891_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram13_right.bind (run row21891Orientation.signs 10 0xa240a05194606172a142a3417321532140213210))).map Grid.toRows)
private def box21891_7_gram15_run0 : Option (Grid 12) := box21891_7_gram15_run0Rows.map Grid.ofRows
private theorem box21891_7_gram15_run0_eq : (box21891_7_gram13_right.bind (run row21891Orientation.signs 10 0xa240a05194606172a142a3417321532140213210)) = box21891_7_gram15_run0 := by decide +kernel

private theorem box21891_7_gram15_run : box21891_7_gram13_right.bind (run row21891Orientation.signs 10 0xa240a05194606172a142a3417321532140213210) = box21891_7_gram15_run0 :=
  box21891_7_gram15_run0_eq

private def box21891_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram15_run0 0 0 2 4 (-95741436519038) false).map Grid.toRows)
private def box21891_7_gram15_left : Option (Grid 12) := box21891_7_gram15_leftRows.map Grid.ofRows
private theorem box21891_7_gram15_left_eq : splitChild? row21891Orientation.signs box21891_7_gram15_run0 0 0 2 4 (-95741436519038) false = box21891_7_gram15_left := by decide +kernel

private def box21891_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram15_run0 0 0 2 4 (-95741436519038) true).map Grid.toRows)
private def box21891_7_gram15_right : Option (Grid 12) := box21891_7_gram15_rightRows.map Grid.ofRows
private theorem box21891_7_gram15_right_eq : splitChild? row21891Orientation.signs box21891_7_gram15_run0 0 0 2 4 (-95741436519038) true = box21891_7_gram15_right := by decide +kernel

private def box21891_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram15_left.bind (run row21891Orientation.signs 32 0xa283a253a382a321a8b9a9b8a253a38298719760a94098baa8b99083a25397629871a821a321a94098baa8b99283a25391439762a832803298718271a051a3217021a960976094609260a64071649163a25392436372607297627642a3427342a1426142a0427042a32143214021a2409240))).map Grid.toRows)
private def box21891_7_gram16_run0 : Option (Grid 12) := box21891_7_gram16_run0Rows.map Grid.ofRows
private theorem box21891_7_gram16_run0_eq : (box21891_7_gram15_left.bind (run row21891Orientation.signs 32 0xa283a253a382a321a8b9a9b8a253a38298719760a94098baa8b99083a25397629871a821a321a94098baa8b99283a25391439762a832803298718271a051a3217021a960976094609260a64071649163a25392436372607297627642a3427342a1426142a0427042a32143214021a2409240)) = box21891_7_gram16_run0 := by decide +kernel

private def box21891_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram16_run0.bind (run row21891Orientation.signs 25 0xa283a253a382a321a8b9a9b8a253a38298719760a94098baa8b99083a25397629871a821a321a94098baa8b99283a2539143))).map Grid.toRows)
private def box21891_7_gram16_run32 : Option (Grid 12) := box21891_7_gram16_run32Rows.map Grid.ofRows
private theorem box21891_7_gram16_run32_eq : (box21891_7_gram16_run0.bind (run row21891Orientation.signs 25 0xa283a253a382a321a8b9a9b8a253a38298719760a94098baa8b99083a25397629871a821a321a94098baa8b99283a2539143)) = box21891_7_gram16_run32 := by decide +kernel

private theorem box21891_7_gram16_run : box21891_7_gram15_left.bind (run row21891Orientation.signs 57 0xa283a253a382a321a8b9a9b8a253a38298719760a94098baa8b99083a25397629871a821a321a94098baa8b99283a25391439762a832803298718271a051a3217021a960976094609260a64071649163a25392436372607297627642a3427342a1426142a0427042a32143214021a2409240) = box21891_7_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 25 0xa283a253a382a321a8b9a9b8a253a38298719760a94098baa8b99083a25397629871a821a321a94098baa8b99283a25391439762a832803298718271a051a3217021a960976094609260a64071649163a25392436372607297627642a3427342a1426142a0427042a32143214021a2409240 box21891_7_gram16_run0_eq (box21891_7_gram16_run32_eq)

def box21891_7_gram16 : Tree 12 := .close 57 0xa283a253a382a321a8b9a9b8a253a38298719760a94098baa8b99083a25397629871a821a321a94098baa8b99283a25391439762a832803298718271a051a3217021a960976094609260a64071649163a25392436372607297627642a3427342a1426142a0427042a32143214021a2409240
private theorem box21891_7_gram16_checked : box21891_7_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram16_run (by decide +kernel)

private def box21891_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram15_right.bind (run row21891Orientation.signs 32 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9a9b88493a253a3829762a8329871827198baa8b9a9b89283a253a3829762a83285328432813297819871827198baa8b99283a83281329871827198baa8b99762a832813298718271a9409240a253954391439762a051a9609760946092607164a354a15492439043607297627642a3426142a0427042a3415421432140219240))).map Grid.toRows)
private def box21891_7_gram17_run0 : Option (Grid 12) := box21891_7_gram17_run0Rows.map Grid.ofRows
private theorem box21891_7_gram17_run0_eq : (box21891_7_gram15_right.bind (run row21891Orientation.signs 32 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9a9b88493a253a3829762a8329871827198baa8b9a9b89283a253a3829762a83285328432813297819871827198baa8b99283a83281329871827198baa8b99762a832813298718271a9409240a253954391439762a051a9609760946092607164a354a15492439043607297627642a3426142a0427042a3415421432140219240)) = box21891_7_gram17_run0 := by decide +kernel

private def box21891_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram17_run0.bind (run row21891Orientation.signs 32 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9a9b88493a253a3829762a8329871827198baa8b9a9b89283a253a3829762a83285328432813297819871827198baa8b99283a83281329871827198baa8b99762))).map Grid.toRows)
private def box21891_7_gram17_run32 : Option (Grid 12) := box21891_7_gram17_run32Rows.map Grid.ofRows
private theorem box21891_7_gram17_run32_eq : (box21891_7_gram17_run0.bind (run row21891Orientation.signs 32 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9a9b88493a253a3829762a8329871827198baa8b9a9b89283a253a3829762a83285328432813297819871827198baa8b99283a83281329871827198baa8b99762)) = box21891_7_gram17_run32 := by decide +kernel

private def box21891_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram17_run32.bind (run row21891Orientation.signs 18 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9))).map Grid.toRows)
private def box21891_7_gram17_run64 : Option (Grid 12) := box21891_7_gram17_run64Rows.map Grid.ofRows
private theorem box21891_7_gram17_run64_eq : (box21891_7_gram17_run32.bind (run row21891Orientation.signs 18 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9)) = box21891_7_gram17_run64 := by decide +kernel

private theorem box21891_7_gram17_run : box21891_7_gram15_right.bind (run row21891Orientation.signs 82 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9a9b88493a253a3829762a8329871827198baa8b9a9b89283a253a3829762a83285328432813297819871827198baa8b99283a83281329871827198baa8b99762a832813298718271a9409240a253954391439762a051a9609760946092607164a354a15492439043607297627642a3426142a0427042a3415421432140219240) = box21891_7_gram17_run64 :=
  run_from_eq row21891Orientation.signs 32 50 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9a9b88493a253a3829762a8329871827198baa8b9a9b89283a253a3829762a83285328432813297819871827198baa8b99283a83281329871827198baa8b99762a832813298718271a9409240a253954391439762a051a9609760946092607164a354a15492439043607297627642a3426142a0427042a3415421432140219240 box21891_7_gram17_run0_eq (run_from_eq row21891Orientation.signs 32 18 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9a9b88493a253a3829762a8329871827198baa8b9a9b89283a253a3829762a83285328432813297819871827198baa8b99283a83281329871827198baa8b99762 box21891_7_gram17_run32_eq (box21891_7_gram17_run64_eq))

def box21891_7_gram17 : Tree 12 := .close 82 0x429892a684a5a98585a4a674a854a75454a39583a753a25384a2a382a832987198baa8b9a9b88493a253a3829762a8329871827198baa8b9a9b89283a253a3829762a83285328432813297819871827198baa8b99283a83281329871827198baa8b99762a832813298718271a9409240a253954391439762a051a9609760946092607164a354a15492439043607297627642a3426142a0427042a3415421432140219240
private theorem box21891_7_gram17_checked : box21891_7_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box21891_7_gram17_run (by decide +kernel)

def box21891_7_gram15 : Tree 12 := .split 10 0xa240a05194606172a142a3417321532140213210 2 4 (-95741436519038) box21891_7_gram16 box21891_7_gram17
private theorem box21891_7_gram15_checked : box21891_7_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram15_run box21891_7_gram15_left_eq box21891_7_gram15_right_eq box21891_7_gram16_checked box21891_7_gram17_checked

def box21891_7_gram13 : Tree 12 := .split 6 0x543143214372607276427042 1 2 (66603767591565) box21891_7_gram14 box21891_7_gram15
private theorem box21891_7_gram13_checked : box21891_7_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_7_gram13_run box21891_7_gram13_left_eq box21891_7_gram13_right_eq box21891_7_gram14_checked box21891_7_gram15_checked

private def box21891_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram12_right.bind (run row21891Orientation.signs 7 0x61726072764270425432a3414321))).map Grid.toRows)
private def box21891_7_gram18_run0 : Option (Grid 12) := box21891_7_gram18_run0Rows.map Grid.ofRows
private theorem box21891_7_gram18_run0_eq : (box21891_7_gram12_right.bind (run row21891Orientation.signs 7 0x61726072764270425432a3414321)) = box21891_7_gram18_run0 := by decide +kernel

private theorem box21891_7_gram18_run : box21891_7_gram12_right.bind (run row21891Orientation.signs 7 0x61726072764270425432a3414321) = box21891_7_gram18_run0 :=
  box21891_7_gram18_run0_eq

private def box21891_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram18_run0 0 0 1 2 (66603767591565) false).map Grid.toRows)
private def box21891_7_gram18_left : Option (Grid 12) := box21891_7_gram18_leftRows.map Grid.ofRows
private theorem box21891_7_gram18_left_eq : splitChild? row21891Orientation.signs box21891_7_gram18_run0 0 0 1 2 (66603767591565) false = box21891_7_gram18_left := by decide +kernel

private def box21891_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram18_run0 0 0 1 2 (66603767591565) true).map Grid.toRows)
private def box21891_7_gram18_right : Option (Grid 12) := box21891_7_gram18_rightRows.map Grid.ofRows
private theorem box21891_7_gram18_right_eq : splitChild? row21891Orientation.signs box21891_7_gram18_run0 0 0 1 2 (66603767591565) true = box21891_7_gram18_right := by decide +kernel

private def box21891_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram18_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_7_gram19_run0 : Option (Grid 12) := box21891_7_gram19_run0Rows.map Grid.ofRows
private theorem box21891_7_gram19_run0_eq : (box21891_7_gram18_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_7_gram19_run0 := by decide +kernel

private theorem box21891_7_gram19_run : box21891_7_gram18_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_7_gram19_run0 :=
  box21891_7_gram19_run0_eq

def box21891_7_gram19 : Tree 12 := .close 2 0x31203251
private theorem box21891_7_gram19_checked : box21891_7_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram19_run (by decide +kernel)

private def box21891_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram18_right.bind (run row21891Orientation.signs 14 0x946090439460904394608271a051a154405154215321432150213210))).map Grid.toRows)
private def box21891_7_gram20_run0 : Option (Grid 12) := box21891_7_gram20_run0Rows.map Grid.ofRows
private theorem box21891_7_gram20_run0_eq : (box21891_7_gram18_right.bind (run row21891Orientation.signs 14 0x946090439460904394608271a051a154405154215321432150213210)) = box21891_7_gram20_run0 := by decide +kernel

private theorem box21891_7_gram20_run : box21891_7_gram18_right.bind (run row21891Orientation.signs 14 0x946090439460904394608271a051a154405154215321432150213210) = box21891_7_gram20_run0 :=
  box21891_7_gram20_run0_eq

private def box21891_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram20_run0 0 0 2 4 (-74428626505822) false).map Grid.toRows)
private def box21891_7_gram20_left : Option (Grid 12) := box21891_7_gram20_leftRows.map Grid.ofRows
private theorem box21891_7_gram20_left_eq : splitChild? row21891Orientation.signs box21891_7_gram20_run0 0 0 2 4 (-74428626505822) false = box21891_7_gram20_left := by decide +kernel

private def box21891_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram20_run0 0 0 2 4 (-74428626505822) true).map Grid.toRows)
private def box21891_7_gram20_right : Option (Grid 12) := box21891_7_gram20_rightRows.map Grid.ofRows
private theorem box21891_7_gram20_right_eq : splitChild? row21891Orientation.signs box21891_7_gram20_run0 0 0 2 4 (-74428626505822) true = box21891_7_gram20_right := by decide +kernel

private def box21891_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram20_left.bind (run row21891Orientation.signs 32 0x98baa8b998baa8b998baa8b9987198baa8b997629871a940924098baa8b991439762a83298719460a940a240924092439143904397628271a05194607164a354a1549243904360727642a342a1426142a04270424051542143219240))).map Grid.toRows)
private def box21891_7_gram21_run0 : Option (Grid 12) := box21891_7_gram21_run0Rows.map Grid.ofRows
private theorem box21891_7_gram21_run0_eq : (box21891_7_gram20_left.bind (run row21891Orientation.signs 32 0x98baa8b998baa8b998baa8b9987198baa8b997629871a940924098baa8b991439762a83298719460a940a240924092439143904397628271a05194607164a354a1549243904360727642a342a1426142a04270424051542143219240)) = box21891_7_gram21_run0 := by decide +kernel

private def box21891_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram21_run0.bind (run row21891Orientation.signs 14 0x98baa8b998baa8b998baa8b9987198baa8b997629871a940924098ba))).map Grid.toRows)
private def box21891_7_gram21_run32 : Option (Grid 12) := box21891_7_gram21_run32Rows.map Grid.ofRows
private theorem box21891_7_gram21_run32_eq : (box21891_7_gram21_run0.bind (run row21891Orientation.signs 14 0x98baa8b998baa8b998baa8b9987198baa8b997629871a940924098ba)) = box21891_7_gram21_run32 := by decide +kernel

private theorem box21891_7_gram21_run : box21891_7_gram20_left.bind (run row21891Orientation.signs 46 0x98baa8b998baa8b998baa8b9987198baa8b997629871a940924098baa8b991439762a83298719460a940a240924092439143904397628271a05194607164a354a1549243904360727642a342a1426142a04270424051542143219240) = box21891_7_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0x98baa8b998baa8b998baa8b9987198baa8b997629871a940924098baa8b991439762a83298719460a940a240924092439143904397628271a05194607164a354a1549243904360727642a342a1426142a04270424051542143219240 box21891_7_gram21_run0_eq (box21891_7_gram21_run32_eq)

private def box21891_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram21_run32 0 0 1 2 (74314712295697) false).map Grid.toRows)
private def box21891_7_gram21_left : Option (Grid 12) := box21891_7_gram21_leftRows.map Grid.ofRows
private theorem box21891_7_gram21_left_eq : splitChild? row21891Orientation.signs box21891_7_gram21_run32 0 0 1 2 (74314712295697) false = box21891_7_gram21_left := by decide +kernel

private def box21891_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram21_run32 0 0 1 2 (74314712295697) true).map Grid.toRows)
private def box21891_7_gram21_right : Option (Grid 12) := box21891_7_gram21_rightRows.map Grid.ofRows
private theorem box21891_7_gram21_right_eq : splitChild? row21891Orientation.signs box21891_7_gram21_run32 0 0 1 2 (74314712295697) true = box21891_7_gram21_right := by decide +kernel

private def box21891_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram21_left.bind (run row21891Orientation.signs 22 0xa152a142a2818271a240a8b9a9b8a18585a47164a854a154a054849361428532843281328271542143213210))).map Grid.toRows)
private def box21891_7_gram22_run0 : Option (Grid 12) := box21891_7_gram22_run0Rows.map Grid.ofRows
private theorem box21891_7_gram22_run0_eq : (box21891_7_gram21_left.bind (run row21891Orientation.signs 22 0xa152a142a2818271a240a8b9a9b8a18585a47164a854a154a054849361428532843281328271542143213210)) = box21891_7_gram22_run0 := by decide +kernel

private theorem box21891_7_gram22_run : box21891_7_gram21_left.bind (run row21891Orientation.signs 22 0xa152a142a2818271a240a8b9a9b8a18585a47164a854a154a054849361428532843281328271542143213210) = box21891_7_gram22_run0 :=
  box21891_7_gram22_run0_eq

def box21891_7_gram22 : Tree 12 := .close 22 0xa152a142a2818271a240a8b9a9b8a18585a47164a854a154a054849361428532843281328271542143213210
private theorem box21891_7_gram22_checked : box21891_7_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram22_run (by decide +kernel)

private def box21891_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram21_right.bind (run row21891Orientation.signs 22 0xa283a253a382a352a2818271a240a8b9a9b8a854a154a0548493714285328432813282715421432150213210))).map Grid.toRows)
private def box21891_7_gram23_run0 : Option (Grid 12) := box21891_7_gram23_run0Rows.map Grid.ofRows
private theorem box21891_7_gram23_run0_eq : (box21891_7_gram21_right.bind (run row21891Orientation.signs 22 0xa283a253a382a352a2818271a240a8b9a9b8a854a154a0548493714285328432813282715421432150213210)) = box21891_7_gram23_run0 := by decide +kernel

private theorem box21891_7_gram23_run : box21891_7_gram21_right.bind (run row21891Orientation.signs 22 0xa283a253a382a352a2818271a240a8b9a9b8a854a154a0548493714285328432813282715421432150213210) = box21891_7_gram23_run0 :=
  box21891_7_gram23_run0_eq

def box21891_7_gram23 : Tree 12 := .close 22 0xa283a253a382a352a2818271a240a8b9a9b8a854a154a0548493714285328432813282715421432150213210
private theorem box21891_7_gram23_checked : box21891_7_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box21891_7_gram23_run (by decide +kernel)

def box21891_7_gram21 : Tree 12 := .split 46 0x98baa8b998baa8b998baa8b9987198baa8b997629871a940924098baa8b991439762a83298719460a940a240924092439143904397628271a05194607164a354a1549243904360727642a342a1426142a04270424051542143219240 1 2 (74314712295697) box21891_7_gram22 box21891_7_gram23
private theorem box21891_7_gram21_checked : box21891_7_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box21891_7_gram21_run box21891_7_gram21_left_eq box21891_7_gram21_right_eq box21891_7_gram22_checked box21891_7_gram23_checked

private def box21891_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram20_right.bind (run row21891Orientation.signs 32 0xa382a352a281a8b9a9b8a186a86585a4869384939871a94098baa8b9a6b9a865a065976298719460a940924098baa8b9a6b9a865a06586748493924391439043976298719460a940a6409240a0659243914390439762853284328671827165419460a640a240924086747164a154a0549243904360727642a34263426142a04270428432405154214321))).map Grid.toRows)
private def box21891_7_gram24_run0 : Option (Grid 12) := box21891_7_gram24_run0Rows.map Grid.ofRows
private theorem box21891_7_gram24_run0_eq : (box21891_7_gram20_right.bind (run row21891Orientation.signs 32 0xa382a352a281a8b9a9b8a186a86585a4869384939871a94098baa8b9a6b9a865a065976298719460a940924098baa8b9a6b9a865a06586748493924391439043976298719460a940a6409240a0659243914390439762853284328671827165419460a640a240924086747164a154a0549243904360727642a34263426142a04270428432405154214321)) = box21891_7_gram24_run0 := by decide +kernel

private def box21891_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram24_run0.bind (run row21891Orientation.signs 32 0xa382a352a281a8b9a9b8a186a86585a4869384939871a94098baa8b9a6b9a865a065976298719460a940924098baa8b9a6b9a865a06586748493924391439043976298719460a940a640))).map Grid.toRows)
private def box21891_7_gram24_run32 : Option (Grid 12) := box21891_7_gram24_run32Rows.map Grid.ofRows
private theorem box21891_7_gram24_run32_eq : (box21891_7_gram24_run0.bind (run row21891Orientation.signs 32 0xa382a352a281a8b9a9b8a186a86585a4869384939871a94098baa8b9a6b9a865a065976298719460a940924098baa8b9a6b9a865a06586748493924391439043976298719460a940a640)) = box21891_7_gram24_run32 := by decide +kernel

private def box21891_7_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram24_run32.bind (run row21891Orientation.signs 5 0xa382a352a281a8b9a9b8))).map Grid.toRows)
private def box21891_7_gram24_run64 : Option (Grid 12) := box21891_7_gram24_run64Rows.map Grid.ofRows
private theorem box21891_7_gram24_run64_eq : (box21891_7_gram24_run32.bind (run row21891Orientation.signs 5 0xa382a352a281a8b9a9b8)) = box21891_7_gram24_run64 := by decide +kernel

private theorem box21891_7_gram24_run : box21891_7_gram20_right.bind (run row21891Orientation.signs 69 0xa382a352a281a8b9a9b8a186a86585a4869384939871a94098baa8b9a6b9a865a065976298719460a940924098baa8b9a6b9a865a06586748493924391439043976298719460a940a6409240a0659243914390439762853284328671827165419460a640a240924086747164a154a0549243904360727642a34263426142a04270428432405154214321) = box21891_7_gram24_run64 :=
  run_from_eq row21891Orientation.signs 32 37 0xa382a352a281a8b9a9b8a186a86585a4869384939871a94098baa8b9a6b9a865a065976298719460a940924098baa8b9a6b9a865a06586748493924391439043976298719460a940a6409240a0659243914390439762853284328671827165419460a640a240924086747164a154a0549243904360727642a34263426142a04270428432405154214321 box21891_7_gram24_run0_eq (run_from_eq row21891Orientation.signs 32 5 0xa382a352a281a8b9a9b8a186a86585a4869384939871a94098baa8b9a6b9a865a065976298719460a940924098baa8b9a6b9a865a06586748493924391439043976298719460a940a640 box21891_7_gram24_run32_eq (box21891_7_gram24_run64_eq))

def box21891_7_gram24 : Tree 12 := .close 69 0xa382a352a281a8b9a9b8a186a86585a4869384939871a94098baa8b9a6b9a865a065976298719460a940924098baa8b9a6b9a865a06586748493924391439043976298719460a940a6409240a0659243914390439762853284328671827165419460a640a240924086747164a154a0549243904360727642a34263426142a04270428432405154214321
private theorem box21891_7_gram24_checked : box21891_7_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box21891_7_gram24_run (by decide +kernel)

def box21891_7_gram20 : Tree 12 := .split 14 0x946090439460904394608271a051a154405154215321432150213210 2 4 (-74428626505822) box21891_7_gram21 box21891_7_gram24
private theorem box21891_7_gram20_checked : box21891_7_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram20_run box21891_7_gram20_left_eq box21891_7_gram20_right_eq box21891_7_gram21_checked box21891_7_gram24_checked

def box21891_7_gram18 : Tree 12 := .split 7 0x61726072764270425432a3414321 1 2 (66603767591565) box21891_7_gram19 box21891_7_gram20
private theorem box21891_7_gram18_checked : box21891_7_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram18_run box21891_7_gram18_left_eq box21891_7_gram18_right_eq box21891_7_gram19_checked box21891_7_gram20_checked

def box21891_7_gram12 : Tree 12 := .split 8 0x32102153532195302153325170515021 2 4 (-85085031512430) box21891_7_gram13 box21891_7_gram18
theorem box21891_7_gram12_checked : box21891_7_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_7_gram12_run box21891_7_gram12_left_eq box21891_7_gram12_right_eq box21891_7_gram13_checked box21891_7_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
