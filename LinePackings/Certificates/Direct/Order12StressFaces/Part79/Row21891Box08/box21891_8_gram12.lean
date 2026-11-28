module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.Bounds

/-! # Gram checks for row 21891 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram11_left.bind (run row21891Orientation.signs 13 0xa0513210215332102153a1427051532150213210215332102153))).map Grid.toRows)
private def box21891_8_gram12_run0 : Option (Grid 12) := box21891_8_gram12_run0Rows.map Grid.ofRows
private theorem box21891_8_gram12_run0_eq : (box21891_8_gram11_left.bind (run row21891Orientation.signs 13 0xa0513210215332102153a1427051532150213210215332102153)) = box21891_8_gram12_run0 := by decide +kernel

private theorem box21891_8_gram12_run : box21891_8_gram11_left.bind (run row21891Orientation.signs 13 0xa0513210215332102153a1427051532150213210215332102153) = box21891_8_gram12_run0 :=
  box21891_8_gram12_run0_eq

private def box21891_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram12_run0 0 0 2 4 (-85448375593677) false).map Grid.toRows)
private def box21891_8_gram12_left : Option (Grid 12) := box21891_8_gram12_leftRows.map Grid.ofRows
private theorem box21891_8_gram12_left_eq : splitChild? row21891Orientation.signs box21891_8_gram12_run0 0 0 2 4 (-85448375593677) false = box21891_8_gram12_left := by decide +kernel

private def box21891_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram12_run0 0 0 2 4 (-85448375593677) true).map Grid.toRows)
private def box21891_8_gram12_right : Option (Grid 12) := box21891_8_gram12_rightRows.map Grid.ofRows
private theorem box21891_8_gram12_right_eq : splitChild? row21891Orientation.signs box21891_8_gram12_run0 0 0 2 4 (-85448375593677) true = box21891_8_gram12_right := by decide +kernel

private def box21891_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram12_left.bind (run row21891Orientation.signs 5 0x5431432143727642a341))).map Grid.toRows)
private def box21891_8_gram13_run0 : Option (Grid 12) := box21891_8_gram13_run0Rows.map Grid.ofRows
private theorem box21891_8_gram13_run0_eq : (box21891_8_gram12_left.bind (run row21891Orientation.signs 5 0x5431432143727642a341)) = box21891_8_gram13_run0 := by decide +kernel

private theorem box21891_8_gram13_run : box21891_8_gram12_left.bind (run row21891Orientation.signs 5 0x5431432143727642a341) = box21891_8_gram13_run0 :=
  box21891_8_gram13_run0_eq

private def box21891_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram13_run0 0 0 1 2 (67445619664259) false).map Grid.toRows)
private def box21891_8_gram13_left : Option (Grid 12) := box21891_8_gram13_leftRows.map Grid.ofRows
private theorem box21891_8_gram13_left_eq : splitChild? row21891Orientation.signs box21891_8_gram13_run0 0 0 1 2 (67445619664259) false = box21891_8_gram13_left := by decide +kernel

private def box21891_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram13_run0 0 0 1 2 (67445619664259) true).map Grid.toRows)
private def box21891_8_gram13_right : Option (Grid 12) := box21891_8_gram13_rightRows.map Grid.ofRows
private theorem box21891_8_gram13_right_eq : splitChild? row21891Orientation.signs box21891_8_gram13_run0 0 0 1 2 (67445619664259) true = box21891_8_gram13_right := by decide +kernel

private def box21891_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram13_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_8_gram14_run0 : Option (Grid 12) := box21891_8_gram14_run0Rows.map Grid.ofRows
private theorem box21891_8_gram14_run0_eq : (box21891_8_gram13_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_8_gram14_run0 := by decide +kernel

private theorem box21891_8_gram14_run : box21891_8_gram13_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_8_gram14_run0 :=
  box21891_8_gram14_run0_eq

def box21891_8_gram14 : Tree 12 := .close 2 0x31203251
private theorem box21891_8_gram14_checked : box21891_8_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram14_run (by decide +kernel)

private def box21891_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram13_right.bind (run row21891Orientation.signs 12 0xa851a051946061726072a142704285328271532140213210))).map Grid.toRows)
private def box21891_8_gram15_run0 : Option (Grid 12) := box21891_8_gram15_run0Rows.map Grid.ofRows
private theorem box21891_8_gram15_run0_eq : (box21891_8_gram13_right.bind (run row21891Orientation.signs 12 0xa851a051946061726072a142704285328271532140213210)) = box21891_8_gram15_run0 := by decide +kernel

private theorem box21891_8_gram15_run : box21891_8_gram13_right.bind (run row21891Orientation.signs 12 0xa851a051946061726072a142704285328271532140213210) = box21891_8_gram15_run0 :=
  box21891_8_gram15_run0_eq

private def box21891_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram15_run0 0 0 2 4 (-95984599126275) false).map Grid.toRows)
private def box21891_8_gram15_left : Option (Grid 12) := box21891_8_gram15_leftRows.map Grid.ofRows
private theorem box21891_8_gram15_left_eq : splitChild? row21891Orientation.signs box21891_8_gram15_run0 0 0 2 4 (-95984599126275) false = box21891_8_gram15_left := by decide +kernel

private def box21891_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram15_run0 0 0 2 4 (-95984599126275) true).map Grid.toRows)
private def box21891_8_gram15_right : Option (Grid 12) := box21891_8_gram15_rightRows.map Grid.ofRows
private theorem box21891_8_gram15_right_eq : splitChild? row21891Orientation.signs box21891_8_gram15_run0 0 0 2 4 (-95984599126275) true = box21891_8_gram15_right := by decide +kernel

private def box21891_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram15_left.bind (run row21891Orientation.signs 32 0x82a4a25384a2a3828462a832a321869098baa8b9a9b880a6a674869384939083a253a382a76298718671a8219760a94098baa8b9a9b886939083a2536372803297819871a75198baa8b9976275329871a821a3217321a9409283a2539143976298718271a051a321a960976094609260976471649243914360727642a342a1426142a042704243214021a240))).map Grid.toRows)
private def box21891_8_gram16_run0 : Option (Grid 12) := box21891_8_gram16_run0Rows.map Grid.ofRows
private theorem box21891_8_gram16_run0_eq : (box21891_8_gram15_left.bind (run row21891Orientation.signs 32 0x82a4a25384a2a3828462a832a321869098baa8b9a9b880a6a674869384939083a253a382a76298718671a8219760a94098baa8b9a9b886939083a2536372803297819871a75198baa8b9976275329871a821a3217321a9409283a2539143976298718271a051a321a960976094609260976471649243914360727642a342a1426142a042704243214021a240)) = box21891_8_gram16_run0 := by decide +kernel

private def box21891_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram16_run0.bind (run row21891Orientation.signs 32 0x82a4a25384a2a3828462a832a321869098baa8b9a9b880a6a674869384939083a253a382a76298718671a8219760a94098baa8b9a9b886939083a2536372803297819871a75198baa8b99762))).map Grid.toRows)
private def box21891_8_gram16_run32 : Option (Grid 12) := box21891_8_gram16_run32Rows.map Grid.ofRows
private theorem box21891_8_gram16_run32_eq : (box21891_8_gram16_run0.bind (run row21891Orientation.signs 32 0x82a4a25384a2a3828462a832a321869098baa8b9a9b880a6a674869384939083a253a382a76298718671a8219760a94098baa8b9a9b886939083a2536372803297819871a75198baa8b99762)) = box21891_8_gram16_run32 := by decide +kernel

private def box21891_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram16_run32.bind (run row21891Orientation.signs 6 0x82a4a25384a2a3828462a832))).map Grid.toRows)
private def box21891_8_gram16_run64 : Option (Grid 12) := box21891_8_gram16_run64Rows.map Grid.ofRows
private theorem box21891_8_gram16_run64_eq : (box21891_8_gram16_run32.bind (run row21891Orientation.signs 6 0x82a4a25384a2a3828462a832)) = box21891_8_gram16_run64 := by decide +kernel

private theorem box21891_8_gram16_run : box21891_8_gram15_left.bind (run row21891Orientation.signs 70 0x82a4a25384a2a3828462a832a321869098baa8b9a9b880a6a674869384939083a253a382a76298718671a8219760a94098baa8b9a9b886939083a2536372803297819871a75198baa8b9976275329871a821a3217321a9409283a2539143976298718271a051a321a960976094609260976471649243914360727642a342a1426142a042704243214021a240) = box21891_8_gram16_run64 :=
  run_from_eq row21891Orientation.signs 32 38 0x82a4a25384a2a3828462a832a321869098baa8b9a9b880a6a674869384939083a253a382a76298718671a8219760a94098baa8b9a9b886939083a2536372803297819871a75198baa8b9976275329871a821a3217321a9409283a2539143976298718271a051a321a960976094609260976471649243914360727642a342a1426142a042704243214021a240 box21891_8_gram16_run0_eq (run_from_eq row21891Orientation.signs 32 6 0x82a4a25384a2a3828462a832a321869098baa8b9a9b880a6a674869384939083a253a382a76298718671a8219760a94098baa8b9a9b886939083a2536372803297819871a75198baa8b99762 box21891_8_gram16_run32_eq (box21891_8_gram16_run64_eq))

def box21891_8_gram16 : Tree 12 := .close 70 0x82a4a25384a2a3828462a832a321869098baa8b9a9b880a6a674869384939083a253a382a76298718671a8219760a94098baa8b9a9b886939083a2536372803297819871a75198baa8b9976275329871a821a3217321a9409283a2539143976298718271a051a321a960976094609260976471649243914360727642a342a1426142a042704243214021a240
private theorem box21891_8_gram16_checked : box21891_8_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram16_run (by decide +kernel)

private def box21891_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram15_right.bind (run row21891Orientation.signs 18 0xa8b998719762a94092409143a9609460716492439043607276426142a042704243214021))).map Grid.toRows)
private def box21891_8_gram17_run0 : Option (Grid 12) := box21891_8_gram17_run0Rows.map Grid.ofRows
private theorem box21891_8_gram17_run0_eq : (box21891_8_gram15_right.bind (run row21891Orientation.signs 18 0xa8b998719762a94092409143a9609460716492439043607276426142a042704243214021)) = box21891_8_gram17_run0 := by decide +kernel

private theorem box21891_8_gram17_run : box21891_8_gram15_right.bind (run row21891Orientation.signs 18 0xa8b998719762a94092409143a9609460716492439043607276426142a042704243214021) = box21891_8_gram17_run0 :=
  box21891_8_gram17_run0_eq

private def box21891_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram17_run0 0 0 1 2 (75134673846586) false).map Grid.toRows)
private def box21891_8_gram17_left : Option (Grid 12) := box21891_8_gram17_leftRows.map Grid.ofRows
private theorem box21891_8_gram17_left_eq : splitChild? row21891Orientation.signs box21891_8_gram17_run0 0 0 1 2 (75134673846586) false = box21891_8_gram17_left := by decide +kernel

private def box21891_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram17_run0 0 0 1 2 (75134673846586) true).map Grid.toRows)
private def box21891_8_gram17_right : Option (Grid 12) := box21891_8_gram17_rightRows.map Grid.ofRows
private theorem box21891_8_gram17_right_eq : splitChild? row21891Orientation.signs box21891_8_gram17_run0 0 0 1 2 (75134673846586) true = box21891_8_gram17_right := by decide +kernel

private def box21891_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram17_left.bind (run row21891Orientation.signs 22 0xa8b9a9b89871a8219760a940a24098baa854a154a05491439043853284328132827154215321432140213210))).map Grid.toRows)
private def box21891_8_gram18_run0 : Option (Grid 12) := box21891_8_gram18_run0Rows.map Grid.ofRows
private theorem box21891_8_gram18_run0_eq : (box21891_8_gram17_left.bind (run row21891Orientation.signs 22 0xa8b9a9b89871a8219760a940a24098baa854a154a05491439043853284328132827154215321432140213210)) = box21891_8_gram18_run0 := by decide +kernel

private theorem box21891_8_gram18_run : box21891_8_gram17_left.bind (run row21891Orientation.signs 22 0xa8b9a9b89871a8219760a940a24098baa854a154a05491439043853284328132827154215321432140213210) = box21891_8_gram18_run0 :=
  box21891_8_gram18_run0_eq

def box21891_8_gram18 : Tree 12 := .close 22 0xa8b9a9b89871a8219760a940a24098baa854a154a05491439043853284328132827154215321432140213210
private theorem box21891_8_gram18_checked : box21891_8_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram18_run (by decide +kernel)

private def box21891_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram17_right.bind (run row21891Orientation.signs 26 0x98baa8b9a9b89871a8219760a940a24098ba7164a854a154a0549143904361428532843281328271542143217021502140213210))).map Grid.toRows)
private def box21891_8_gram19_run0 : Option (Grid 12) := box21891_8_gram19_run0Rows.map Grid.ofRows
private theorem box21891_8_gram19_run0_eq : (box21891_8_gram17_right.bind (run row21891Orientation.signs 26 0x98baa8b9a9b89871a8219760a940a24098ba7164a854a154a0549143904361428532843281328271542143217021502140213210)) = box21891_8_gram19_run0 := by decide +kernel

private theorem box21891_8_gram19_run : box21891_8_gram17_right.bind (run row21891Orientation.signs 26 0x98baa8b9a9b89871a8219760a940a24098ba7164a854a154a0549143904361428532843281328271542143217021502140213210) = box21891_8_gram19_run0 :=
  box21891_8_gram19_run0_eq

def box21891_8_gram19 : Tree 12 := .close 26 0x98baa8b9a9b89871a8219760a940a24098ba7164a854a154a0549143904361428532843281328271542143217021502140213210
private theorem box21891_8_gram19_checked : box21891_8_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box21891_8_gram19_run (by decide +kernel)

def box21891_8_gram17 : Tree 12 := .split 18 0xa8b998719762a94092409143a9609460716492439043607276426142a042704243214021 1 2 (75134673846586) box21891_8_gram18 box21891_8_gram19
private theorem box21891_8_gram17_checked : box21891_8_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram17_run box21891_8_gram17_left_eq box21891_8_gram17_right_eq box21891_8_gram18_checked box21891_8_gram19_checked

def box21891_8_gram15 : Tree 12 := .split 12 0xa851a051946061726072a142704285328271532140213210 2 4 (-95984599126275) box21891_8_gram16 box21891_8_gram17
private theorem box21891_8_gram15_checked : box21891_8_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram15_run box21891_8_gram15_left_eq box21891_8_gram15_right_eq box21891_8_gram16_checked box21891_8_gram17_checked

def box21891_8_gram13 : Tree 12 := .split 5 0x5431432143727642a341 1 2 (67445619664259) box21891_8_gram14 box21891_8_gram15
private theorem box21891_8_gram13_checked : box21891_8_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_8_gram13_run box21891_8_gram13_left_eq box21891_8_gram13_right_eq box21891_8_gram14_checked box21891_8_gram15_checked

private def box21891_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram12_right.bind (run row21891Orientation.signs 7 0x6172607276427042a34154314321))).map Grid.toRows)
private def box21891_8_gram20_run0 : Option (Grid 12) := box21891_8_gram20_run0Rows.map Grid.ofRows
private theorem box21891_8_gram20_run0_eq : (box21891_8_gram12_right.bind (run row21891Orientation.signs 7 0x6172607276427042a34154314321)) = box21891_8_gram20_run0 := by decide +kernel

private theorem box21891_8_gram20_run : box21891_8_gram12_right.bind (run row21891Orientation.signs 7 0x6172607276427042a34154314321) = box21891_8_gram20_run0 :=
  box21891_8_gram20_run0_eq

private def box21891_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram20_run0 0 0 1 2 (67445619664259) false).map Grid.toRows)
private def box21891_8_gram20_left : Option (Grid 12) := box21891_8_gram20_leftRows.map Grid.ofRows
private theorem box21891_8_gram20_left_eq : splitChild? row21891Orientation.signs box21891_8_gram20_run0 0 0 1 2 (67445619664259) false = box21891_8_gram20_left := by decide +kernel

private def box21891_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram20_run0 0 0 1 2 (67445619664259) true).map Grid.toRows)
private def box21891_8_gram20_right : Option (Grid 12) := box21891_8_gram20_rightRows.map Grid.ofRows
private theorem box21891_8_gram20_right_eq : splitChild? row21891Orientation.signs box21891_8_gram20_run0 0 0 1 2 (67445619664259) true = box21891_8_gram20_right := by decide +kernel

private def box21891_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram20_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_8_gram21_run0 : Option (Grid 12) := box21891_8_gram21_run0Rows.map Grid.ofRows
private theorem box21891_8_gram21_run0_eq : (box21891_8_gram20_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_8_gram21_run0 := by decide +kernel

private theorem box21891_8_gram21_run : box21891_8_gram20_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_8_gram21_run0 :=
  box21891_8_gram21_run0_eq

def box21891_8_gram21 : Tree 12 := .close 2 0x31203251
private theorem box21891_8_gram21_checked : box21891_8_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram21_run (by decide +kernel)

private def box21891_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram20_right.bind (run row21891Orientation.signs 11 0x94609043946090439460827140515421532143213210))).map Grid.toRows)
private def box21891_8_gram22_run0 : Option (Grid 12) := box21891_8_gram22_run0Rows.map Grid.ofRows
private theorem box21891_8_gram22_run0_eq : (box21891_8_gram20_right.bind (run row21891Orientation.signs 11 0x94609043946090439460827140515421532143213210)) = box21891_8_gram22_run0 := by decide +kernel

private theorem box21891_8_gram22_run : box21891_8_gram20_right.bind (run row21891Orientation.signs 11 0x94609043946090439460827140515421532143213210) = box21891_8_gram22_run0 :=
  box21891_8_gram22_run0_eq

private def box21891_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram22_run0 0 0 2 4 (-74912152061080) false).map Grid.toRows)
private def box21891_8_gram22_left : Option (Grid 12) := box21891_8_gram22_leftRows.map Grid.ofRows
private theorem box21891_8_gram22_left_eq : splitChild? row21891Orientation.signs box21891_8_gram22_run0 0 0 2 4 (-74912152061080) false = box21891_8_gram22_left := by decide +kernel

private def box21891_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram22_run0 0 0 2 4 (-74912152061080) true).map Grid.toRows)
private def box21891_8_gram22_right : Option (Grid 12) := box21891_8_gram22_rightRows.map Grid.ofRows
private theorem box21891_8_gram22_right_eq : splitChild? row21891Orientation.signs box21891_8_gram22_run0 0 0 2 4 (-74912152061080) true = box21891_8_gram22_right := by decide +kernel

private def box21891_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram22_left.bind (run row21891Orientation.signs 23 0xa8b998719762a940a2409240924391439043a05194607164a154904360727642a1426142a0427042405154214321))).map Grid.toRows)
private def box21891_8_gram23_run0 : Option (Grid 12) := box21891_8_gram23_run0Rows.map Grid.ofRows
private theorem box21891_8_gram23_run0_eq : (box21891_8_gram22_left.bind (run row21891Orientation.signs 23 0xa8b998719762a940a2409240924391439043a05194607164a154904360727642a1426142a0427042405154214321)) = box21891_8_gram23_run0 := by decide +kernel

private theorem box21891_8_gram23_run : box21891_8_gram22_left.bind (run row21891Orientation.signs 23 0xa8b998719762a940a2409240924391439043a05194607164a154904360727642a1426142a0427042405154214321) = box21891_8_gram23_run0 :=
  box21891_8_gram23_run0_eq

private def box21891_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram23_run0 0 0 1 2 (75134673846586) false).map Grid.toRows)
private def box21891_8_gram23_left : Option (Grid 12) := box21891_8_gram23_leftRows.map Grid.ofRows
private theorem box21891_8_gram23_left_eq : splitChild? row21891Orientation.signs box21891_8_gram23_run0 0 0 1 2 (75134673846586) false = box21891_8_gram23_left := by decide +kernel

private def box21891_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram23_run0 0 0 1 2 (75134673846586) true).map Grid.toRows)
private def box21891_8_gram23_right : Option (Grid 12) := box21891_8_gram23_rightRows.map Grid.ofRows
private theorem box21891_8_gram23_right_eq : splitChild? row21891Orientation.signs box21891_8_gram23_run0 0 0 1 2 (75134673846586) true = box21891_8_gram23_right := by decide +kernel

private def box21891_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram23_left.bind (run row21891Orientation.signs 25 0x98baa8b9a9b89871a821a940a24098baa854a154a05484939143904371428532843281328271a85140518521542143215021))).map Grid.toRows)
private def box21891_8_gram24_run0 : Option (Grid 12) := box21891_8_gram24_run0Rows.map Grid.ofRows
private theorem box21891_8_gram24_run0_eq : (box21891_8_gram23_left.bind (run row21891Orientation.signs 25 0x98baa8b9a9b89871a821a940a24098baa854a154a05484939143904371428532843281328271a85140518521542143215021)) = box21891_8_gram24_run0 := by decide +kernel

private theorem box21891_8_gram24_run : box21891_8_gram23_left.bind (run row21891Orientation.signs 25 0x98baa8b9a9b89871a821a940a24098baa854a154a05484939143904371428532843281328271a85140518521542143215021) = box21891_8_gram24_run0 :=
  box21891_8_gram24_run0_eq

def box21891_8_gram24 : Tree 12 := .close 25 0x98baa8b9a9b89871a821a940a24098baa854a154a05484939143904371428532843281328271a85140518521542143215021
private theorem box21891_8_gram24_checked : box21891_8_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram24_run (by decide +kernel)

private def box21891_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram23_right.bind (run row21891Orientation.signs 32 0x976297819281924098baa8b9a9b8914398718271a8219460a940a24098baa854a154a054849391439043714285328432813282714051a82154215321432150213210))).map Grid.toRows)
private def box21891_8_gram25_run0 : Option (Grid 12) := box21891_8_gram25_run0Rows.map Grid.ofRows
private theorem box21891_8_gram25_run0_eq : (box21891_8_gram23_right.bind (run row21891Orientation.signs 32 0x976297819281924098baa8b9a9b8914398718271a8219460a940a24098baa854a154a054849391439043714285328432813282714051a82154215321432150213210)) = box21891_8_gram25_run0 := by decide +kernel

private def box21891_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram25_run0.bind (run row21891Orientation.signs 1 0x9762))).map Grid.toRows)
private def box21891_8_gram25_run32 : Option (Grid 12) := box21891_8_gram25_run32Rows.map Grid.ofRows
private theorem box21891_8_gram25_run32_eq : (box21891_8_gram25_run0.bind (run row21891Orientation.signs 1 0x9762)) = box21891_8_gram25_run32 := by decide +kernel

private theorem box21891_8_gram25_run : box21891_8_gram23_right.bind (run row21891Orientation.signs 33 0x976297819281924098baa8b9a9b8914398718271a8219460a940a24098baa854a154a054849391439043714285328432813282714051a82154215321432150213210) = box21891_8_gram25_run32 :=
  run_from_eq row21891Orientation.signs 32 1 0x976297819281924098baa8b9a9b8914398718271a8219460a940a24098baa854a154a054849391439043714285328432813282714051a82154215321432150213210 box21891_8_gram25_run0_eq (box21891_8_gram25_run32_eq)

def box21891_8_gram25 : Tree 12 := .close 33 0x976297819281924098baa8b9a9b8914398718271a8219460a940a24098baa854a154a054849391439043714285328432813282714051a82154215321432150213210
private theorem box21891_8_gram25_checked : box21891_8_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box21891_8_gram25_run (by decide +kernel)

def box21891_8_gram23 : Tree 12 := .split 23 0xa8b998719762a940a2409240924391439043a05194607164a154904360727642a1426142a0427042405154214321 1 2 (75134673846586) box21891_8_gram24 box21891_8_gram25
private theorem box21891_8_gram23_checked : box21891_8_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box21891_8_gram23_run box21891_8_gram23_left_eq box21891_8_gram23_right_eq box21891_8_gram24_checked box21891_8_gram25_checked

private def box21891_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram22_right.bind (run row21891Orientation.signs 32 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a86598719460a94098baa8b9a6b9a8658674849392439043976298719460a940924098baa8b9a6b9924391439043976298719460a940924098baa8b992439143904397629871a8219460a94092409243914390439762853284328671827165419460a24092407164a154a0549243904386726072764273426142a0427042405154214321))).map Grid.toRows)
private def box21891_8_gram26_run0 : Option (Grid 12) := box21891_8_gram26_run0Rows.map Grid.ofRows
private theorem box21891_8_gram26_run0_eq : (box21891_8_gram22_right.bind (run row21891Orientation.signs 32 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a86598719460a94098baa8b9a6b9a8658674849392439043976298719460a940924098baa8b9a6b9924391439043976298719460a940924098baa8b992439143904397629871a8219460a94092409243914390439762853284328671827165419460a24092407164a154a0549243904386726072764273426142a0427042405154214321)) = box21891_8_gram26_run0 := by decide +kernel

private def box21891_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram26_run0.bind (run row21891Orientation.signs 32 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a86598719460a94098baa8b9a6b9a8658674849392439043976298719460a940924098baa8b9a6b9924391439043976298719460a940924098baa8b99243914390439762))).map Grid.toRows)
private def box21891_8_gram26_run32 : Option (Grid 12) := box21891_8_gram26_run32Rows.map Grid.ofRows
private theorem box21891_8_gram26_run32_eq : (box21891_8_gram26_run0.bind (run row21891Orientation.signs 32 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a86598719460a94098baa8b9a6b9a8658674849392439043976298719460a940924098baa8b9a6b9924391439043976298719460a940924098baa8b99243914390439762)) = box21891_8_gram26_run32 := by decide +kernel

private def box21891_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram26_run32.bind (run row21891Orientation.signs 32 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a8659871))).map Grid.toRows)
private def box21891_8_gram26_run64 : Option (Grid 12) := box21891_8_gram26_run64Rows.map Grid.ofRows
private theorem box21891_8_gram26_run64_eq : (box21891_8_gram26_run32.bind (run row21891Orientation.signs 32 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a8659871)) = box21891_8_gram26_run64 := by decide +kernel

private def box21891_8_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram26_run64.bind (run row21891Orientation.signs 13 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a640))).map Grid.toRows)
private def box21891_8_gram26_run96 : Option (Grid 12) := box21891_8_gram26_run96Rows.map Grid.ofRows
private theorem box21891_8_gram26_run96_eq : (box21891_8_gram26_run64.bind (run row21891Orientation.signs 13 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a640)) = box21891_8_gram26_run96 := by decide +kernel

private theorem box21891_8_gram26_run : box21891_8_gram22_right.bind (run row21891Orientation.signs 109 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a86598719460a94098baa8b9a6b9a8658674849392439043976298719460a940924098baa8b9a6b9924391439043976298719460a940924098baa8b992439143904397629871a8219460a94092409243914390439762853284328671827165419460a24092407164a154a0549243904386726072764273426142a0427042405154214321) = box21891_8_gram26_run96 :=
  run_from_eq row21891Orientation.signs 32 77 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a86598719460a94098baa8b9a6b9a8658674849392439043976298719460a940924098baa8b9a6b9924391439043976298719460a940924098baa8b992439143904397629871a8219460a94092409243914390439762853284328671827165419460a24092407164a154a0549243904386726072764273426142a0427042405154214321 box21891_8_gram26_run0_eq (run_from_eq row21891Orientation.signs 32 45 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a86598719460a94098baa8b9a6b9a8658674849392439043976298719460a940924098baa8b9a6b9924391439043976298719460a940924098baa8b99243914390439762 box21891_8_gram26_run32_eq (run_from_eq row21891Orientation.signs 32 13 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a8659871 box21891_8_gram26_run64_eq (box21891_8_gram26_run96_eq)))

private def box21891_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram26_run96 0 0 1 2 (75134673846586) false).map Grid.toRows)
private def box21891_8_gram26_left : Option (Grid 12) := box21891_8_gram26_leftRows.map Grid.ofRows
private theorem box21891_8_gram26_left_eq : splitChild? row21891Orientation.signs box21891_8_gram26_run96 0 0 1 2 (75134673846586) false = box21891_8_gram26_left := by decide +kernel

private def box21891_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram26_run96 0 0 1 2 (75134673846586) true).map Grid.toRows)
private def box21891_8_gram26_right : Option (Grid 12) := box21891_8_gram26_rightRows.map Grid.ofRows
private theorem box21891_8_gram26_right_eq : splitChild? row21891Orientation.signs box21891_8_gram26_run96 0 0 1 2 (75134673846586) true = box21891_8_gram26_right := by decide +kernel

private def box21891_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram26_left.bind (run row21891Orientation.signs 15 0xa382a352a2818271a251a8b9a9b8a854a154853284328132827154214321))).map Grid.toRows)
private def box21891_8_gram27_run0 : Option (Grid 12) := box21891_8_gram27_run0Rows.map Grid.ofRows
private theorem box21891_8_gram27_run0_eq : (box21891_8_gram26_left.bind (run row21891Orientation.signs 15 0xa382a352a2818271a251a8b9a9b8a854a154853284328132827154214321)) = box21891_8_gram27_run0 := by decide +kernel

private theorem box21891_8_gram27_run : box21891_8_gram26_left.bind (run row21891Orientation.signs 15 0xa382a352a2818271a251a8b9a9b8a854a154853284328132827154214321) = box21891_8_gram27_run0 :=
  box21891_8_gram27_run0_eq

def box21891_8_gram27 : Tree 12 := .close 15 0xa382a352a2818271a251a8b9a9b8a854a154853284328132827154214321
private theorem box21891_8_gram27_checked : box21891_8_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram27_run (by decide +kernel)

private def box21891_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram26_right.bind (run row21891Orientation.signs 29 0xa253a382a352a2818271a251a8b9a9b8a186867585a47164a854a154849361428532753284328132827165415421732153214321a940a6403210))).map Grid.toRows)
private def box21891_8_gram28_run0 : Option (Grid 12) := box21891_8_gram28_run0Rows.map Grid.ofRows
private theorem box21891_8_gram28_run0_eq : (box21891_8_gram26_right.bind (run row21891Orientation.signs 29 0xa253a382a352a2818271a251a8b9a9b8a186867585a47164a854a154849361428532753284328132827165415421732153214321a940a6403210)) = box21891_8_gram28_run0 := by decide +kernel

private theorem box21891_8_gram28_run : box21891_8_gram26_right.bind (run row21891Orientation.signs 29 0xa253a382a352a2818271a251a8b9a9b8a186867585a47164a854a154849361428532753284328132827165415421732153214321a940a6403210) = box21891_8_gram28_run0 :=
  box21891_8_gram28_run0_eq

def box21891_8_gram28 : Tree 12 := .close 29 0xa253a382a352a2818271a251a8b9a9b8a186867585a47164a854a154849361428532753284328132827165415421732153214321a940a6403210
private theorem box21891_8_gram28_checked : box21891_8_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box21891_8_gram28_run (by decide +kernel)

def box21891_8_gram26 : Tree 12 := .split 109 0x98baa8b9a086a865a940a64098baa8b985a6a086a865a940a64098baa8b985a6a086a865a94098baa8b9a6b985a6a086a8659871a94098baa8b9a6b985a6a08691439762a940924098baa8b9a086a86598baa8b9a6b9a86598719460a94098baa8b9a6b9a8658674849392439043976298719460a940924098baa8b9a6b9924391439043976298719460a940924098baa8b992439143904397629871a8219460a94092409243914390439762853284328671827165419460a24092407164a154a0549243904386726072764273426142a0427042405154214321 1 2 (75134673846586) box21891_8_gram27 box21891_8_gram28
private theorem box21891_8_gram26_checked : box21891_8_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram26_run box21891_8_gram26_left_eq box21891_8_gram26_right_eq box21891_8_gram27_checked box21891_8_gram28_checked

def box21891_8_gram22 : Tree 12 := .split 11 0x94609043946090439460827140515421532143213210 2 4 (-74912152061080) box21891_8_gram23 box21891_8_gram26
private theorem box21891_8_gram22_checked : box21891_8_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram22_run box21891_8_gram22_left_eq box21891_8_gram22_right_eq box21891_8_gram23_checked box21891_8_gram26_checked

def box21891_8_gram20 : Tree 12 := .split 7 0x6172607276427042a34154314321 1 2 (67445619664259) box21891_8_gram21 box21891_8_gram22
private theorem box21891_8_gram20_checked : box21891_8_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram20_run box21891_8_gram20_left_eq box21891_8_gram20_right_eq box21891_8_gram21_checked box21891_8_gram22_checked

def box21891_8_gram12 : Tree 12 := .split 13 0xa0513210215332102153a1427051532150213210215332102153 2 4 (-85448375593677) box21891_8_gram13 box21891_8_gram20
theorem box21891_8_gram12_checked : box21891_8_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_8_gram12_run box21891_8_gram12_left_eq box21891_8_gram12_right_eq box21891_8_gram13_checked box21891_8_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
