module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box04.Bounds

/-! # Gram checks for row 21891 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram0_right.bind (run row21891Orientation.signs 8 0x21533210215321303210215332102153))).map Grid.toRows)
private def box21891_4_gram12_run0 : Option (Grid 12) := box21891_4_gram12_run0Rows.map Grid.ofRows
private theorem box21891_4_gram12_run0_eq : (box21891_4_gram0_right.bind (run row21891Orientation.signs 8 0x21533210215321303210215332102153)) = box21891_4_gram12_run0 := by decide +kernel

private theorem box21891_4_gram12_run : box21891_4_gram0_right.bind (run row21891Orientation.signs 8 0x21533210215321303210215332102153) = box21891_4_gram12_run0 :=
  box21891_4_gram12_run0_eq

private def box21891_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram12_run0 0 0 2 4 (-61850341104026) false).map Grid.toRows)
private def box21891_4_gram12_left : Option (Grid 12) := box21891_4_gram12_leftRows.map Grid.ofRows
private theorem box21891_4_gram12_left_eq : splitChild? row21891Orientation.signs box21891_4_gram12_run0 0 0 2 4 (-61850341104026) false = box21891_4_gram12_left := by decide +kernel

private def box21891_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram12_run0 0 0 2 4 (-61850341104026) true).map Grid.toRows)
private def box21891_4_gram12_right : Option (Grid 12) := box21891_4_gram12_rightRows.map Grid.ofRows
private theorem box21891_4_gram12_right_eq : splitChild? row21891Orientation.signs box21891_4_gram12_run0 0 0 2 4 (-61850341104026) true = box21891_4_gram12_right := by decide +kernel

private theorem box21891_4_gram13_run : box21891_4_gram12_left.bind (run row21891Orientation.signs 0 0x0) = box21891_4_gram12_left :=
  run_from_zero row21891Orientation.signs 0 box21891_4_gram12_left

private def box21891_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram12_left 0 0 1 2 (79668710669709) false).map Grid.toRows)
private def box21891_4_gram13_left : Option (Grid 12) := box21891_4_gram13_leftRows.map Grid.ofRows
private theorem box21891_4_gram13_left_eq : splitChild? row21891Orientation.signs box21891_4_gram12_left 0 0 1 2 (79668710669709) false = box21891_4_gram13_left := by decide +kernel

private def box21891_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram12_left 0 0 1 2 (79668710669709) true).map Grid.toRows)
private def box21891_4_gram13_right : Option (Grid 12) := box21891_4_gram13_rightRows.map Grid.ofRows
private theorem box21891_4_gram13_right_eq : splitChild? row21891Orientation.signs box21891_4_gram12_left 0 0 1 2 (79668710669709) true = box21891_4_gram13_right := by decide +kernel

private def box21891_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram13_left.bind (run row21891Orientation.signs 15 0x21537051a34154314321321021534372a142532150213210215332515321))).map Grid.toRows)
private def box21891_4_gram14_run0 : Option (Grid 12) := box21891_4_gram14_run0Rows.map Grid.ofRows
private theorem box21891_4_gram14_run0_eq : (box21891_4_gram13_left.bind (run row21891Orientation.signs 15 0x21537051a34154314321321021534372a142532150213210215332515321)) = box21891_4_gram14_run0 := by decide +kernel

private theorem box21891_4_gram14_run : box21891_4_gram13_left.bind (run row21891Orientation.signs 15 0x21537051a34154314321321021534372a142532150213210215332515321) = box21891_4_gram14_run0 :=
  box21891_4_gram14_run0_eq

private def box21891_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram14_run0 0 0 2 4 (-83823041692084) false).map Grid.toRows)
private def box21891_4_gram14_left : Option (Grid 12) := box21891_4_gram14_leftRows.map Grid.ofRows
private theorem box21891_4_gram14_left_eq : splitChild? row21891Orientation.signs box21891_4_gram14_run0 0 0 2 4 (-83823041692084) false = box21891_4_gram14_left := by decide +kernel

private def box21891_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram14_run0 0 0 2 4 (-83823041692084) true).map Grid.toRows)
private def box21891_4_gram14_right : Option (Grid 12) := box21891_4_gram14_rightRows.map Grid.ofRows
private theorem box21891_4_gram14_right_eq : splitChild? row21891Orientation.signs box21891_4_gram14_run0 0 0 2 4 (-83823041692084) true = box21891_4_gram14_right := by decide +kernel

private def box21891_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram14_left.bind (run row21891Orientation.signs 8 0x9460a051405161726072764270425421))).map Grid.toRows)
private def box21891_4_gram15_run0 : Option (Grid 12) := box21891_4_gram15_run0Rows.map Grid.ofRows
private theorem box21891_4_gram15_run0_eq : (box21891_4_gram14_left.bind (run row21891Orientation.signs 8 0x9460a051405161726072764270425421)) = box21891_4_gram15_run0 := by decide +kernel

private theorem box21891_4_gram15_run : box21891_4_gram14_left.bind (run row21891Orientation.signs 8 0x9460a051405161726072764270425421) = box21891_4_gram15_run0 :=
  box21891_4_gram15_run0_eq

private def box21891_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram15_run0 0 0 1 2 (64099544533131) false).map Grid.toRows)
private def box21891_4_gram15_left : Option (Grid 12) := box21891_4_gram15_leftRows.map Grid.ofRows
private theorem box21891_4_gram15_left_eq : splitChild? row21891Orientation.signs box21891_4_gram15_run0 0 0 1 2 (64099544533131) false = box21891_4_gram15_left := by decide +kernel

private def box21891_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram15_run0 0 0 1 2 (64099544533131) true).map Grid.toRows)
private def box21891_4_gram15_right : Option (Grid 12) := box21891_4_gram15_rightRows.map Grid.ofRows
private theorem box21891_4_gram15_right_eq : splitChild? row21891Orientation.signs box21891_4_gram15_run0 0 0 1 2 (64099544533131) true = box21891_4_gram15_right := by decide +kernel

private def box21891_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram15_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a874a754985395438532753284328271a751435175215421732153214321a9609460a640213032107164a154a0542153904361726072714261425432435132514051543154215321432170215021))).map Grid.toRows)
private def box21891_4_gram16_run0 : Option (Grid 12) := box21891_4_gram16_run0Rows.map Grid.ofRows
private theorem box21891_4_gram16_run0_eq : (box21891_4_gram15_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a874a754985395438532753284328271a751435175215421732153214321a9609460a640213032107164a154a0542153904361726072714261425432435132514051543154215321432170215021)) = box21891_4_gram16_run0 := by decide +kernel

private def box21891_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram16_run0.bind (run row21891Orientation.signs 10 0x98baa8b9a9b8a874a75498539543853275328432))).map Grid.toRows)
private def box21891_4_gram16_run32 : Option (Grid 12) := box21891_4_gram16_run32Rows.map Grid.ofRows
private theorem box21891_4_gram16_run32_eq : (box21891_4_gram16_run0.bind (run row21891Orientation.signs 10 0x98baa8b9a9b8a874a75498539543853275328432)) = box21891_4_gram16_run32 := by decide +kernel

private theorem box21891_4_gram16_run : box21891_4_gram15_left.bind (run row21891Orientation.signs 42 0x98baa8b9a9b8a874a754985395438532753284328271a751435175215421732153214321a9609460a640213032107164a154a0542153904361726072714261425432435132514051543154215321432170215021) = box21891_4_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 10 0x98baa8b9a9b8a874a754985395438532753284328271a751435175215421732153214321a9609460a640213032107164a154a0542153904361726072714261425432435132514051543154215321432170215021 box21891_4_gram16_run0_eq (box21891_4_gram16_run32_eq)

def box21891_4_gram16 : Tree 12 := .close 42 0x98baa8b9a9b8a874a754985395438532753284328271a751435175215421732153214321a9609460a640213032107164a154a0542153904361726072714261425432435132514051543154215321432170215021
private theorem box21891_4_gram16_checked : box21891_4_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram16_run (by decide +kernel)

private def box21891_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram15_right.bind (run row21891Orientation.signs 10 0xa0517321716492436172a1427142532143213210))).map Grid.toRows)
private def box21891_4_gram17_run0 : Option (Grid 12) := box21891_4_gram17_run0Rows.map Grid.ofRows
private theorem box21891_4_gram17_run0_eq : (box21891_4_gram15_right.bind (run row21891Orientation.signs 10 0xa0517321716492436172a1427142532143213210)) = box21891_4_gram17_run0 := by decide +kernel

private theorem box21891_4_gram17_run : box21891_4_gram15_right.bind (run row21891Orientation.signs 10 0xa0517321716492436172a1427142532143213210) = box21891_4_gram17_run0 :=
  box21891_4_gram17_run0_eq

private def box21891_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram17_run0 0 0 2 4 (-94809391986113) false).map Grid.toRows)
private def box21891_4_gram17_left : Option (Grid 12) := box21891_4_gram17_leftRows.map Grid.ofRows
private theorem box21891_4_gram17_left_eq : splitChild? row21891Orientation.signs box21891_4_gram17_run0 0 0 2 4 (-94809391986113) false = box21891_4_gram17_left := by decide +kernel

private def box21891_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram17_run0 0 0 2 4 (-94809391986113) true).map Grid.toRows)
private def box21891_4_gram17_right : Option (Grid 12) := box21891_4_gram17_rightRows.map Grid.ofRows
private theorem box21891_4_gram17_right_eq : splitChild? row21891Orientation.signs box21891_4_gram17_run0 0 0 2 4 (-94809391986113) true = box21891_4_gram17_right := by decide +kernel

private def box21891_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram17_left.bind (run row21891Orientation.signs 32 0x918681768693918363728132987186718271732198baa8b9a9b87164869391436172a8328132978198718271a96097609460a6407164a3549163a25363726172607297627642a34273426142a0427042a341542143214021a240))).map Grid.toRows)
private def box21891_4_gram18_run0 : Option (Grid 12) := box21891_4_gram18_run0Rows.map Grid.ofRows
private theorem box21891_4_gram18_run0_eq : (box21891_4_gram17_left.bind (run row21891Orientation.signs 32 0x918681768693918363728132987186718271732198baa8b9a9b87164869391436172a8328132978198718271a96097609460a6407164a3549163a25363726172607297627642a34273426142a0427042a341542143214021a240)) = box21891_4_gram18_run0 := by decide +kernel

private def box21891_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram18_run0.bind (run row21891Orientation.signs 13 0x918681768693918363728132987186718271732198baa8b9a9b8))).map Grid.toRows)
private def box21891_4_gram18_run32 : Option (Grid 12) := box21891_4_gram18_run32Rows.map Grid.ofRows
private theorem box21891_4_gram18_run32_eq : (box21891_4_gram18_run0.bind (run row21891Orientation.signs 13 0x918681768693918363728132987186718271732198baa8b9a9b8)) = box21891_4_gram18_run32 := by decide +kernel

private theorem box21891_4_gram18_run : box21891_4_gram17_left.bind (run row21891Orientation.signs 45 0x918681768693918363728132987186718271732198baa8b9a9b87164869391436172a8328132978198718271a96097609460a6407164a3549163a25363726172607297627642a34273426142a0427042a341542143214021a240) = box21891_4_gram18_run32 :=
  run_from_eq row21891Orientation.signs 32 13 0x918681768693918363728132987186718271732198baa8b9a9b87164869391436172a8328132978198718271a96097609460a6407164a3549163a25363726172607297627642a34273426142a0427042a341542143214021a240 box21891_4_gram18_run0_eq (box21891_4_gram18_run32_eq)

def box21891_4_gram18 : Tree 12 := .close 45 0x918681768693918363728132987186718271732198baa8b9a9b87164869391436172a8328132978198718271a96097609460a6407164a3549163a25363726172607297627642a34273426142a0427042a341542143214021a240
private theorem box21891_4_gram18_checked : box21891_4_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram18_run (by decide +kernel)

private def box21891_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram17_right.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85484938532843298718271a94098baa8b991439762a832813298718271a960976094609260a640a2407164a354a054924391439043607297627642a3426142a0427042542143214021))).map Grid.toRows)
private def box21891_4_gram19_run0 : Option (Grid 12) := box21891_4_gram19_run0Rows.map Grid.ofRows
private theorem box21891_4_gram19_run0_eq : (box21891_4_gram17_right.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85484938532843298718271a94098baa8b991439762a832813298718271a960976094609260a640a2407164a354a054924391439043607297627642a3426142a0427042542143214021)) = box21891_4_gram19_run0 := by decide +kernel

private def box21891_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram19_run0.bind (run row21891Orientation.signs 7 0xa8b9a9b8a8548493853284329871))).map Grid.toRows)
private def box21891_4_gram19_run32 : Option (Grid 12) := box21891_4_gram19_run32Rows.map Grid.ofRows
private theorem box21891_4_gram19_run32_eq : (box21891_4_gram19_run0.bind (run row21891Orientation.signs 7 0xa8b9a9b8a8548493853284329871)) = box21891_4_gram19_run32 := by decide +kernel

private theorem box21891_4_gram19_run : box21891_4_gram17_right.bind (run row21891Orientation.signs 39 0xa8b9a9b8a85484938532843298718271a94098baa8b991439762a832813298718271a960976094609260a640a2407164a354a054924391439043607297627642a3426142a0427042542143214021) = box21891_4_gram19_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0xa8b9a9b8a85484938532843298718271a94098baa8b991439762a832813298718271a960976094609260a640a2407164a354a054924391439043607297627642a3426142a0427042542143214021 box21891_4_gram19_run0_eq (box21891_4_gram19_run32_eq)

def box21891_4_gram19 : Tree 12 := .close 39 0xa8b9a9b8a85484938532843298718271a94098baa8b991439762a832813298718271a960976094609260a640a2407164a354a054924391439043607297627642a3426142a0427042542143214021
private theorem box21891_4_gram19_checked : box21891_4_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box21891_4_gram19_run (by decide +kernel)

def box21891_4_gram17 : Tree 12 := .split 10 0xa0517321716492436172a1427142532143213210 2 4 (-94809391986113) box21891_4_gram18 box21891_4_gram19
private theorem box21891_4_gram17_checked : box21891_4_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram17_run box21891_4_gram17_left_eq box21891_4_gram17_right_eq box21891_4_gram18_checked box21891_4_gram19_checked

def box21891_4_gram15 : Tree 12 := .split 8 0x9460a051405161726072764270425421 1 2 (64099544533131) box21891_4_gram16 box21891_4_gram17
private theorem box21891_4_gram15_checked : box21891_4_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box21891_4_gram15_run box21891_4_gram15_left_eq box21891_4_gram15_right_eq box21891_4_gram16_checked box21891_4_gram17_checked

private def box21891_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram14_right.bind (run row21891Orientation.signs 14 0x94609043946071649043614243514051617260727642704254324321))).map Grid.toRows)
private def box21891_4_gram20_run0 : Option (Grid 12) := box21891_4_gram20_run0Rows.map Grid.ofRows
private theorem box21891_4_gram20_run0_eq : (box21891_4_gram14_right.bind (run row21891Orientation.signs 14 0x94609043946071649043614243514051617260727642704254324321)) = box21891_4_gram20_run0 := by decide +kernel

private theorem box21891_4_gram20_run : box21891_4_gram14_right.bind (run row21891Orientation.signs 14 0x94609043946071649043614243514051617260727642704254324321) = box21891_4_gram20_run0 :=
  box21891_4_gram20_run0_eq

private def box21891_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram20_run0 0 0 1 2 (64099544533131) false).map Grid.toRows)
private def box21891_4_gram20_left : Option (Grid 12) := box21891_4_gram20_leftRows.map Grid.ofRows
private theorem box21891_4_gram20_left_eq : splitChild? row21891Orientation.signs box21891_4_gram20_run0 0 0 1 2 (64099544533131) false = box21891_4_gram20_left := by decide +kernel

private def box21891_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram20_run0 0 0 1 2 (64099544533131) true).map Grid.toRows)
private def box21891_4_gram20_right : Option (Grid 12) := box21891_4_gram20_rightRows.map Grid.ofRows
private theorem box21891_4_gram20_right_eq : splitChild? row21891Orientation.signs box21891_4_gram20_run0 0 0 1 2 (64099544533131) true = box21891_4_gram20_right := by decide +kernel

private def box21891_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram20_left.bind (run row21891Orientation.signs 32 0x976297819281827198baa8b9a9b87164a854849398539543924391436142a8328532843281328271435197215421532143219460a940a240213032107164a354a054215390436072614254328132827143513251a0514051543154215321432170215021))).map Grid.toRows)
private def box21891_4_gram21_run0 : Option (Grid 12) := box21891_4_gram21_run0Rows.map Grid.ofRows
private theorem box21891_4_gram21_run0_eq : (box21891_4_gram20_left.bind (run row21891Orientation.signs 32 0x976297819281827198baa8b9a9b87164a854849398539543924391436142a8328532843281328271435197215421532143219460a940a240213032107164a354a054215390436072614254328132827143513251a0514051543154215321432170215021)) = box21891_4_gram21_run0 := by decide +kernel

private def box21891_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram21_run0.bind (run row21891Orientation.signs 18 0x976297819281827198baa8b9a9b87164a854849398539543924391436142a83285328432))).map Grid.toRows)
private def box21891_4_gram21_run32 : Option (Grid 12) := box21891_4_gram21_run32Rows.map Grid.ofRows
private theorem box21891_4_gram21_run32_eq : (box21891_4_gram21_run0.bind (run row21891Orientation.signs 18 0x976297819281827198baa8b9a9b87164a854849398539543924391436142a83285328432)) = box21891_4_gram21_run32 := by decide +kernel

private theorem box21891_4_gram21_run : box21891_4_gram20_left.bind (run row21891Orientation.signs 50 0x976297819281827198baa8b9a9b87164a854849398539543924391436142a8328532843281328271435197215421532143219460a940a240213032107164a354a054215390436072614254328132827143513251a0514051543154215321432170215021) = box21891_4_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 18 0x976297819281827198baa8b9a9b87164a854849398539543924391436142a8328532843281328271435197215421532143219460a940a240213032107164a354a054215390436072614254328132827143513251a0514051543154215321432170215021 box21891_4_gram21_run0_eq (box21891_4_gram21_run32_eq)

def box21891_4_gram21 : Tree 12 := .close 50 0x976297819281827198baa8b9a9b87164a854849398539543924391436142a8328532843281328271435197215421532143219460a940a240213032107164a354a054215390436072614254328132827143513251a0514051543154215321432170215021
private theorem box21891_4_gram21_checked : box21891_4_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram21_run (by decide +kernel)

private def box21891_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram20_right.bind (run row21891Orientation.signs 9 0xa05194609243904340515421432150213210))).map Grid.toRows)
private def box21891_4_gram22_run0 : Option (Grid 12) := box21891_4_gram22_run0Rows.map Grid.ofRows
private theorem box21891_4_gram22_run0_eq : (box21891_4_gram20_right.bind (run row21891Orientation.signs 9 0xa05194609243904340515421432150213210)) = box21891_4_gram22_run0 := by decide +kernel

private theorem box21891_4_gram22_run : box21891_4_gram20_right.bind (run row21891Orientation.signs 9 0xa05194609243904340515421432150213210) = box21891_4_gram22_run0 :=
  box21891_4_gram22_run0_eq

private def box21891_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram22_run0 0 0 2 4 (-72836691398055) false).map Grid.toRows)
private def box21891_4_gram22_left : Option (Grid 12) := box21891_4_gram22_leftRows.map Grid.ofRows
private theorem box21891_4_gram22_left_eq : splitChild? row21891Orientation.signs box21891_4_gram22_run0 0 0 2 4 (-72836691398055) false = box21891_4_gram22_left := by decide +kernel

private def box21891_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram22_run0 0 0 2 4 (-72836691398055) true).map Grid.toRows)
private def box21891_4_gram22_right : Option (Grid 12) := box21891_4_gram22_rightRows.map Grid.ofRows
private theorem box21891_4_gram22_right_eq : splitChild? row21891Orientation.signs box21891_4_gram22_run0 0 0 2 4 (-72836691398055) true = box21891_4_gram22_right := by decide +kernel

private def box21891_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram22_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85484938532843298718271a94098baa8b9a85491439762a832853284328132987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240))).map Grid.toRows)
private def box21891_4_gram23_run0 : Option (Grid 12) := box21891_4_gram23_run0Rows.map Grid.ofRows
private theorem box21891_4_gram23_run0_eq : (box21891_4_gram22_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85484938532843298718271a94098baa8b9a85491439762a832853284328132987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240)) = box21891_4_gram23_run0 := by decide +kernel

private def box21891_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram23_run0.bind (run row21891Orientation.signs 9 0xa8b9a9b8a85484938532843298718271a940))).map Grid.toRows)
private def box21891_4_gram23_run32 : Option (Grid 12) := box21891_4_gram23_run32Rows.map Grid.ofRows
private theorem box21891_4_gram23_run32_eq : (box21891_4_gram23_run0.bind (run row21891Orientation.signs 9 0xa8b9a9b8a85484938532843298718271a940)) = box21891_4_gram23_run32 := by decide +kernel

private theorem box21891_4_gram23_run : box21891_4_gram22_left.bind (run row21891Orientation.signs 41 0xa8b9a9b8a85484938532843298718271a94098baa8b9a85491439762a832853284328132987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240) = box21891_4_gram23_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0xa8b9a9b8a85484938532843298718271a94098baa8b9a85491439762a832853284328132987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240 box21891_4_gram23_run0_eq (box21891_4_gram23_run32_eq)

def box21891_4_gram23 : Tree 12 := .close 41 0xa8b9a9b8a85484938532843298718271a94098baa8b9a85491439762a832853284328132987182719460a940a24092407164a354a054924391439043607297627642a3426142a04270424051542143219240
private theorem box21891_4_gram23_checked : box21891_4_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram23_run (by decide +kernel)

private def box21891_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram22_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a8658532987186718271a940a64098baa8b9a865a0658674914397628532843281329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240))).map Grid.toRows)
private def box21891_4_gram24_run0 : Option (Grid 12) := box21891_4_gram24_run0Rows.map Grid.ofRows
private theorem box21891_4_gram24_run0_eq : (box21891_4_gram22_right.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a8658532987186718271a940a64098baa8b9a865a0658674914397628532843281329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240)) = box21891_4_gram24_run0 := by decide +kernel

private def box21891_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram24_run0.bind (run row21891Orientation.signs 9 0x98baa8b9a9b8a8658532987186718271a940))).map Grid.toRows)
private def box21891_4_gram24_run32 : Option (Grid 12) := box21891_4_gram24_run32Rows.map Grid.ofRows
private theorem box21891_4_gram24_run32_eq : (box21891_4_gram24_run0.bind (run row21891Orientation.signs 9 0x98baa8b9a9b8a8658532987186718271a940)) = box21891_4_gram24_run32 := by decide +kernel

private theorem box21891_4_gram24_run : box21891_4_gram22_right.bind (run row21891Orientation.signs 41 0x98baa8b9a9b8a8658532987186718271a940a64098baa8b9a865a0658674914397628532843281329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240) = box21891_4_gram24_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0x98baa8b9a9b8a8658532987186718271a940a64098baa8b9a865a0658674914397628532843281329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240 box21891_4_gram24_run0_eq (box21891_4_gram24_run32_eq)

def box21891_4_gram24 : Tree 12 := .close 41 0x98baa8b9a9b8a8658532987186718271a940a64098baa8b9a865a0658674914397628532843281329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240
private theorem box21891_4_gram24_checked : box21891_4_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box21891_4_gram24_run (by decide +kernel)

def box21891_4_gram22 : Tree 12 := .split 9 0xa05194609243904340515421432150213210 2 4 (-72836691398055) box21891_4_gram23 box21891_4_gram24
private theorem box21891_4_gram22_checked : box21891_4_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram22_run box21891_4_gram22_left_eq box21891_4_gram22_right_eq box21891_4_gram23_checked box21891_4_gram24_checked

def box21891_4_gram20 : Tree 12 := .split 14 0x94609043946071649043614243514051617260727642704254324321 1 2 (64099544533131) box21891_4_gram21 box21891_4_gram22
private theorem box21891_4_gram20_checked : box21891_4_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram20_run box21891_4_gram20_left_eq box21891_4_gram20_right_eq box21891_4_gram21_checked box21891_4_gram22_checked

def box21891_4_gram14 : Tree 12 := .split 15 0x21537051a34154314321321021534372a142532150213210215332515321 2 4 (-83823041692084) box21891_4_gram15 box21891_4_gram20
private theorem box21891_4_gram14_checked : box21891_4_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box21891_4_gram14_run box21891_4_gram14_left_eq box21891_4_gram14_right_eq box21891_4_gram15_checked box21891_4_gram20_checked

private def box21891_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram13_right.bind (run row21891Orientation.signs 23 0x732150212130321075328132803270328271a251823173212130321021303210a341432121303210a14221303210))).map Grid.toRows)
private def box21891_4_gram25_run0 : Option (Grid 12) := box21891_4_gram25_run0Rows.map Grid.ofRows
private theorem box21891_4_gram25_run0_eq : (box21891_4_gram13_right.bind (run row21891Orientation.signs 23 0x732150212130321075328132803270328271a251823173212130321021303210a341432121303210a14221303210)) = box21891_4_gram25_run0 := by decide +kernel

private theorem box21891_4_gram25_run : box21891_4_gram13_right.bind (run row21891Orientation.signs 23 0x732150212130321075328132803270328271a251823173212130321021303210a341432121303210a14221303210) = box21891_4_gram25_run0 :=
  box21891_4_gram25_run0_eq

private def box21891_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram25_run0 0 0 2 4 (-83823041692084) false).map Grid.toRows)
private def box21891_4_gram25_left : Option (Grid 12) := box21891_4_gram25_leftRows.map Grid.ofRows
private theorem box21891_4_gram25_left_eq : splitChild? row21891Orientation.signs box21891_4_gram25_run0 0 0 2 4 (-83823041692084) false = box21891_4_gram25_left := by decide +kernel

private def box21891_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram25_run0 0 0 2 4 (-83823041692084) true).map Grid.toRows)
private def box21891_4_gram25_right : Option (Grid 12) := box21891_4_gram25_rightRows.map Grid.ofRows
private theorem box21891_4_gram25_right_eq : splitChild? row21891Orientation.signs box21891_4_gram25_run0 0 0 2 4 (-83823041692084) true = box21891_4_gram25_right := by decide +kernel

private def box21891_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram25_left.bind (run row21891Orientation.signs 3 0xa0514372a142))).map Grid.toRows)
private def box21891_4_gram26_run0 : Option (Grid 12) := box21891_4_gram26_run0Rows.map Grid.ofRows
private theorem box21891_4_gram26_run0_eq : (box21891_4_gram25_left.bind (run row21891Orientation.signs 3 0xa0514372a142)) = box21891_4_gram26_run0 := by decide +kernel

private theorem box21891_4_gram26_run : box21891_4_gram25_left.bind (run row21891Orientation.signs 3 0xa0514372a142) = box21891_4_gram26_run0 :=
  box21891_4_gram26_run0_eq

private def box21891_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram26_run0 0 0 2 4 (-94809391986113) false).map Grid.toRows)
private def box21891_4_gram26_left : Option (Grid 12) := box21891_4_gram26_leftRows.map Grid.ofRows
private theorem box21891_4_gram26_left_eq : splitChild? row21891Orientation.signs box21891_4_gram26_run0 0 0 2 4 (-94809391986113) false = box21891_4_gram26_left := by decide +kernel

private def box21891_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram26_run0 0 0 2 4 (-94809391986113) true).map Grid.toRows)
private def box21891_4_gram26_right : Option (Grid 12) := box21891_4_gram26_rightRows.map Grid.ofRows
private theorem box21891_4_gram26_right_eq : splitChild? row21891Orientation.signs box21891_4_gram26_run0 0 0 2 4 (-94809391986113) true = box21891_4_gram26_right := by decide +kernel

private def box21891_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram26_left.bind (run row21891Orientation.signs 32 0x817686747164849381936193918384918690946098baa8b9a9b89871a960a86098baa8b9a6748693a7629762a7329871a051a821a321a96097609160a640921097649163a2536372617260727642a342a1426142a04270424031a3214321a240))).map Grid.toRows)
private def box21891_4_gram27_run0 : Option (Grid 12) := box21891_4_gram27_run0Rows.map Grid.ofRows
private theorem box21891_4_gram27_run0_eq : (box21891_4_gram26_left.bind (run row21891Orientation.signs 32 0x817686747164849381936193918384918690946098baa8b9a9b89871a960a86098baa8b9a6748693a7629762a7329871a051a821a321a96097609160a640921097649163a2536372617260727642a342a1426142a04270424031a3214321a240)) = box21891_4_gram27_run0 := by decide +kernel

private def box21891_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram27_run0.bind (run row21891Orientation.signs 16 0x817686747164849381936193918384918690946098baa8b9a9b89871a960a860))).map Grid.toRows)
private def box21891_4_gram27_run32 : Option (Grid 12) := box21891_4_gram27_run32Rows.map Grid.ofRows
private theorem box21891_4_gram27_run32_eq : (box21891_4_gram27_run0.bind (run row21891Orientation.signs 16 0x817686747164849381936193918384918690946098baa8b9a9b89871a960a860)) = box21891_4_gram27_run32 := by decide +kernel

private theorem box21891_4_gram27_run : box21891_4_gram26_left.bind (run row21891Orientation.signs 48 0x817686747164849381936193918384918690946098baa8b9a9b89871a960a86098baa8b9a6748693a7629762a7329871a051a821a321a96097609160a640921097649163a2536372617260727642a342a1426142a04270424031a3214321a240) = box21891_4_gram27_run32 :=
  run_from_eq row21891Orientation.signs 32 16 0x817686747164849381936193918384918690946098baa8b9a9b89871a960a86098baa8b9a6748693a7629762a7329871a051a821a321a96097609160a640921097649163a2536372617260727642a342a1426142a04270424031a3214321a240 box21891_4_gram27_run0_eq (box21891_4_gram27_run32_eq)

def box21891_4_gram27 : Tree 12 := .close 48 0x817686747164849381936193918384918690946098baa8b9a9b89871a960a86098baa8b9a6748693a7629762a7329871a051a821a321a96097609160a640921097649163a2536372617260727642a342a1426142a04270424031a3214321a240
private theorem box21891_4_gram27_checked : box21891_4_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram27_run (by decide +kernel)

private def box21891_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram26_right.bind (run row21891Orientation.signs 32 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671a86097609460a94098baa8b9a9b6869390839781987197609460a94098baa8b9b6a9a9b6908397819871a82198baa8b9b6a9a9b6813298718271a821b6a9a9b6a674a2539762813253718271a751a9409240b6a971649163614281328271a96097609460a64063726172607297627642a3427142a0427042a341403143219240))).map Grid.toRows)
private def box21891_4_gram28_run0 : Option (Grid 12) := box21891_4_gram28_run0Rows.map Grid.ofRows
private theorem box21891_4_gram28_run0_eq : (box21891_4_gram26_right.bind (run row21891Orientation.signs 32 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671a86097609460a94098baa8b9a9b6869390839781987197609460a94098baa8b9b6a9a9b6908397819871a82198baa8b9b6a9a9b6813298718271a821b6a9a9b6a674a2539762813253718271a751a9409240b6a971649163614281328271a96097609460a64063726172607297627642a3427142a0427042a341403143219240)) = box21891_4_gram28_run0 := by decide +kernel

private def box21891_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram28_run0.bind (run row21891Orientation.signs 32 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671a86097609460a94098baa8b9a9b6869390839781987197609460a94098baa8b9b6a9a9b6908397819871a82198baa8b9b6a9a9b6813298718271a821b6a9a9b6))).map Grid.toRows)
private def box21891_4_gram28_run32 : Option (Grid 12) := box21891_4_gram28_run32Rows.map Grid.ofRows
private theorem box21891_4_gram28_run32_eq : (box21891_4_gram28_run0.bind (run row21891Orientation.signs 32 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671a86097609460a94098baa8b9a9b6869390839781987197609460a94098baa8b9b6a9a9b6908397819871a82198baa8b9b6a9a9b6813298718271a821b6a9a9b6)) = box21891_4_gram28_run32 := by decide +kernel

private def box21891_4_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram28_run32.bind (run row21891Orientation.signs 32 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671))).map Grid.toRows)
private def box21891_4_gram28_run64 : Option (Grid 12) := box21891_4_gram28_run64Rows.map Grid.ofRows
private theorem box21891_4_gram28_run64_eq : (box21891_4_gram28_run32.bind (run row21891Orientation.signs 32 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671)) = box21891_4_gram28_run64 := by decide +kernel

private theorem box21891_4_gram28_run : box21891_4_gram26_right.bind (run row21891Orientation.signs 96 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671a86097609460a94098baa8b9a9b6869390839781987197609460a94098baa8b9b6a9a9b6908397819871a82198baa8b9b6a9a9b6813298718271a821b6a9a9b6a674a2539762813253718271a751a9409240b6a971649163614281328271a96097609460a64063726172607297627642a3427142a0427042a341403143219240) = box21891_4_gram28_run64 :=
  run_from_eq row21891Orientation.signs 32 64 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671a86097609460a94098baa8b9a9b6869390839781987197609460a94098baa8b9b6a9a9b6908397819871a82198baa8b9b6a9a9b6813298718271a821b6a9a9b6a674a2539762813253718271a751a9409240b6a971649163614281328271a96097609460a64063726172607297627642a3427142a0427042a341403143219240 box21891_4_gram28_run0_eq (run_from_eq row21891Orientation.signs 32 32 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671a86097609460a94098baa8b9a9b6869390839781987197609460a94098baa8b9b6a9a9b6908397819871a82198baa8b9b6a9a9b6813298718271a821b6a9a9b6 box21891_4_gram28_run32_eq (box21891_4_gram28_run64_eq))

def box21891_4_gram28 : Tree 12 := .close 96 0x82a4a87482748493a753a253a3828490946098baa8b9a9b880a686939083a253a3829871a8609760a940a64098baa8b9a9b8a086869390838032978198718671a86097609460a94098baa8b9a9b6869390839781987197609460a94098baa8b9b6a9a9b6908397819871a82198baa8b9b6a9a9b6813298718271a821b6a9a9b6a674a2539762813253718271a751a9409240b6a971649163614281328271a96097609460a64063726172607297627642a3427142a0427042a341403143219240
private theorem box21891_4_gram28_checked : box21891_4_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box21891_4_gram28_run (by decide +kernel)

def box21891_4_gram26 : Tree 12 := .split 3 0xa0514372a142 2 4 (-94809391986113) box21891_4_gram27 box21891_4_gram28
private theorem box21891_4_gram26_checked : box21891_4_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box21891_4_gram26_run box21891_4_gram26_left_eq box21891_4_gram26_right_eq box21891_4_gram27_checked box21891_4_gram28_checked

private def box21891_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram25_right.bind (run row21891Orientation.signs 5 0x61727642714254324321))).map Grid.toRows)
private def box21891_4_gram29_run0 : Option (Grid 12) := box21891_4_gram29_run0Rows.map Grid.ofRows
private theorem box21891_4_gram29_run0_eq : (box21891_4_gram25_right.bind (run row21891Orientation.signs 5 0x61727642714254324321)) = box21891_4_gram29_run0 := by decide +kernel

private theorem box21891_4_gram29_run : box21891_4_gram25_right.bind (run row21891Orientation.signs 5 0x61727642714254324321) = box21891_4_gram29_run0 :=
  box21891_4_gram29_run0_eq

private def box21891_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram29_run0 0 0 2 4 (-72836691398055) false).map Grid.toRows)
private def box21891_4_gram29_left : Option (Grid 12) := box21891_4_gram29_leftRows.map Grid.ofRows
private theorem box21891_4_gram29_left_eq : splitChild? row21891Orientation.signs box21891_4_gram29_run0 0 0 2 4 (-72836691398055) false = box21891_4_gram29_left := by decide +kernel

private def box21891_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram29_run0 0 0 2 4 (-72836691398055) true).map Grid.toRows)
private def box21891_4_gram29_right : Option (Grid 12) := box21891_4_gram29_rightRows.map Grid.ofRows
private theorem box21891_4_gram29_right_eq : splitChild? row21891Orientation.signs box21891_4_gram29_run0 0 0 2 4 (-72836691398055) true = box21891_4_gram29_right := by decide +kernel

private def box21891_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram29_left.bind (run row21891Orientation.signs 18 0xb6a99762a851a94092408571a051a8219460716460727642a1426142a042704240515421))).map Grid.toRows)
private def box21891_4_gram30_run0 : Option (Grid 12) := box21891_4_gram30_run0Rows.map Grid.ofRows
private theorem box21891_4_gram30_run0_eq : (box21891_4_gram29_left.bind (run row21891Orientation.signs 18 0xb6a99762a851a94092408571a051a8219460716460727642a1426142a042704240515421)) = box21891_4_gram30_run0 := by decide +kernel

private theorem box21891_4_gram30_run : box21891_4_gram29_left.bind (run row21891Orientation.signs 18 0xb6a99762a851a94092408571a051a8219460716460727642a1426142a042704240515421) = box21891_4_gram30_run0 :=
  box21891_4_gram30_run0_eq

private def box21891_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram30_run0 0 0 1 2 (89926576409781) false).map Grid.toRows)
private def box21891_4_gram30_left : Option (Grid 12) := box21891_4_gram30_leftRows.map Grid.ofRows
private theorem box21891_4_gram30_left_eq : splitChild? row21891Orientation.signs box21891_4_gram30_run0 0 0 1 2 (89926576409781) false = box21891_4_gram30_left := by decide +kernel

private def box21891_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram30_run0 0 0 1 2 (89926576409781) true).map Grid.toRows)
private def box21891_4_gram30_right : Option (Grid 12) := box21891_4_gram30_rightRows.map Grid.ofRows
private theorem box21891_4_gram30_right_eq : splitChild? row21891Orientation.signs box21891_4_gram30_run0 0 0 1 2 (89926576409781) true = box21891_4_gram30_right := by decide +kernel

private def box21891_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram30_left.bind (run row21891Orientation.signs 32 0x987198baa8b9a9b8914397629871a8219460a940a240924098baa9b67164a854a154a05492439143904361428532843281328271405154215321432150213210))).map Grid.toRows)
private def box21891_4_gram31_run0 : Option (Grid 12) := box21891_4_gram31_run0Rows.map Grid.ofRows
private theorem box21891_4_gram31_run0_eq : (box21891_4_gram30_left.bind (run row21891Orientation.signs 32 0x987198baa8b9a9b8914397629871a8219460a940a240924098baa9b67164a854a154a05492439143904361428532843281328271405154215321432150213210)) = box21891_4_gram31_run0 := by decide +kernel

private theorem box21891_4_gram31_run : box21891_4_gram30_left.bind (run row21891Orientation.signs 32 0x987198baa8b9a9b8914397629871a8219460a940a240924098baa9b67164a854a154a05492439143904361428532843281328271405154215321432150213210) = box21891_4_gram31_run0 :=
  box21891_4_gram31_run0_eq

def box21891_4_gram31 : Tree 12 := .close 32 0x987198baa8b9a9b8914397629871a8219460a940a240924098baa9b67164a854a154a05492439143904361428532843281328271405154215321432150213210
private theorem box21891_4_gram31_checked : box21891_4_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram31_run (by decide +kernel)

private def box21891_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram30_right.bind (run row21891Orientation.signs 31 0xa8b9a9b898719761a821a94098baa9b6a674a854a754a154a054a753a2539143a342a142714261428432a341853182314031542153214321502121303210))).map Grid.toRows)
private def box21891_4_gram32_run0 : Option (Grid 12) := box21891_4_gram32_run0Rows.map Grid.ofRows
private theorem box21891_4_gram32_run0_eq : (box21891_4_gram30_right.bind (run row21891Orientation.signs 31 0xa8b9a9b898719761a821a94098baa9b6a674a854a754a154a054a753a2539143a342a142714261428432a341853182314031542153214321502121303210)) = box21891_4_gram32_run0 := by decide +kernel

private theorem box21891_4_gram32_run : box21891_4_gram30_right.bind (run row21891Orientation.signs 31 0xa8b9a9b898719761a821a94098baa9b6a674a854a754a154a054a753a2539143a342a142714261428432a341853182314031542153214321502121303210) = box21891_4_gram32_run0 :=
  box21891_4_gram32_run0_eq

def box21891_4_gram32 : Tree 12 := .close 31 0xa8b9a9b898719761a821a94098baa9b6a674a854a754a154a054a753a2539143a342a142714261428432a341853182314031542153214321502121303210
private theorem box21891_4_gram32_checked : box21891_4_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box21891_4_gram32_run (by decide +kernel)

def box21891_4_gram30 : Tree 12 := .split 18 0xb6a99762a851a94092408571a051a8219460716460727642a1426142a042704240515421 1 2 (89926576409781) box21891_4_gram31 box21891_4_gram32
private theorem box21891_4_gram30_checked : box21891_4_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box21891_4_gram30_run box21891_4_gram30_left_eq box21891_4_gram30_right_eq box21891_4_gram31_checked box21891_4_gram32_checked

private def box21891_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram29_right.bind (run row21891Orientation.signs 32 0xb6a9a9b69762813298718271a9409240b6a997628132a8609460a940924086718271a05140519460a15492439143904354328132537182719460716486726072764273426142a0427042405154214321))).map Grid.toRows)
private def box21891_4_gram33_run0 : Option (Grid 12) := box21891_4_gram33_run0Rows.map Grid.ofRows
private theorem box21891_4_gram33_run0_eq : (box21891_4_gram29_right.bind (run row21891Orientation.signs 32 0xb6a9a9b69762813298718271a9409240b6a997628132a8609460a940924086718271a05140519460a15492439143904354328132537182719460716486726072764273426142a0427042405154214321)) = box21891_4_gram33_run0 := by decide +kernel

private def box21891_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram33_run0.bind (run row21891Orientation.signs 8 0xb6a9a9b69762813298718271a9409240))).map Grid.toRows)
private def box21891_4_gram33_run32 : Option (Grid 12) := box21891_4_gram33_run32Rows.map Grid.ofRows
private theorem box21891_4_gram33_run32_eq : (box21891_4_gram33_run0.bind (run row21891Orientation.signs 8 0xb6a9a9b69762813298718271a9409240)) = box21891_4_gram33_run32 := by decide +kernel

private theorem box21891_4_gram33_run : box21891_4_gram29_right.bind (run row21891Orientation.signs 40 0xb6a9a9b69762813298718271a9409240b6a997628132a8609460a940924086718271a05140519460a15492439143904354328132537182719460716486726072764273426142a0427042405154214321) = box21891_4_gram33_run32 :=
  run_from_eq row21891Orientation.signs 32 8 0xb6a9a9b69762813298718271a9409240b6a997628132a8609460a940924086718271a05140519460a15492439143904354328132537182719460716486726072764273426142a0427042405154214321 box21891_4_gram33_run0_eq (box21891_4_gram33_run32_eq)

private def box21891_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram33_run32 0 0 1 2 (89926576409781) false).map Grid.toRows)
private def box21891_4_gram33_left : Option (Grid 12) := box21891_4_gram33_leftRows.map Grid.ofRows
private theorem box21891_4_gram33_left_eq : splitChild? row21891Orientation.signs box21891_4_gram33_run32 0 0 1 2 (89926576409781) false = box21891_4_gram33_left := by decide +kernel

private def box21891_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram33_run32 0 0 1 2 (89926576409781) true).map Grid.toRows)
private def box21891_4_gram33_right : Option (Grid 12) := box21891_4_gram33_rightRows.map Grid.ofRows
private theorem box21891_4_gram33_right_eq : splitChild? row21891Orientation.signs box21891_4_gram33_run32 0 0 1 2 (89926576409781) true = box21891_4_gram33_right := by decide +kernel

private def box21891_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram33_left.bind (run row21891Orientation.signs 27 0x98baa8b9a9b89871a821a940a24098baa9b67164a854a154a05484939143904361428532843281328271405154215321432150213210))).map Grid.toRows)
private def box21891_4_gram34_run0 : Option (Grid 12) := box21891_4_gram34_run0Rows.map Grid.ofRows
private theorem box21891_4_gram34_run0_eq : (box21891_4_gram33_left.bind (run row21891Orientation.signs 27 0x98baa8b9a9b89871a821a940a24098baa9b67164a854a154a05484939143904361428532843281328271405154215321432150213210)) = box21891_4_gram34_run0 := by decide +kernel

private theorem box21891_4_gram34_run : box21891_4_gram33_left.bind (run row21891Orientation.signs 27 0x98baa8b9a9b89871a821a940a24098baa9b67164a854a154a05484939143904361428532843281328271405154215321432150213210) = box21891_4_gram34_run0 :=
  box21891_4_gram34_run0_eq

def box21891_4_gram34 : Tree 12 := .close 27 0x98baa8b9a9b89871a821a940a24098baa9b67164a854a154a05484939143904361428532843281328271405154215321432150213210
private theorem box21891_4_gram34_checked : box21891_4_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram34_run (by decide +kernel)

private def box21891_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram33_right.bind (run row21891Orientation.signs 32 0x81b9b1a9a9b8a1b891b8b187b196b1a5b7a4b5a4a154b493b5839143b3a2a34285328132987185718271a8215421a32153214321b4909460a940a2402130321098baa9b6b296b0868675a874a674a754a154a054b093b2838073a75392439143904360726542a342a14271427042853275328432813282714051a34182315421732153214321502121303210))).map Grid.toRows)
private def box21891_4_gram35_run0 : Option (Grid 12) := box21891_4_gram35_run0Rows.map Grid.ofRows
private theorem box21891_4_gram35_run0_eq : (box21891_4_gram33_right.bind (run row21891Orientation.signs 32 0x81b9b1a9a9b8a1b891b8b187b196b1a5b7a4b5a4a154b493b5839143b3a2a34285328132987185718271a8215421a32153214321b4909460a940a2402130321098baa9b6b296b0868675a874a674a754a154a054b093b2838073a75392439143904360726542a342a14271427042853275328432813282714051a34182315421732153214321502121303210)) = box21891_4_gram35_run0 := by decide +kernel

private def box21891_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram35_run0.bind (run row21891Orientation.signs 32 0x81b9b1a9a9b8a1b891b8b187b196b1a5b7a4b5a4a154b493b5839143b3a2a34285328132987185718271a8215421a32153214321b4909460a940a2402130321098baa9b6b296b0868675a874))).map Grid.toRows)
private def box21891_4_gram35_run32 : Option (Grid 12) := box21891_4_gram35_run32Rows.map Grid.ofRows
private theorem box21891_4_gram35_run32_eq : (box21891_4_gram35_run0.bind (run row21891Orientation.signs 32 0x81b9b1a9a9b8a1b891b8b187b196b1a5b7a4b5a4a154b493b5839143b3a2a34285328132987185718271a8215421a32153214321b4909460a940a2402130321098baa9b6b296b0868675a874)) = box21891_4_gram35_run32 := by decide +kernel

private def box21891_4_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram35_run32.bind (run row21891Orientation.signs 6 0x81b9b1a9a9b8a1b891b8b187))).map Grid.toRows)
private def box21891_4_gram35_run64 : Option (Grid 12) := box21891_4_gram35_run64Rows.map Grid.ofRows
private theorem box21891_4_gram35_run64_eq : (box21891_4_gram35_run32.bind (run row21891Orientation.signs 6 0x81b9b1a9a9b8a1b891b8b187)) = box21891_4_gram35_run64 := by decide +kernel

private theorem box21891_4_gram35_run : box21891_4_gram33_right.bind (run row21891Orientation.signs 70 0x81b9b1a9a9b8a1b891b8b187b196b1a5b7a4b5a4a154b493b5839143b3a2a34285328132987185718271a8215421a32153214321b4909460a940a2402130321098baa9b6b296b0868675a874a674a754a154a054b093b2838073a75392439143904360726542a342a14271427042853275328432813282714051a34182315421732153214321502121303210) = box21891_4_gram35_run64 :=
  run_from_eq row21891Orientation.signs 32 38 0x81b9b1a9a9b8a1b891b8b187b196b1a5b7a4b5a4a154b493b5839143b3a2a34285328132987185718271a8215421a32153214321b4909460a940a2402130321098baa9b6b296b0868675a874a674a754a154a054b093b2838073a75392439143904360726542a342a14271427042853275328432813282714051a34182315421732153214321502121303210 box21891_4_gram35_run0_eq (run_from_eq row21891Orientation.signs 32 6 0x81b9b1a9a9b8a1b891b8b187b196b1a5b7a4b5a4a154b493b5839143b3a2a34285328132987185718271a8215421a32153214321b4909460a940a2402130321098baa9b6b296b0868675a874 box21891_4_gram35_run32_eq (box21891_4_gram35_run64_eq))

def box21891_4_gram35 : Tree 12 := .close 70 0x81b9b1a9a9b8a1b891b8b187b196b1a5b7a4b5a4a154b493b5839143b3a2a34285328132987185718271a8215421a32153214321b4909460a940a2402130321098baa9b6b296b0868675a874a674a754a154a054b093b2838073a75392439143904360726542a342a14271427042853275328432813282714051a34182315421732153214321502121303210
private theorem box21891_4_gram35_checked : box21891_4_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box21891_4_gram35_run (by decide +kernel)

def box21891_4_gram33 : Tree 12 := .split 40 0xb6a9a9b69762813298718271a9409240b6a997628132a8609460a940924086718271a05140519460a15492439143904354328132537182719460716486726072764273426142a0427042405154214321 1 2 (89926576409781) box21891_4_gram34 box21891_4_gram35
private theorem box21891_4_gram33_checked : box21891_4_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram33_run box21891_4_gram33_left_eq box21891_4_gram33_right_eq box21891_4_gram34_checked box21891_4_gram35_checked

def box21891_4_gram29 : Tree 12 := .split 5 0x61727642714254324321 2 4 (-72836691398055) box21891_4_gram30 box21891_4_gram33
private theorem box21891_4_gram29_checked : box21891_4_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram29_run box21891_4_gram29_left_eq box21891_4_gram29_right_eq box21891_4_gram30_checked box21891_4_gram33_checked

def box21891_4_gram25 : Tree 12 := .split 23 0x732150212130321075328132803270328271a251823173212130321021303210a341432121303210a14221303210 2 4 (-83823041692084) box21891_4_gram26 box21891_4_gram29
private theorem box21891_4_gram25_checked : box21891_4_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram25_run box21891_4_gram25_left_eq box21891_4_gram25_right_eq box21891_4_gram26_checked box21891_4_gram29_checked

def box21891_4_gram13 : Tree 12 := .split 0 0x0 1 2 (79668710669709) box21891_4_gram14 box21891_4_gram25
private theorem box21891_4_gram13_checked : box21891_4_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_4_gram13_run box21891_4_gram13_left_eq box21891_4_gram13_right_eq box21891_4_gram14_checked box21891_4_gram25_checked

private def box21891_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21891_4_gram36_run0 : Option (Grid 12) := box21891_4_gram36_run0Rows.map Grid.ofRows
private theorem box21891_4_gram36_run0_eq : (box21891_4_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642)) = box21891_4_gram36_run0 := by decide +kernel

private theorem box21891_4_gram36_run : box21891_4_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642) = box21891_4_gram36_run0 :=
  box21891_4_gram36_run0_eq

def box21891_4_gram36 : Tree 12 := .close 3 0x764242767642
private theorem box21891_4_gram36_checked : box21891_4_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box21891_4_gram36_run (by decide +kernel)

def box21891_4_gram12 : Tree 12 := .split 8 0x21533210215321303210215332102153 2 4 (-61850341104026) box21891_4_gram13 box21891_4_gram36
theorem box21891_4_gram12_checked : box21891_4_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram12_run box21891_4_gram12_left_eq box21891_4_gram12_right_eq box21891_4_gram13_checked box21891_4_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
