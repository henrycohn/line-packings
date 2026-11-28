module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box03.Bounds

/-! # Gram checks for row 21891 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21891_3_gram12_run : box21891_3_gram0_right.bind (run row21891Orientation.signs 0 0x0) = box21891_3_gram0_right :=
  run_from_zero row21891Orientation.signs 0 box21891_3_gram0_right

private def box21891_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram0_right 0 0 2 4 (-61139296938228) false).map Grid.toRows)
private def box21891_3_gram12_left : Option (Grid 12) := box21891_3_gram12_leftRows.map Grid.ofRows
private theorem box21891_3_gram12_left_eq : splitChild? row21891Orientation.signs box21891_3_gram0_right 0 0 2 4 (-61139296938228) false = box21891_3_gram12_left := by decide +kernel

private def box21891_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram0_right 0 0 2 4 (-61139296938228) true).map Grid.toRows)
private def box21891_3_gram12_right : Option (Grid 12) := box21891_3_gram12_rightRows.map Grid.ofRows
private theorem box21891_3_gram12_right_eq : splitChild? row21891Orientation.signs box21891_3_gram0_right 0 0 2 4 (-61139296938228) true = box21891_3_gram12_right := by decide +kernel

private theorem box21891_3_gram13_run : box21891_3_gram12_left.bind (run row21891Orientation.signs 0 0x0) = box21891_3_gram12_left :=
  run_from_zero row21891Orientation.signs 0 box21891_3_gram12_left

private def box21891_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram12_left 0 0 1 2 (78904284245927) false).map Grid.toRows)
private def box21891_3_gram13_left : Option (Grid 12) := box21891_3_gram13_leftRows.map Grid.ofRows
private theorem box21891_3_gram13_left_eq : splitChild? row21891Orientation.signs box21891_3_gram12_left 0 0 1 2 (78904284245927) false = box21891_3_gram13_left := by decide +kernel

private def box21891_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram12_left 0 0 1 2 (78904284245927) true).map Grid.toRows)
private def box21891_3_gram13_right : Option (Grid 12) := box21891_3_gram13_rightRows.map Grid.ofRows
private theorem box21891_3_gram13_right_eq : splitChild? row21891Orientation.signs box21891_3_gram12_left 0 0 1 2 (78904284245927) true = box21891_3_gram13_right := by decide +kernel

private def box21891_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram13_left.bind (run row21891Orientation.signs 15 0x2153321021535321321021534372a1427051532150213210215332515321))).map Grid.toRows)
private def box21891_3_gram14_run0 : Option (Grid 12) := box21891_3_gram14_run0Rows.map Grid.ofRows
private theorem box21891_3_gram14_run0_eq : (box21891_3_gram13_left.bind (run row21891Orientation.signs 15 0x2153321021535321321021534372a1427051532150213210215332515321)) = box21891_3_gram14_run0 := by decide +kernel

private theorem box21891_3_gram14_run : box21891_3_gram13_left.bind (run row21891Orientation.signs 15 0x2153321021535321321021534372a1427051532150213210215332515321) = box21891_3_gram14_run0 :=
  box21891_3_gram14_run0_eq

private def box21891_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram14_run0 0 0 2 4 (-83294812829021) false).map Grid.toRows)
private def box21891_3_gram14_left : Option (Grid 12) := box21891_3_gram14_leftRows.map Grid.ofRows
private theorem box21891_3_gram14_left_eq : splitChild? row21891Orientation.signs box21891_3_gram14_run0 0 0 2 4 (-83294812829021) false = box21891_3_gram14_left := by decide +kernel

private def box21891_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram14_run0 0 0 2 4 (-83294812829021) true).map Grid.toRows)
private def box21891_3_gram14_right : Option (Grid 12) := box21891_3_gram14_rightRows.map Grid.ofRows
private theorem box21891_3_gram14_right_eq : splitChild? row21891Orientation.signs box21891_3_gram14_run0 0 0 2 4 (-83294812829021) true = box21891_3_gram14_right := by decide +kernel

private def box21891_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram14_left.bind (run row21891Orientation.signs 7 0x5432a05194606172607276424321))).map Grid.toRows)
private def box21891_3_gram15_run0 : Option (Grid 12) := box21891_3_gram15_run0Rows.map Grid.ofRows
private theorem box21891_3_gram15_run0_eq : (box21891_3_gram14_left.bind (run row21891Orientation.signs 7 0x5432a05194606172607276424321)) = box21891_3_gram15_run0 := by decide +kernel

private theorem box21891_3_gram15_run : box21891_3_gram14_left.bind (run row21891Orientation.signs 7 0x5432a05194606172607276424321) = box21891_3_gram15_run0 :=
  box21891_3_gram15_run0_eq

private def box21891_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram15_run0 0 0 1 2 (63275064930060) false).map Grid.toRows)
private def box21891_3_gram15_left : Option (Grid 12) := box21891_3_gram15_leftRows.map Grid.ofRows
private theorem box21891_3_gram15_left_eq : splitChild? row21891Orientation.signs box21891_3_gram15_run0 0 0 1 2 (63275064930060) false = box21891_3_gram15_left := by decide +kernel

private def box21891_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram15_run0 0 0 1 2 (63275064930060) true).map Grid.toRows)
private def box21891_3_gram15_right : Option (Grid 12) := box21891_3_gram15_rightRows.map Grid.ofRows
private theorem box21891_3_gram15_right_eq : splitChild? row21891Orientation.signs box21891_3_gram15_run0 0 0 1 2 (63275064930060) true = box21891_3_gram15_right := by decide +kernel

private def box21891_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram15_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a874a754985395438532753284328271a751543175215421732153214321a9609460a640213032107164a154a05421539043607261425432435132514051543154215321432170215021))).map Grid.toRows)
private def box21891_3_gram16_run0 : Option (Grid 12) := box21891_3_gram16_run0Rows.map Grid.ofRows
private theorem box21891_3_gram16_run0_eq : (box21891_3_gram15_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a874a754985395438532753284328271a751543175215421732153214321a9609460a640213032107164a154a05421539043607261425432435132514051543154215321432170215021)) = box21891_3_gram16_run0 := by decide +kernel

private def box21891_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram16_run0.bind (run row21891Orientation.signs 8 0x98baa8b9a9b8a874a754985395438532))).map Grid.toRows)
private def box21891_3_gram16_run32 : Option (Grid 12) := box21891_3_gram16_run32Rows.map Grid.ofRows
private theorem box21891_3_gram16_run32_eq : (box21891_3_gram16_run0.bind (run row21891Orientation.signs 8 0x98baa8b9a9b8a874a754985395438532)) = box21891_3_gram16_run32 := by decide +kernel

private theorem box21891_3_gram16_run : box21891_3_gram15_left.bind (run row21891Orientation.signs 40 0x98baa8b9a9b8a874a754985395438532753284328271a751543175215421732153214321a9609460a640213032107164a154a05421539043607261425432435132514051543154215321432170215021) = box21891_3_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 8 0x98baa8b9a9b8a874a754985395438532753284328271a751543175215421732153214321a9609460a640213032107164a154a05421539043607261425432435132514051543154215321432170215021 box21891_3_gram16_run0_eq (box21891_3_gram16_run32_eq)

def box21891_3_gram16 : Tree 12 := .close 40 0x98baa8b9a9b8a874a754985395438532753284328271a751543175215421732153214321a9609460a640213032107164a154a05421539043607261425432435132514051543154215321432170215021
private theorem box21891_3_gram16_checked : box21891_3_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram16_run (by decide +kernel)

private def box21891_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram15_right.bind (run row21891Orientation.signs 16 0x71646172a05194607164a3549243a1426142a341542153214321502140213210))).map Grid.toRows)
private def box21891_3_gram17_run0 : Option (Grid 12) := box21891_3_gram17_run0Rows.map Grid.ofRows
private theorem box21891_3_gram17_run0_eq : (box21891_3_gram15_right.bind (run row21891Orientation.signs 16 0x71646172a05194607164a3549243a1426142a341542153214321502140213210)) = box21891_3_gram17_run0 := by decide +kernel

private theorem box21891_3_gram17_run : box21891_3_gram15_right.bind (run row21891Orientation.signs 16 0x71646172a05194607164a3549243a1426142a341542153214321502140213210) = box21891_3_gram17_run0 :=
  box21891_3_gram17_run0_eq

private def box21891_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram17_run0 0 0 2 4 (-94372570774417) false).map Grid.toRows)
private def box21891_3_gram17_left : Option (Grid 12) := box21891_3_gram17_leftRows.map Grid.ofRows
private theorem box21891_3_gram17_left_eq : splitChild? row21891Orientation.signs box21891_3_gram17_run0 0 0 2 4 (-94372570774417) false = box21891_3_gram17_left := by decide +kernel

private def box21891_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram17_run0 0 0 2 4 (-94372570774417) true).map Grid.toRows)
private def box21891_3_gram17_right : Option (Grid 12) := box21891_3_gram17_rightRows.map Grid.ofRows
private theorem box21891_3_gram17_right_eq : splitChild? row21891Orientation.signs box21891_3_gram17_run0 0 0 2 4 (-94372570774417) true = box21891_3_gram17_right := by decide +kernel

private def box21891_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram17_left.bind (run row21891Orientation.signs 30 0x978198baa8b9a9b89143a832813298718271a96097609460a6407164a354a2539143607297627642a3426142a042704281328271542143214021a240))).map Grid.toRows)
private def box21891_3_gram18_run0 : Option (Grid 12) := box21891_3_gram18_run0Rows.map Grid.ofRows
private theorem box21891_3_gram18_run0_eq : (box21891_3_gram17_left.bind (run row21891Orientation.signs 30 0x978198baa8b9a9b89143a832813298718271a96097609460a6407164a354a2539143607297627642a3426142a042704281328271542143214021a240)) = box21891_3_gram18_run0 := by decide +kernel

private theorem box21891_3_gram18_run : box21891_3_gram17_left.bind (run row21891Orientation.signs 30 0x978198baa8b9a9b89143a832813298718271a96097609460a6407164a354a2539143607297627642a3426142a042704281328271542143214021a240) = box21891_3_gram18_run0 :=
  box21891_3_gram18_run0_eq

def box21891_3_gram18 : Tree 12 := .close 30 0x978198baa8b9a9b89143a832813298718271a96097609460a6407164a354a2539143607297627642a3426142a042704281328271542143214021a240
private theorem box21891_3_gram18_checked : box21891_3_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram18_run (by decide +kernel)

private def box21891_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram17_right.bind (run row21891Orientation.signs 32 0x82a4a874a75454a38493a253a382846286718271a7518690a24098baa8b9a9b8a854a83285327532843281328032987186718271a0517321a96097609460a640a2407164a354a154a054914390436072976276426142a0427042813282714051542143219240))).map Grid.toRows)
private def box21891_3_gram19_run0 : Option (Grid 12) := box21891_3_gram19_run0Rows.map Grid.ofRows
private theorem box21891_3_gram19_run0_eq : (box21891_3_gram17_right.bind (run row21891Orientation.signs 32 0x82a4a874a75454a38493a253a382846286718271a7518690a24098baa8b9a9b8a854a83285327532843281328032987186718271a0517321a96097609460a640a2407164a354a154a054914390436072976276426142a0427042813282714051542143219240)) = box21891_3_gram19_run0 := by decide +kernel

private def box21891_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram19_run0.bind (run row21891Orientation.signs 19 0x82a4a874a75454a38493a253a382846286718271a7518690a24098baa8b9a9b8a854a8328532))).map Grid.toRows)
private def box21891_3_gram19_run32 : Option (Grid 12) := box21891_3_gram19_run32Rows.map Grid.ofRows
private theorem box21891_3_gram19_run32_eq : (box21891_3_gram19_run0.bind (run row21891Orientation.signs 19 0x82a4a874a75454a38493a253a382846286718271a7518690a24098baa8b9a9b8a854a8328532)) = box21891_3_gram19_run32 := by decide +kernel

private theorem box21891_3_gram19_run : box21891_3_gram17_right.bind (run row21891Orientation.signs 51 0x82a4a874a75454a38493a253a382846286718271a7518690a24098baa8b9a9b8a854a83285327532843281328032987186718271a0517321a96097609460a640a2407164a354a154a054914390436072976276426142a0427042813282714051542143219240) = box21891_3_gram19_run32 :=
  run_from_eq row21891Orientation.signs 32 19 0x82a4a874a75454a38493a253a382846286718271a7518690a24098baa8b9a9b8a854a83285327532843281328032987186718271a0517321a96097609460a640a2407164a354a154a054914390436072976276426142a0427042813282714051542143219240 box21891_3_gram19_run0_eq (box21891_3_gram19_run32_eq)

def box21891_3_gram19 : Tree 12 := .close 51 0x82a4a874a75454a38493a253a382846286718271a7518690a24098baa8b9a9b8a854a83285327532843281328032987186718271a0517321a96097609460a640a2407164a354a154a054914390436072976276426142a0427042813282714051542143219240
private theorem box21891_3_gram19_checked : box21891_3_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box21891_3_gram19_run (by decide +kernel)

def box21891_3_gram17 : Tree 12 := .split 16 0x71646172a05194607164a3549243a1426142a341542153214321502140213210 2 4 (-94372570774417) box21891_3_gram18 box21891_3_gram19
private theorem box21891_3_gram17_checked : box21891_3_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram17_run box21891_3_gram17_left_eq box21891_3_gram17_right_eq box21891_3_gram18_checked box21891_3_gram19_checked

def box21891_3_gram15 : Tree 12 := .split 7 0x5432a05194606172607276424321 1 2 (63275064930060) box21891_3_gram16 box21891_3_gram17
private theorem box21891_3_gram15_checked : box21891_3_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box21891_3_gram15_run box21891_3_gram15_left_eq box21891_3_gram15_right_eq box21891_3_gram16_checked box21891_3_gram17_checked

private def box21891_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram14_right.bind (run row21891Orientation.signs 16 0x9460716490436142435140519460617260727642704254324051543154214321))).map Grid.toRows)
private def box21891_3_gram20_run0 : Option (Grid 12) := box21891_3_gram20_run0Rows.map Grid.ofRows
private theorem box21891_3_gram20_run0_eq : (box21891_3_gram14_right.bind (run row21891Orientation.signs 16 0x9460716490436142435140519460617260727642704254324051543154214321)) = box21891_3_gram20_run0 := by decide +kernel

private theorem box21891_3_gram20_run : box21891_3_gram14_right.bind (run row21891Orientation.signs 16 0x9460716490436142435140519460617260727642704254324051543154214321) = box21891_3_gram20_run0 :=
  box21891_3_gram20_run0_eq

private def box21891_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram20_run0 0 0 1 2 (63275064930060) false).map Grid.toRows)
private def box21891_3_gram20_left : Option (Grid 12) := box21891_3_gram20_leftRows.map Grid.ofRows
private theorem box21891_3_gram20_left_eq : splitChild? row21891Orientation.signs box21891_3_gram20_run0 0 0 1 2 (63275064930060) false = box21891_3_gram20_left := by decide +kernel

private def box21891_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram20_run0 0 0 1 2 (63275064930060) true).map Grid.toRows)
private def box21891_3_gram20_right : Option (Grid 12) := box21891_3_gram20_rightRows.map Grid.ofRows
private theorem box21891_3_gram20_right_eq : splitChild? row21891Orientation.signs box21891_3_gram20_run0 0 0 1 2 (63275064930060) true = box21891_3_gram20_right := by decide +kernel

private def box21891_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram20_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a8548493985395438532843282714351a8215421532143219460a940a240213032107164a154a05421539043614254328132827143513251a051405154315421532143215021))).map Grid.toRows)
private def box21891_3_gram21_run0 : Option (Grid 12) := box21891_3_gram21_run0Rows.map Grid.ofRows
private theorem box21891_3_gram21_run0_eq : (box21891_3_gram20_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a8548493985395438532843282714351a8215421532143219460a940a240213032107164a154a05421539043614254328132827143513251a051405154315421532143215021)) = box21891_3_gram21_run0 := by decide +kernel

private def box21891_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram21_run0.bind (run row21891Orientation.signs 6 0x98baa8b9a9b8a85484939853))).map Grid.toRows)
private def box21891_3_gram21_run32 : Option (Grid 12) := box21891_3_gram21_run32Rows.map Grid.ofRows
private theorem box21891_3_gram21_run32_eq : (box21891_3_gram21_run0.bind (run row21891Orientation.signs 6 0x98baa8b9a9b8a85484939853)) = box21891_3_gram21_run32 := by decide +kernel

private theorem box21891_3_gram21_run : box21891_3_gram20_left.bind (run row21891Orientation.signs 38 0x98baa8b9a9b8a8548493985395438532843282714351a8215421532143219460a940a240213032107164a154a05421539043614254328132827143513251a051405154315421532143215021) = box21891_3_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 6 0x98baa8b9a9b8a8548493985395438532843282714351a8215421532143219460a940a240213032107164a154a05421539043614254328132827143513251a051405154315421532143215021 box21891_3_gram21_run0_eq (box21891_3_gram21_run32_eq)

def box21891_3_gram21 : Tree 12 := .close 38 0x98baa8b9a9b8a8548493985395438532843282714351a8215421532143219460a940a240213032107164a154a05421539043614254328132827143513251a051405154315421532143215021
private theorem box21891_3_gram21_checked : box21891_3_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram21_run (by decide +kernel)

private def box21891_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram20_right.bind (run row21891Orientation.signs 15 0x946090438271a05194607164a15492439043614240515421432150213210))).map Grid.toRows)
private def box21891_3_gram22_run0 : Option (Grid 12) := box21891_3_gram22_run0Rows.map Grid.ofRows
private theorem box21891_3_gram22_run0_eq : (box21891_3_gram20_right.bind (run row21891Orientation.signs 15 0x946090438271a05194607164a15492439043614240515421432150213210)) = box21891_3_gram22_run0 := by decide +kernel

private theorem box21891_3_gram22_run : box21891_3_gram20_right.bind (run row21891Orientation.signs 15 0x946090438271a05194607164a15492439043614240515421432150213210) = box21891_3_gram22_run0 :=
  box21891_3_gram22_run0_eq

private def box21891_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram22_run0 0 0 2 4 (-72217054883625) false).map Grid.toRows)
private def box21891_3_gram22_left : Option (Grid 12) := box21891_3_gram22_leftRows.map Grid.ofRows
private theorem box21891_3_gram22_left_eq : splitChild? row21891Orientation.signs box21891_3_gram22_run0 0 0 2 4 (-72217054883625) false = box21891_3_gram22_left := by decide +kernel

private def box21891_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram22_run0 0 0 2 4 (-72217054883625) true).map Grid.toRows)
private def box21891_3_gram22_right : Option (Grid 12) := box21891_3_gram22_rightRows.map Grid.ofRows
private theorem box21891_3_gram22_right_eq : splitChild? row21891Orientation.signs box21891_3_gram22_run0 0 0 2 4 (-72217054883625) true = box21891_3_gram22_right := by decide +kernel

private def box21891_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram22_left.bind (run row21891Orientation.signs 32 0x84a5a86585a4a8548493853284329871867182718690946098baa8b9a9b88674a8548532843281328032987182716541a821a940a640a2407164a154a054914390436072976276426142a04270424051542143219240))).map Grid.toRows)
private def box21891_3_gram23_run0 : Option (Grid 12) := box21891_3_gram23_run0Rows.map Grid.ofRows
private theorem box21891_3_gram23_run0_eq : (box21891_3_gram22_left.bind (run row21891Orientation.signs 32 0x84a5a86585a4a8548493853284329871867182718690946098baa8b9a9b88674a8548532843281328032987182716541a821a940a640a2407164a154a054914390436072976276426142a04270424051542143219240)) = box21891_3_gram23_run0 := by decide +kernel

private def box21891_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram23_run0.bind (run row21891Orientation.signs 11 0x84a5a86585a4a8548493853284329871867182718690))).map Grid.toRows)
private def box21891_3_gram23_run32 : Option (Grid 12) := box21891_3_gram23_run32Rows.map Grid.ofRows
private theorem box21891_3_gram23_run32_eq : (box21891_3_gram23_run0.bind (run row21891Orientation.signs 11 0x84a5a86585a4a8548493853284329871867182718690)) = box21891_3_gram23_run32 := by decide +kernel

private theorem box21891_3_gram23_run : box21891_3_gram22_left.bind (run row21891Orientation.signs 43 0x84a5a86585a4a8548493853284329871867182718690946098baa8b9a9b88674a8548532843281328032987182716541a821a940a640a2407164a154a054914390436072976276426142a04270424051542143219240) = box21891_3_gram23_run32 :=
  run_from_eq row21891Orientation.signs 32 11 0x84a5a86585a4a8548493853284329871867182718690946098baa8b9a9b88674a8548532843281328032987182716541a821a940a640a2407164a154a054914390436072976276426142a04270424051542143219240 box21891_3_gram23_run0_eq (box21891_3_gram23_run32_eq)

def box21891_3_gram23 : Tree 12 := .close 43 0x84a5a86585a4a8548493853284329871867182718690946098baa8b9a9b88674a8548532843281328032987182716541a821a940a640a2407164a154a054914390436072976276426142a04270424051542143219240
private theorem box21891_3_gram23_checked : box21891_3_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram23_run (by decide +kernel)

private def box21891_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram22_right.bind (run row21891Orientation.signs 32 0xa9b8a86585a48674849385328432987182718690a940a64098baa8b9a865a0658674849391439043976285328432813280329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240))).map Grid.toRows)
private def box21891_3_gram24_run0 : Option (Grid 12) := box21891_3_gram24_run0Rows.map Grid.ofRows
private theorem box21891_3_gram24_run0_eq : (box21891_3_gram22_right.bind (run row21891Orientation.signs 32 0xa9b8a86585a48674849385328432987182718690a940a64098baa8b9a865a0658674849391439043976285328432813280329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240)) = box21891_3_gram24_run0 := by decide +kernel

private def box21891_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram24_run0.bind (run row21891Orientation.signs 14 0xa9b8a86585a48674849385328432987182718690a940a64098baa8b9))).map Grid.toRows)
private def box21891_3_gram24_run32 : Option (Grid 12) := box21891_3_gram24_run32Rows.map Grid.ofRows
private theorem box21891_3_gram24_run32_eq : (box21891_3_gram24_run0.bind (run row21891Orientation.signs 14 0xa9b8a86585a48674849385328432987182718690a940a64098baa8b9)) = box21891_3_gram24_run32 := by decide +kernel

private theorem box21891_3_gram24_run : box21891_3_gram22_right.bind (run row21891Orientation.signs 46 0xa9b8a86585a48674849385328432987182718690a940a64098baa8b9a865a0658674849391439043976285328432813280329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240) = box21891_3_gram24_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0xa9b8a86585a48674849385328432987182718690a940a64098baa8b9a865a0658674849391439043976285328432813280329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240 box21891_3_gram24_run0_eq (box21891_3_gram24_run32_eq)

def box21891_3_gram24 : Tree 12 := .close 46 0xa9b8a86585a48674849385328432987182718690a940a64098baa8b9a865a0658674849391439043976285328432813280329871827165419460a940a0657164a0549243914390436072976276426142704240516541542143219240
private theorem box21891_3_gram24_checked : box21891_3_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box21891_3_gram24_run (by decide +kernel)

def box21891_3_gram22 : Tree 12 := .split 15 0x946090438271a05194607164a15492439043614240515421432150213210 2 4 (-72217054883625) box21891_3_gram23 box21891_3_gram24
private theorem box21891_3_gram22_checked : box21891_3_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram22_run box21891_3_gram22_left_eq box21891_3_gram22_right_eq box21891_3_gram23_checked box21891_3_gram24_checked

def box21891_3_gram20 : Tree 12 := .split 16 0x9460716490436142435140519460617260727642704254324051543154214321 1 2 (63275064930060) box21891_3_gram21 box21891_3_gram22
private theorem box21891_3_gram20_checked : box21891_3_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram20_run box21891_3_gram20_left_eq box21891_3_gram20_right_eq box21891_3_gram21_checked box21891_3_gram22_checked

def box21891_3_gram14 : Tree 12 := .split 15 0x2153321021535321321021534372a1427051532150213210215332515321 2 4 (-83294812829021) box21891_3_gram15 box21891_3_gram20
private theorem box21891_3_gram14_checked : box21891_3_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box21891_3_gram14_run box21891_3_gram14_left_eq box21891_3_gram14_right_eq box21891_3_gram15_checked box21891_3_gram20_checked

private def box21891_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram13_right.bind (run row21891Orientation.signs 23 0x73215021213032107532813280328271a051823121303210213032107032a3417321432121303210a14221303210))).map Grid.toRows)
private def box21891_3_gram25_run0 : Option (Grid 12) := box21891_3_gram25_run0Rows.map Grid.ofRows
private theorem box21891_3_gram25_run0_eq : (box21891_3_gram13_right.bind (run row21891Orientation.signs 23 0x73215021213032107532813280328271a051823121303210213032107032a3417321432121303210a14221303210)) = box21891_3_gram25_run0 := by decide +kernel

private theorem box21891_3_gram25_run : box21891_3_gram13_right.bind (run row21891Orientation.signs 23 0x73215021213032107532813280328271a051823121303210213032107032a3417321432121303210a14221303210) = box21891_3_gram25_run0 :=
  box21891_3_gram25_run0_eq

private def box21891_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram25_run0 0 0 2 4 (-83294812829021) false).map Grid.toRows)
private def box21891_3_gram25_left : Option (Grid 12) := box21891_3_gram25_leftRows.map Grid.ofRows
private theorem box21891_3_gram25_left_eq : splitChild? row21891Orientation.signs box21891_3_gram25_run0 0 0 2 4 (-83294812829021) false = box21891_3_gram25_left := by decide +kernel

private def box21891_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram25_run0 0 0 2 4 (-83294812829021) true).map Grid.toRows)
private def box21891_3_gram25_right : Option (Grid 12) := box21891_3_gram25_rightRows.map Grid.ofRows
private theorem box21891_3_gram25_right_eq : splitChild? row21891Orientation.signs box21891_3_gram25_run0 0 0 2 4 (-83294812829021) true = box21891_3_gram25_right := by decide +kernel

private def box21891_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram25_left.bind (run row21891Orientation.signs 9 0xa051403143219460437260727642a142a240))).map Grid.toRows)
private def box21891_3_gram26_run0 : Option (Grid 12) := box21891_3_gram26_run0Rows.map Grid.ofRows
private theorem box21891_3_gram26_run0_eq : (box21891_3_gram25_left.bind (run row21891Orientation.signs 9 0xa051403143219460437260727642a142a240)) = box21891_3_gram26_run0 := by decide +kernel

private theorem box21891_3_gram26_run : box21891_3_gram25_left.bind (run row21891Orientation.signs 9 0xa051403143219460437260727642a142a240) = box21891_3_gram26_run0 :=
  box21891_3_gram26_run0_eq

private def box21891_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram26_run0 0 0 2 4 (-94372570774417) false).map Grid.toRows)
private def box21891_3_gram26_left : Option (Grid 12) := box21891_3_gram26_leftRows.map Grid.ofRows
private theorem box21891_3_gram26_left_eq : splitChild? row21891Orientation.signs box21891_3_gram26_run0 0 0 2 4 (-94372570774417) false = box21891_3_gram26_left := by decide +kernel

private def box21891_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram26_run0 0 0 2 4 (-94372570774417) true).map Grid.toRows)
private def box21891_3_gram26_right : Option (Grid 12) := box21891_3_gram26_rightRows.map Grid.ofRows
private theorem box21891_3_gram26_right_eq : splitChild? row21891Orientation.signs box21891_3_gram26_run0 0 0 2 4 (-94372570774417) true = box21891_3_gram26_right := by decide +kernel

private def box21891_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram26_left.bind (run row21891Orientation.signs 32 0x986098ba86baa8b9b6a9a9b880a6a67486939083a76298718671a960a86098baa8b9a674716486939163a762a742a73297819871a051a8216190a96097609160a6409163a25363726172607297627642a342a1426142a04270424031a3214321a2409240))).map Grid.toRows)
private def box21891_3_gram27_run0 : Option (Grid 12) := box21891_3_gram27_run0Rows.map Grid.ofRows
private theorem box21891_3_gram27_run0_eq : (box21891_3_gram26_left.bind (run row21891Orientation.signs 32 0x986098ba86baa8b9b6a9a9b880a6a67486939083a76298718671a960a86098baa8b9a674716486939163a762a742a73297819871a051a8216190a96097609160a6409163a25363726172607297627642a342a1426142a04270424031a3214321a2409240)) = box21891_3_gram27_run0 := by decide +kernel

private def box21891_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram27_run0.bind (run row21891Orientation.signs 18 0x986098ba86baa8b9b6a9a9b880a6a67486939083a76298718671a960a86098baa8b9a674))).map Grid.toRows)
private def box21891_3_gram27_run32 : Option (Grid 12) := box21891_3_gram27_run32Rows.map Grid.ofRows
private theorem box21891_3_gram27_run32_eq : (box21891_3_gram27_run0.bind (run row21891Orientation.signs 18 0x986098ba86baa8b9b6a9a9b880a6a67486939083a76298718671a960a86098baa8b9a674)) = box21891_3_gram27_run32 := by decide +kernel

private theorem box21891_3_gram27_run : box21891_3_gram26_left.bind (run row21891Orientation.signs 50 0x986098ba86baa8b9b6a9a9b880a6a67486939083a76298718671a960a86098baa8b9a674716486939163a762a742a73297819871a051a8216190a96097609160a6409163a25363726172607297627642a342a1426142a04270424031a3214321a2409240) = box21891_3_gram27_run32 :=
  run_from_eq row21891Orientation.signs 32 18 0x986098ba86baa8b9b6a9a9b880a6a67486939083a76298718671a960a86098baa8b9a674716486939163a762a742a73297819871a051a8216190a96097609160a6409163a25363726172607297627642a342a1426142a04270424031a3214321a2409240 box21891_3_gram27_run0_eq (box21891_3_gram27_run32_eq)

def box21891_3_gram27 : Tree 12 := .close 50 0x986098ba86baa8b9b6a9a9b880a6a67486939083a76298718671a960a86098baa8b9a674716486939163a762a742a73297819871a051a8216190a96097609160a6409163a25363726172607297627642a342a1426142a04270424031a3214321a2409240
private theorem box21891_3_gram27_checked : box21891_3_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram27_run (by decide +kernel)

private def box21891_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram26_right.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8609760a94098baa8b9a9b8869390838032978198718271a821a94098baa8b9a9b6a25397628132987153718271a82197609460a940a6409240b6a971649163a253976261427042827140515421a9609460a64092406372617260727642a34273427142a04270425432a34140314321))).map Grid.toRows)
private def box21891_3_gram28_run0 : Option (Grid 12) := box21891_3_gram28_run0Rows.map Grid.ofRows
private theorem box21891_3_gram28_run0_eq : (box21891_3_gram26_right.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8609760a94098baa8b9a9b8869390838032978198718271a821a94098baa8b9a9b6a25397628132987153718271a82197609460a940a6409240b6a971649163a253976261427042827140515421a9609460a64092406372617260727642a34273427142a04270425432a34140314321)) = box21891_3_gram28_run0 := by decide +kernel

private def box21891_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram28_run0.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8609760a94098baa8b9a9b8869390838032978198718271a821a94098baa8b9a9b6a25397628132987153718271a821))).map Grid.toRows)
private def box21891_3_gram28_run32 : Option (Grid 12) := box21891_3_gram28_run32Rows.map Grid.ofRows
private theorem box21891_3_gram28_run32_eq : (box21891_3_gram28_run0.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8609760a94098baa8b9a9b8869390838032978198718271a821a94098baa8b9a9b6a25397628132987153718271a821)) = box21891_3_gram28_run32 := by decide +kernel

private def box21891_3_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram28_run32.bind (run row21891Orientation.signs 4 0x86a08690a64098ba))).map Grid.toRows)
private def box21891_3_gram28_run64 : Option (Grid 12) := box21891_3_gram28_run64Rows.map Grid.ofRows
private theorem box21891_3_gram28_run64_eq : (box21891_3_gram28_run32.bind (run row21891Orientation.signs 4 0x86a08690a64098ba)) = box21891_3_gram28_run64 := by decide +kernel

private theorem box21891_3_gram28_run : box21891_3_gram26_right.bind (run row21891Orientation.signs 68 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8609760a94098baa8b9a9b8869390838032978198718271a821a94098baa8b9a9b6a25397628132987153718271a82197609460a940a6409240b6a971649163a253976261427042827140515421a9609460a64092406372617260727642a34273427142a04270425432a34140314321) = box21891_3_gram28_run64 :=
  run_from_eq row21891Orientation.signs 32 36 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8609760a94098baa8b9a9b8869390838032978198718271a821a94098baa8b9a9b6a25397628132987153718271a82197609460a940a6409240b6a971649163a253976261427042827140515421a9609460a64092406372617260727642a34273427142a04270425432a34140314321 box21891_3_gram28_run0_eq (run_from_eq row21891Orientation.signs 32 4 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8609760a94098baa8b9a9b8869390838032978198718271a821a94098baa8b9a9b6a25397628132987153718271a821 box21891_3_gram28_run32_eq (box21891_3_gram28_run64_eq))

def box21891_3_gram28 : Tree 12 := .close 68 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8609760a94098baa8b9a9b8869390838032978198718271a821a94098baa8b9a9b6a25397628132987153718271a82197609460a940a6409240b6a971649163a253976261427042827140515421a9609460a64092406372617260727642a34273427142a04270425432a34140314321
private theorem box21891_3_gram28_checked : box21891_3_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box21891_3_gram28_run (by decide +kernel)

def box21891_3_gram26 : Tree 12 := .split 9 0xa051403143219460437260727642a142a240 2 4 (-94372570774417) box21891_3_gram27 box21891_3_gram28
private theorem box21891_3_gram26_checked : box21891_3_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box21891_3_gram26_run box21891_3_gram26_left_eq box21891_3_gram26_right_eq box21891_3_gram27_checked box21891_3_gram28_checked

private def box21891_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram25_right.bind (run row21891Orientation.signs 5 0x61727642714254324321))).map Grid.toRows)
private def box21891_3_gram29_run0 : Option (Grid 12) := box21891_3_gram29_run0Rows.map Grid.ofRows
private theorem box21891_3_gram29_run0_eq : (box21891_3_gram25_right.bind (run row21891Orientation.signs 5 0x61727642714254324321)) = box21891_3_gram29_run0 := by decide +kernel

private theorem box21891_3_gram29_run : box21891_3_gram25_right.bind (run row21891Orientation.signs 5 0x61727642714254324321) = box21891_3_gram29_run0 :=
  box21891_3_gram29_run0_eq

private def box21891_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram29_run0 0 0 2 4 (-72217054883625) false).map Grid.toRows)
private def box21891_3_gram29_left : Option (Grid 12) := box21891_3_gram29_leftRows.map Grid.ofRows
private theorem box21891_3_gram29_left_eq : splitChild? row21891Orientation.signs box21891_3_gram29_run0 0 0 2 4 (-72217054883625) false = box21891_3_gram29_left := by decide +kernel

private def box21891_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram29_run0 0 0 2 4 (-72217054883625) true).map Grid.toRows)
private def box21891_3_gram29_right : Option (Grid 12) := box21891_3_gram29_rightRows.map Grid.ofRows
private theorem box21891_3_gram29_right_eq : splitChild? row21891Orientation.signs box21891_3_gram29_run0 0 0 2 4 (-72217054883625) true = box21891_3_gram29_right := by decide +kernel

private def box21891_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram29_left.bind (run row21891Orientation.signs 22 0xa8b9b6a9a9b6b6a998719762a940a64092409143a751a051946071647642a1426142a0426042405154214321))).map Grid.toRows)
private def box21891_3_gram30_run0 : Option (Grid 12) := box21891_3_gram30_run0Rows.map Grid.ofRows
private theorem box21891_3_gram30_run0_eq : (box21891_3_gram29_left.bind (run row21891Orientation.signs 22 0xa8b9b6a9a9b6b6a998719762a940a64092409143a751a051946071647642a1426142a0426042405154214321)) = box21891_3_gram30_run0 := by decide +kernel

private theorem box21891_3_gram30_run : box21891_3_gram29_left.bind (run row21891Orientation.signs 22 0xa8b9b6a9a9b6b6a998719762a940a64092409143a751a051946071647642a1426142a0426042405154214321) = box21891_3_gram30_run0 :=
  box21891_3_gram30_run0_eq

private def box21891_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram30_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box21891_3_gram30_left : Option (Grid 12) := box21891_3_gram30_leftRows.map Grid.ofRows
private theorem box21891_3_gram30_left_eq : splitChild? row21891Orientation.signs box21891_3_gram30_run0 0 0 1 2 (89190110825449) false = box21891_3_gram30_left := by decide +kernel

private def box21891_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram30_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box21891_3_gram30_right : Option (Grid 12) := box21891_3_gram30_rightRows.map Grid.ofRows
private theorem box21891_3_gram30_right_eq : splitChild? row21891Orientation.signs box21891_3_gram30_run0 0 0 1 2 (89190110825449) true = box21891_3_gram30_right := by decide +kernel

private def box21891_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram30_left.bind (run row21891Orientation.signs 32 0x40a9a9b8a086869398718671a8219460a940a640a24098baa8b9a9b8a87486747164a754a154a0549143904363726142604275328432813282714051542173215321432150213210))).map Grid.toRows)
private def box21891_3_gram31_run0 : Option (Grid 12) := box21891_3_gram31_run0Rows.map Grid.ofRows
private theorem box21891_3_gram31_run0_eq : (box21891_3_gram30_left.bind (run row21891Orientation.signs 32 0x40a9a9b8a086869398718671a8219460a940a640a24098baa8b9a9b8a87486747164a754a154a0549143904363726142604275328432813282714051542173215321432150213210)) = box21891_3_gram31_run0 := by decide +kernel

private def box21891_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram31_run0.bind (run row21891Orientation.signs 4 0x40a9a9b8a0868693))).map Grid.toRows)
private def box21891_3_gram31_run32 : Option (Grid 12) := box21891_3_gram31_run32Rows.map Grid.ofRows
private theorem box21891_3_gram31_run32_eq : (box21891_3_gram31_run0.bind (run row21891Orientation.signs 4 0x40a9a9b8a0868693)) = box21891_3_gram31_run32 := by decide +kernel

private theorem box21891_3_gram31_run : box21891_3_gram30_left.bind (run row21891Orientation.signs 36 0x40a9a9b8a086869398718671a8219460a940a640a24098baa8b9a9b8a87486747164a754a154a0549143904363726142604275328432813282714051542173215321432150213210) = box21891_3_gram31_run32 :=
  run_from_eq row21891Orientation.signs 32 4 0x40a9a9b8a086869398718671a8219460a940a640a24098baa8b9a9b8a87486747164a754a154a0549143904363726142604275328432813282714051542173215321432150213210 box21891_3_gram31_run0_eq (box21891_3_gram31_run32_eq)

def box21891_3_gram31 : Tree 12 := .close 36 0x40a9a9b8a086869398718671a8219460a940a640a24098baa8b9a9b8a87486747164a754a154a0549143904363726142604275328432813282714051542173215321432150213210
private theorem box21891_3_gram31_checked : box21891_3_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram31_run (by decide +kernel)

private def box21891_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram30_right.bind (run row21891Orientation.signs 32 0xb187b1a5b7a4b5a4a754a154b493b583b3a2853275328271a7515421a321732153214321946021303210b2a6b296a154a2536072a342a1427142704260424051a341542153214321502121303210))).map Grid.toRows)
private def box21891_3_gram32_run0 : Option (Grid 12) := box21891_3_gram32_run0Rows.map Grid.ofRows
private theorem box21891_3_gram32_run0_eq : (box21891_3_gram30_right.bind (run row21891Orientation.signs 32 0xb187b1a5b7a4b5a4a754a154b493b583b3a2853275328271a7515421a321732153214321946021303210b2a6b296a154a2536072a342a1427142704260424051a341542153214321502121303210)) = box21891_3_gram32_run0 := by decide +kernel

private def box21891_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram32_run0.bind (run row21891Orientation.signs 7 0xb187b1a5b7a4b5a4a754a154b493))).map Grid.toRows)
private def box21891_3_gram32_run32 : Option (Grid 12) := box21891_3_gram32_run32Rows.map Grid.ofRows
private theorem box21891_3_gram32_run32_eq : (box21891_3_gram32_run0.bind (run row21891Orientation.signs 7 0xb187b1a5b7a4b5a4a754a154b493)) = box21891_3_gram32_run32 := by decide +kernel

private theorem box21891_3_gram32_run : box21891_3_gram30_right.bind (run row21891Orientation.signs 39 0xb187b1a5b7a4b5a4a754a154b493b583b3a2853275328271a7515421a321732153214321946021303210b2a6b296a154a2536072a342a1427142704260424051a341542153214321502121303210) = box21891_3_gram32_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0xb187b1a5b7a4b5a4a754a154b493b583b3a2853275328271a7515421a321732153214321946021303210b2a6b296a154a2536072a342a1427142704260424051a341542153214321502121303210 box21891_3_gram32_run0_eq (box21891_3_gram32_run32_eq)

def box21891_3_gram32 : Tree 12 := .close 39 0xb187b1a5b7a4b5a4a754a154b493b583b3a2853275328271a7515421a321732153214321946021303210b2a6b296a154a2536072a342a1427142704260424051a341542153214321502121303210
private theorem box21891_3_gram32_checked : box21891_3_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box21891_3_gram32_run (by decide +kernel)

def box21891_3_gram30 : Tree 12 := .split 22 0xa8b9b6a9a9b6b6a998719762a940a64092409143a751a051946071647642a1426142a0426042405154214321 1 2 (89190110825449) box21891_3_gram31 box21891_3_gram32
private theorem box21891_3_gram30_checked : box21891_3_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box21891_3_gram30_run box21891_3_gram30_left_eq box21891_3_gram30_right_eq box21891_3_gram31_checked box21891_3_gram32_checked

private def box21891_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram29_right.bind (run row21891Orientation.signs 26 0xb6a9a9b6b6a99762a9409240a86094609043813286718271a05194607164a15486726072764273426142a0427042405154214321))).map Grid.toRows)
private def box21891_3_gram33_run0 : Option (Grid 12) := box21891_3_gram33_run0Rows.map Grid.ofRows
private theorem box21891_3_gram33_run0_eq : (box21891_3_gram29_right.bind (run row21891Orientation.signs 26 0xb6a9a9b6b6a99762a9409240a86094609043813286718271a05194607164a15486726072764273426142a0427042405154214321)) = box21891_3_gram33_run0 := by decide +kernel

private theorem box21891_3_gram33_run : box21891_3_gram29_right.bind (run row21891Orientation.signs 26 0xb6a9a9b6b6a99762a9409240a86094609043813286718271a05194607164a15486726072764273426142a0427042405154214321) = box21891_3_gram33_run0 :=
  box21891_3_gram33_run0_eq

private def box21891_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram33_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box21891_3_gram33_left : Option (Grid 12) := box21891_3_gram33_leftRows.map Grid.ofRows
private theorem box21891_3_gram33_left_eq : splitChild? row21891Orientation.signs box21891_3_gram33_run0 0 0 1 2 (89190110825449) false = box21891_3_gram33_left := by decide +kernel

private def box21891_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram33_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box21891_3_gram33_right : Option (Grid 12) := box21891_3_gram33_rightRows.map Grid.ofRows
private theorem box21891_3_gram33_right_eq : splitChild? row21891Orientation.signs box21891_3_gram33_run0 0 0 1 2 (89190110825449) true = box21891_3_gram33_right := by decide +kernel

private def box21891_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram33_left.bind (run row21891Orientation.signs 22 0xa8b9a9b89871a821a940a24098ba7164a854a154a05491439043614285328432827140515421432150213210))).map Grid.toRows)
private def box21891_3_gram34_run0 : Option (Grid 12) := box21891_3_gram34_run0Rows.map Grid.ofRows
private theorem box21891_3_gram34_run0_eq : (box21891_3_gram33_left.bind (run row21891Orientation.signs 22 0xa8b9a9b89871a821a940a24098ba7164a854a154a05491439043614285328432827140515421432150213210)) = box21891_3_gram34_run0 := by decide +kernel

private theorem box21891_3_gram34_run : box21891_3_gram33_left.bind (run row21891Orientation.signs 22 0xa8b9a9b89871a821a940a24098ba7164a854a154a05491439043614285328432827140515421432150213210) = box21891_3_gram34_run0 :=
  box21891_3_gram34_run0_eq

def box21891_3_gram34 : Tree 12 := .close 22 0xa8b9a9b89871a821a940a24098ba7164a854a154a05491439043614285328432827140515421432150213210
private theorem box21891_3_gram34_checked : box21891_3_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram34_run (by decide +kernel)

private def box21891_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram33_right.bind (run row21891Orientation.signs 32 0x40a9a9b89871a0514051a821542150219460a940a2402130321098baa9b6a874a674a754a154a054a75391439043a342a142714275328432813282714051a3415421732153214321502121303210))).map Grid.toRows)
private def box21891_3_gram35_run0 : Option (Grid 12) := box21891_3_gram35_run0Rows.map Grid.ofRows
private theorem box21891_3_gram35_run0_eq : (box21891_3_gram33_right.bind (run row21891Orientation.signs 32 0x40a9a9b89871a0514051a821542150219460a940a2402130321098baa9b6a874a674a754a154a054a75391439043a342a142714275328432813282714051a3415421732153214321502121303210)) = box21891_3_gram35_run0 := by decide +kernel

private def box21891_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram35_run0.bind (run row21891Orientation.signs 7 0x40a9a9b89871a0514051a8215421))).map Grid.toRows)
private def box21891_3_gram35_run32 : Option (Grid 12) := box21891_3_gram35_run32Rows.map Grid.ofRows
private theorem box21891_3_gram35_run32_eq : (box21891_3_gram35_run0.bind (run row21891Orientation.signs 7 0x40a9a9b89871a0514051a8215421)) = box21891_3_gram35_run32 := by decide +kernel

private theorem box21891_3_gram35_run : box21891_3_gram33_right.bind (run row21891Orientation.signs 39 0x40a9a9b89871a0514051a821542150219460a940a2402130321098baa9b6a874a674a754a154a054a75391439043a342a142714275328432813282714051a3415421732153214321502121303210) = box21891_3_gram35_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0x40a9a9b89871a0514051a821542150219460a940a2402130321098baa9b6a874a674a754a154a054a75391439043a342a142714275328432813282714051a3415421732153214321502121303210 box21891_3_gram35_run0_eq (box21891_3_gram35_run32_eq)

def box21891_3_gram35 : Tree 12 := .close 39 0x40a9a9b89871a0514051a821542150219460a940a2402130321098baa9b6a874a674a754a154a054a75391439043a342a142714275328432813282714051a3415421732153214321502121303210
private theorem box21891_3_gram35_checked : box21891_3_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box21891_3_gram35_run (by decide +kernel)

def box21891_3_gram33 : Tree 12 := .split 26 0xb6a9a9b6b6a99762a9409240a86094609043813286718271a05194607164a15486726072764273426142a0427042405154214321 1 2 (89190110825449) box21891_3_gram34 box21891_3_gram35
private theorem box21891_3_gram33_checked : box21891_3_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram33_run box21891_3_gram33_left_eq box21891_3_gram33_right_eq box21891_3_gram34_checked box21891_3_gram35_checked

def box21891_3_gram29 : Tree 12 := .split 5 0x61727642714254324321 2 4 (-72217054883625) box21891_3_gram30 box21891_3_gram33
private theorem box21891_3_gram29_checked : box21891_3_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram29_run box21891_3_gram29_left_eq box21891_3_gram29_right_eq box21891_3_gram30_checked box21891_3_gram33_checked

def box21891_3_gram25 : Tree 12 := .split 23 0x73215021213032107532813280328271a051823121303210213032107032a3417321432121303210a14221303210 2 4 (-83294812829021) box21891_3_gram26 box21891_3_gram29
private theorem box21891_3_gram25_checked : box21891_3_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram25_run box21891_3_gram25_left_eq box21891_3_gram25_right_eq box21891_3_gram26_checked box21891_3_gram29_checked

def box21891_3_gram13 : Tree 12 := .split 0 0x0 1 2 (78904284245927) box21891_3_gram14 box21891_3_gram25
private theorem box21891_3_gram13_checked : box21891_3_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_3_gram13_run box21891_3_gram13_left_eq box21891_3_gram13_right_eq box21891_3_gram14_checked box21891_3_gram25_checked

private def box21891_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21891_3_gram36_run0 : Option (Grid 12) := box21891_3_gram36_run0Rows.map Grid.ofRows
private theorem box21891_3_gram36_run0_eq : (box21891_3_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642)) = box21891_3_gram36_run0 := by decide +kernel

private theorem box21891_3_gram36_run : box21891_3_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642) = box21891_3_gram36_run0 :=
  box21891_3_gram36_run0_eq

def box21891_3_gram36 : Tree 12 := .close 3 0x764242767642
private theorem box21891_3_gram36_checked : box21891_3_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box21891_3_gram36_run (by decide +kernel)

def box21891_3_gram12 : Tree 12 := .split 0 0x0 2 4 (-61139296938228) box21891_3_gram13 box21891_3_gram36
theorem box21891_3_gram12_checked : box21891_3_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram12_run box21891_3_gram12_left_eq box21891_3_gram12_right_eq box21891_3_gram13_checked box21891_3_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
