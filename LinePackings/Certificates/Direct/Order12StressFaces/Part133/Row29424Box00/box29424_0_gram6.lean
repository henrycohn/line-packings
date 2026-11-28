module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box00.Bounds

/-! # Gram checks for row 29424 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_0_gram6_run : box29424_0_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_0_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_0_gram0_right

private def box29424_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram0_right 0 0 2 4 (-101195101549551) false).map Grid.toRows)
private def box29424_0_gram6_left : Option (Grid 12) := box29424_0_gram6_leftRows.map Grid.ofRows
private theorem box29424_0_gram6_left_eq : splitChild? row29424Orientation.signs box29424_0_gram0_right 0 0 2 4 (-101195101549551) false = box29424_0_gram6_left := by decide +kernel

private def box29424_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram0_right 0 0 2 4 (-101195101549551) true).map Grid.toRows)
private def box29424_0_gram6_right : Option (Grid 12) := box29424_0_gram6_rightRows.map Grid.ofRows
private theorem box29424_0_gram6_right_eq : splitChild? row29424Orientation.signs box29424_0_gram0_right 0 0 2 4 (-101195101549551) true = box29424_0_gram6_right := by decide +kernel

private def box29424_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram6_left.bind (run row29424Orientation.signs 1 0x3240))).map Grid.toRows)
private def box29424_0_gram7_run0 : Option (Grid 12) := box29424_0_gram7_run0Rows.map Grid.ofRows
private theorem box29424_0_gram7_run0_eq : (box29424_0_gram6_left.bind (run row29424Orientation.signs 1 0x3240)) = box29424_0_gram7_run0 := by decide +kernel

private theorem box29424_0_gram7_run : box29424_0_gram6_left.bind (run row29424Orientation.signs 1 0x3240) = box29424_0_gram7_run0 :=
  box29424_0_gram7_run0_eq

private def box29424_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram7_run0 0 0 0 8 (157739010438956) false).map Grid.toRows)
private def box29424_0_gram7_left : Option (Grid 12) := box29424_0_gram7_leftRows.map Grid.ofRows
private theorem box29424_0_gram7_left_eq : splitChild? row29424Orientation.signs box29424_0_gram7_run0 0 0 0 8 (157739010438956) false = box29424_0_gram7_left := by decide +kernel

private def box29424_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram7_run0 0 0 0 8 (157739010438956) true).map Grid.toRows)
private def box29424_0_gram7_right : Option (Grid 12) := box29424_0_gram7_rightRows.map Grid.ofRows
private theorem box29424_0_gram7_right_eq : splitChild? row29424Orientation.signs box29424_0_gram7_run0 0 0 0 8 (157739010438956) true = box29424_0_gram7_right := by decide +kernel

private def box29424_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram7_left.bind (run row29424Orientation.signs 2 0x87308420))).map Grid.toRows)
private def box29424_0_gram8_run0 : Option (Grid 12) := box29424_0_gram8_run0Rows.map Grid.ofRows
private theorem box29424_0_gram8_run0_eq : (box29424_0_gram7_left.bind (run row29424Orientation.signs 2 0x87308420)) = box29424_0_gram8_run0 := by decide +kernel

private theorem box29424_0_gram8_run : box29424_0_gram7_left.bind (run row29424Orientation.signs 2 0x87308420) = box29424_0_gram8_run0 :=
  box29424_0_gram8_run0_eq

private def box29424_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram8_run0 0 0 2 4 (-142550317843509) false).map Grid.toRows)
private def box29424_0_gram8_left : Option (Grid 12) := box29424_0_gram8_leftRows.map Grid.ofRows
private theorem box29424_0_gram8_left_eq : splitChild? row29424Orientation.signs box29424_0_gram8_run0 0 0 2 4 (-142550317843509) false = box29424_0_gram8_left := by decide +kernel

private def box29424_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram8_run0 0 0 2 4 (-142550317843509) true).map Grid.toRows)
private def box29424_0_gram8_right : Option (Grid 12) := box29424_0_gram8_rightRows.map Grid.ofRows
private theorem box29424_0_gram8_right_eq : splitChild? row29424Orientation.signs box29424_0_gram8_run0 0 0 2 4 (-142550317843509) true = box29424_0_gram8_right := by decide +kernel

private def box29424_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram8_left.bind (run row29424Orientation.signs 9 0x708480748764847287627642423121408420))).map Grid.toRows)
private def box29424_0_gram9_run0 : Option (Grid 12) := box29424_0_gram9_run0Rows.map Grid.ofRows
private theorem box29424_0_gram9_run0_eq : (box29424_0_gram8_left.bind (run row29424Orientation.signs 9 0x708480748764847287627642423121408420)) = box29424_0_gram9_run0 := by decide +kernel

private theorem box29424_0_gram9_run : box29424_0_gram8_left.bind (run row29424Orientation.signs 9 0x708480748764847287627642423121408420) = box29424_0_gram9_run0 :=
  box29424_0_gram9_run0_eq

def box29424_0_gram9 : Tree 12 := .close 9 0x708480748764847287627642423121408420
private theorem box29424_0_gram9_checked : box29424_0_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box29424_0_gram9_run (by decide +kernel)

private def box29424_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram8_right.bind (run row29424Orientation.signs 16 0x9083834083707082847283418740814070828472874081202174876484727642))).map Grid.toRows)
private def box29424_0_gram10_run0 : Option (Grid 12) := box29424_0_gram10_run0Rows.map Grid.ofRows
private theorem box29424_0_gram10_run0_eq : (box29424_0_gram8_right.bind (run row29424Orientation.signs 16 0x9083834083707082847283418740814070828472874081202174876484727642)) = box29424_0_gram10_run0 := by decide +kernel

private theorem box29424_0_gram10_run : box29424_0_gram8_right.bind (run row29424Orientation.signs 16 0x9083834083707082847283418740814070828472874081202174876484727642) = box29424_0_gram10_run0 :=
  box29424_0_gram10_run0_eq

private def box29424_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram10_run0 0 0 0 8 (134529856135711) false).map Grid.toRows)
private def box29424_0_gram10_left : Option (Grid 12) := box29424_0_gram10_leftRows.map Grid.ofRows
private theorem box29424_0_gram10_left_eq : splitChild? row29424Orientation.signs box29424_0_gram10_run0 0 0 0 8 (134529856135711) false = box29424_0_gram10_left := by decide +kernel

private def box29424_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram10_run0 0 0 0 8 (134529856135711) true).map Grid.toRows)
private def box29424_0_gram10_right : Option (Grid 12) := box29424_0_gram10_rightRows.map Grid.ofRows
private theorem box29424_0_gram10_right_eq : splitChild? row29424Orientation.signs box29424_0_gram10_run0 0 0 0 8 (134529856135711) true = box29424_0_gram10_right := by decide +kernel

private def box29424_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram10_left.bind (run row29424Orientation.signs 32 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a4708470874085407340714075a885a750a4a084708254717541a47087408540714075a885a750a4a084708254717541a470847087408540714075a885a75073a0827082a4715471754184708740854073407140a186a68461745073a6827082867254717541762184708740734081407140a098a287904370829480847087408420))).map Grid.toRows)
private def box29424_0_gram11_run0 : Option (Grid 12) := box29424_0_gram11_run0Rows.map Grid.ofRows
private theorem box29424_0_gram11_run0_eq : (box29424_0_gram10_left.bind (run row29424Orientation.signs 32 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a4708470874085407340714075a885a750a4a084708254717541a47087408540714075a885a750a4a084708254717541a470847087408540714075a885a75073a0827082a4715471754184708740854073407140a186a68461745073a6827082867254717541762184708740734081407140a098a287904370829480847087408420)) = box29424_0_gram11_run0 := by decide +kernel

private def box29424_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram11_run0.bind (run row29424Orientation.signs 32 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a4708470874085407340714075a885a750a4a084708254717541a47087408540714075a885a750a4a084708254717541a470847087408540714075a885a75073a082))).map Grid.toRows)
private def box29424_0_gram11_run32 : Option (Grid 12) := box29424_0_gram11_run32Rows.map Grid.ofRows
private theorem box29424_0_gram11_run32_eq : (box29424_0_gram11_run0.bind (run row29424Orientation.signs 32 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a4708470874085407340714075a885a750a4a084708254717541a47087408540714075a885a750a4a084708254717541a470847087408540714075a885a75073a082)) = box29424_0_gram11_run32 := by decide +kernel

private def box29424_0_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram11_run32.bind (run row29424Orientation.signs 27 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a470))).map Grid.toRows)
private def box29424_0_gram11_run64 : Option (Grid 12) := box29424_0_gram11_run64Rows.map Grid.ofRows
private theorem box29424_0_gram11_run64_eq : (box29424_0_gram11_run32.bind (run row29424Orientation.signs 27 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a470)) = box29424_0_gram11_run64 := by decide +kernel

private theorem box29424_0_gram11_run : box29424_0_gram10_left.bind (run row29424Orientation.signs 91 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a4708470874085407340714075a885a750a4a084708254717541a47087408540714075a885a750a4a084708254717541a470847087408540714075a885a75073a0827082a4715471754184708740854073407140a186a68461745073a6827082867254717541762184708740734081407140a098a287904370829480847087408420) = box29424_0_gram11_run64 :=
  run_from_eq row29424Orientation.signs 32 59 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a4708470874085407340714075a885a750a4a084708254717541a47087408540714075a885a750a4a084708254717541a470847087408540714075a885a75073a0827082a4715471754184708740854073407140a186a68461745073a6827082867254717541762184708740734081407140a098a287904370829480847087408420 box29424_0_gram11_run0_eq (run_from_eq row29424Orientation.signs 32 27 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a4708470874085407340714075a885a750a4a084708254717541a47087408540714075a885a750a4a084708254717541a470847087408540714075a885a75073a082 box29424_0_gram11_run32_eq (box29424_0_gram11_run64_eq))

def box29424_0_gram11 : Tree 12 := .close 91 0xa854548184a0a4708540814054a884a585a450a4a084a0545471a47085407540714075a885a750a4a084a0545073708254717541a4708470874085407340714075a885a750a4a084708254717541a47087408540714075a885a750a4a084708254717541a470847087408540714075a885a75073a0827082a4715471754184708740854073407140a186a68461745073a6827082867254717541762184708740734081407140a098a287904370829480847087408420
private theorem box29424_0_gram11_checked : box29424_0_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box29424_0_gram11_run (by decide +kernel)

private def box29424_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram10_right.bind (run row29424Orientation.signs 9 0x617421748672762132707340714070828740))).map Grid.toRows)
private def box29424_0_gram12_run0 : Option (Grid 12) := box29424_0_gram12_run0Rows.map Grid.ofRows
private theorem box29424_0_gram12_run0_eq : (box29424_0_gram10_right.bind (run row29424Orientation.signs 9 0x617421748672762132707340714070828740)) = box29424_0_gram12_run0 := by decide +kernel

private theorem box29424_0_gram12_run : box29424_0_gram10_right.bind (run row29424Orientation.signs 9 0x617421748672762132707340714070828740) = box29424_0_gram12_run0 :=
  box29424_0_gram12_run0_eq

private def box29424_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram12_run0 0 0 2 4 (-121872709696530) false).map Grid.toRows)
private def box29424_0_gram12_left : Option (Grid 12) := box29424_0_gram12_leftRows.map Grid.ofRows
private theorem box29424_0_gram12_left_eq : splitChild? row29424Orientation.signs box29424_0_gram12_run0 0 0 2 4 (-121872709696530) false = box29424_0_gram12_left := by decide +kernel

private def box29424_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram12_run0 0 0 2 4 (-121872709696530) true).map Grid.toRows)
private def box29424_0_gram12_right : Option (Grid 12) := box29424_0_gram12_rightRows.map Grid.ofRows
private theorem box29424_0_gram12_right_eq : splitChild? row29424Orientation.signs box29424_0_gram12_run0 0 0 2 4 (-121872709696530) true = box29424_0_gram12_right := by decide +kernel

private def box29424_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram12_left.bind (run row29424Orientation.signs 32 0x52b152818561b261526165b985a761b5b16575b3b7639543b392b1929132b29196819481928165715471b26175419421b321632163408140b196b165658460846174217486728472b7627162764291329681928160218740324081408420))).map Grid.toRows)
private def box29424_0_gram13_run0 : Option (Grid 12) := box29424_0_gram13_run0Rows.map Grid.ofRows
private theorem box29424_0_gram13_run0_eq : (box29424_0_gram12_left.bind (run row29424Orientation.signs 32 0x52b152818561b261526165b985a761b5b16575b3b7639543b392b1929132b29196819481928165715471b26175419421b321632163408140b196b165658460846174217486728472b7627162764291329681928160218740324081408420)) = box29424_0_gram13_run0 := by decide +kernel

private def box29424_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram13_run0.bind (run row29424Orientation.signs 15 0x52b152818561b261526165b985a761b5b16575b3b7639543b392b1929132))).map Grid.toRows)
private def box29424_0_gram13_run32 : Option (Grid 12) := box29424_0_gram13_run32Rows.map Grid.ofRows
private theorem box29424_0_gram13_run32_eq : (box29424_0_gram13_run0.bind (run row29424Orientation.signs 15 0x52b152818561b261526165b985a761b5b16575b3b7639543b392b1929132)) = box29424_0_gram13_run32 := by decide +kernel

private theorem box29424_0_gram13_run : box29424_0_gram12_left.bind (run row29424Orientation.signs 47 0x52b152818561b261526165b985a761b5b16575b3b7639543b392b1929132b29196819481928165715471b26175419421b321632163408140b196b165658460846174217486728472b7627162764291329681928160218740324081408420) = box29424_0_gram13_run32 :=
  run_from_eq row29424Orientation.signs 32 15 0x52b152818561b261526165b985a761b5b16575b3b7639543b392b1929132b29196819481928165715471b26175419421b321632163408140b196b165658460846174217486728472b7627162764291329681928160218740324081408420 box29424_0_gram13_run0_eq (box29424_0_gram13_run32_eq)

def box29424_0_gram13 : Tree 12 := .close 47 0x52b152818561b261526165b985a761b5b16575b3b7639543b392b1929132b29196819481928165715471b26175419421b321632163408140b196b165658460846174217486728472b7627162764291329681928160218740324081408420
private theorem box29424_0_gram13_checked : box29424_0_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box29424_0_gram13_run (by decide +kernel)

private def box29424_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram12_right.bind (run row29424Orientation.signs 24 0x8651862185a775b365b3b763b392b76287329281b261b3216321213081203210b1656584617476423240814021408420))).map Grid.toRows)
private def box29424_0_gram14_run0 : Option (Grid 12) := box29424_0_gram14_run0Rows.map Grid.ofRows
private theorem box29424_0_gram14_run0_eq : (box29424_0_gram12_right.bind (run row29424Orientation.signs 24 0x8651862185a775b365b3b763b392b76287329281b261b3216321213081203210b1656584617476423240814021408420)) = box29424_0_gram14_run0 := by decide +kernel

private theorem box29424_0_gram14_run : box29424_0_gram12_right.bind (run row29424Orientation.signs 24 0x8651862185a775b365b3b763b392b76287329281b261b3216321213081203210b1656584617476423240814021408420) = box29424_0_gram14_run0 :=
  box29424_0_gram14_run0_eq

def box29424_0_gram14 : Tree 12 := .close 24 0x8651862185a775b365b3b763b392b76287329281b261b3216321213081203210b1656584617476423240814021408420
private theorem box29424_0_gram14_checked : box29424_0_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box29424_0_gram14_run (by decide +kernel)

def box29424_0_gram12 : Tree 12 := .split 9 0x617421748672762132707340714070828740 2 4 (-121872709696530) box29424_0_gram13 box29424_0_gram14
private theorem box29424_0_gram12_checked : box29424_0_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box29424_0_gram12_run box29424_0_gram12_left_eq box29424_0_gram12_right_eq box29424_0_gram13_checked box29424_0_gram14_checked

def box29424_0_gram10 : Tree 12 := .split 16 0x9083834083707082847283418740814070828472874081202174876484727642 0 8 (134529856135711) box29424_0_gram11 box29424_0_gram12
private theorem box29424_0_gram10_checked : box29424_0_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box29424_0_gram10_run box29424_0_gram10_left_eq box29424_0_gram10_right_eq box29424_0_gram11_checked box29424_0_gram12_checked

def box29424_0_gram8 : Tree 12 := .split 2 0x87308420 2 4 (-142550317843509) box29424_0_gram9 box29424_0_gram10
private theorem box29424_0_gram8_checked : box29424_0_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box29424_0_gram8_run box29424_0_gram8_left_eq box29424_0_gram8_right_eq box29424_0_gram9_checked box29424_0_gram10_checked

private def box29424_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram7_right.bind (run row29424Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29424_0_gram15_run0 : Option (Grid 12) := box29424_0_gram15_run0Rows.map Grid.ofRows
private theorem box29424_0_gram15_run0_eq : (box29424_0_gram7_right.bind (run row29424Orientation.signs 1 0x8320)) = box29424_0_gram15_run0 := by decide +kernel

private theorem box29424_0_gram15_run : box29424_0_gram7_right.bind (run row29424Orientation.signs 1 0x8320) = box29424_0_gram15_run0 :=
  box29424_0_gram15_run0_eq

private def box29424_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram15_run0 0 0 2 4 (-142550317843509) false).map Grid.toRows)
private def box29424_0_gram15_left : Option (Grid 12) := box29424_0_gram15_leftRows.map Grid.ofRows
private theorem box29424_0_gram15_left_eq : splitChild? row29424Orientation.signs box29424_0_gram15_run0 0 0 2 4 (-142550317843509) false = box29424_0_gram15_left := by decide +kernel

private def box29424_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram15_run0 0 0 2 4 (-142550317843509) true).map Grid.toRows)
private def box29424_0_gram15_right : Option (Grid 12) := box29424_0_gram15_rightRows.map Grid.ofRows
private theorem box29424_0_gram15_right_eq : splitChild? row29424Orientation.signs box29424_0_gram15_run0 0 0 2 4 (-142550317843509) true = box29424_0_gram15_right := by decide +kernel

private def box29424_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram15_left.bind (run row29424Orientation.signs 32 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b291928196217621952165b9a287b1658732953291329281962181403210217452738392978284727162874276428042913292815261754142317340814071403210528461742174847271627062764260429132928154714231762187408340814071408130832032102174876484728372876271627062764260424231324021408420))).map Grid.toRows)
private def box29424_0_gram16_run0 : Option (Grid 12) := box29424_0_gram16_run0Rows.map Grid.ofRows
private theorem box29424_0_gram16_run0_eq : (box29424_0_gram15_left.bind (run row29424Orientation.signs 32 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b291928196217621952165b9a287b1658732953291329281962181403210217452738392978284727162874276428042913292815261754142317340814071403210528461742174847271627062764260429132928154714231762187408340814071408130832032102174876484728372876271627062764260424231324021408420)) = box29424_0_gram16_run0 := by decide +kernel

private def box29424_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram16_run0.bind (run row29424Orientation.signs 32 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b291928196217621952165b9a287b16587329532913292819621814032102174527383929782847271628742764280429132928152617541423173408140714032105284))).map Grid.toRows)
private def box29424_0_gram16_run32 : Option (Grid 12) := box29424_0_gram16_run32Rows.map Grid.ofRows
private theorem box29424_0_gram16_run32_eq : (box29424_0_gram16_run0.bind (run row29424Orientation.signs 32 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b291928196217621952165b9a287b16587329532913292819621814032102174527383929782847271628742764280429132928152617541423173408140714032105284)) = box29424_0_gram16_run32 := by decide +kernel

private def box29424_0_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram16_run32.bind (run row29424Orientation.signs 32 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b2919281))).map Grid.toRows)
private def box29424_0_gram16_run64 : Option (Grid 12) := box29424_0_gram16_run64Rows.map Grid.ofRows
private theorem box29424_0_gram16_run64_eq : (box29424_0_gram16_run32.bind (run row29424Orientation.signs 32 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b2919281)) = box29424_0_gram16_run64 := by decide +kernel

private def box29424_0_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram16_run64.bind (run row29424Orientation.signs 6 0x75a3a392a921a321734075b9))).map Grid.toRows)
private def box29424_0_gram16_run96 : Option (Grid 12) := box29424_0_gram16_run96Rows.map Grid.ofRows
private theorem box29424_0_gram16_run96_eq : (box29424_0_gram16_run64.bind (run row29424Orientation.signs 6 0x75a3a392a921a321734075b9)) = box29424_0_gram16_run96 := by decide +kernel

private theorem box29424_0_gram16_run : box29424_0_gram15_left.bind (run row29424Orientation.signs 102 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b291928196217621952165b9a287b1658732953291329281962181403210217452738392978284727162874276428042913292815261754142317340814071403210528461742174847271627062764260429132928154714231762187408340814071408130832032102174876484728372876271627062764260424231324021408420) = box29424_0_gram16_run96 :=
  run_from_eq row29424Orientation.signs 32 70 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b291928196217621952165b9a287b1658732953291329281962181403210217452738392978284727162874276428042913292815261754142317340814071403210528461742174847271627062764260429132928154714231762187408340814071408130832032102174876484728372876271627062764260424231324021408420 box29424_0_gram16_run0_eq (run_from_eq row29424Orientation.signs 32 38 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b291928196217621952165b9a287b16587329532913292819621814032102174527383929782847271628742764280429132928152617541423173408140714032105284 box29424_0_gram16_run32_eq (run_from_eq row29424Orientation.signs 32 6 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b2919281 box29424_0_gram16_run64_eq (box29424_0_gram16_run96_eq)))

def box29424_0_gram16 : Tree 12 := .close 102 0x75a3a392a921a321734075b997a8a198a297a273a392b76270626042973287329532b791b2919281a971b261526165b9a398b16561748392a192a9829782b162b732973295329132b291928196217621952165b9a287b1658732953291329281962181403210217452738392978284727162874276428042913292815261754142317340814071403210528461742174847271627062764260429132928154714231762187408340814071408130832032102174876484728372876271627062764260424231324021408420
private theorem box29424_0_gram16_checked : box29424_0_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box29424_0_gram16_run (by decide +kernel)

private def box29424_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram15_right.bind (run row29424Orientation.signs 2 0x21747642))).map Grid.toRows)
private def box29424_0_gram17_run0 : Option (Grid 12) := box29424_0_gram17_run0Rows.map Grid.ofRows
private theorem box29424_0_gram17_run0_eq : (box29424_0_gram15_right.bind (run row29424Orientation.signs 2 0x21747642)) = box29424_0_gram17_run0 := by decide +kernel

private theorem box29424_0_gram17_run : box29424_0_gram15_right.bind (run row29424Orientation.signs 2 0x21747642) = box29424_0_gram17_run0 :=
  box29424_0_gram17_run0_eq

private def box29424_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram17_run0 0 0 0 8 (180948164742201) false).map Grid.toRows)
private def box29424_0_gram17_left : Option (Grid 12) := box29424_0_gram17_leftRows.map Grid.ofRows
private theorem box29424_0_gram17_left_eq : splitChild? row29424Orientation.signs box29424_0_gram17_run0 0 0 0 8 (180948164742201) false = box29424_0_gram17_left := by decide +kernel

private def box29424_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram17_run0 0 0 0 8 (180948164742201) true).map Grid.toRows)
private def box29424_0_gram17_right : Option (Grid 12) := box29424_0_gram17_rightRows.map Grid.ofRows
private theorem box29424_0_gram17_right_eq : splitChild? row29424Orientation.signs box29424_0_gram17_run0 0 0 0 8 (180948164742201) true = box29424_0_gram17_right := by decide +kernel

private def box29424_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram17_left.bind (run row29424Orientation.signs 27 0x32707340714061742174708271408730b165708292818140873021748341734071408130708284728341874081408472873081308420))).map Grid.toRows)
private def box29424_0_gram18_run0 : Option (Grid 12) := box29424_0_gram18_run0Rows.map Grid.ofRows
private theorem box29424_0_gram18_run0_eq : (box29424_0_gram17_left.bind (run row29424Orientation.signs 27 0x32707340714061742174708271408730b165708292818140873021748341734071408130708284728341874081408472873081308420)) = box29424_0_gram18_run0 := by decide +kernel

private theorem box29424_0_gram18_run : box29424_0_gram17_left.bind (run row29424Orientation.signs 27 0x32707340714061742174708271408730b165708292818140873021748341734071408130708284728341874081408472873081308420) = box29424_0_gram18_run0 :=
  box29424_0_gram18_run0_eq

private def box29424_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram18_run0 0 0 2 4 (-121872709696530) false).map Grid.toRows)
private def box29424_0_gram18_left : Option (Grid 12) := box29424_0_gram18_leftRows.map Grid.ofRows
private theorem box29424_0_gram18_left_eq : splitChild? row29424Orientation.signs box29424_0_gram18_run0 0 0 2 4 (-121872709696530) false = box29424_0_gram18_left := by decide +kernel

private def box29424_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram18_run0 0 0 2 4 (-121872709696530) true).map Grid.toRows)
private def box29424_0_gram18_right : Option (Grid 12) := box29424_0_gram18_rightRows.map Grid.ofRows
private theorem box29424_0_gram18_right_eq : splitChild? row29424Orientation.signs box29424_0_gram18_run0 0 0 2 4 (-121872709696530) true = box29424_0_gram18_right := by decide +kernel

private def box29424_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram18_left.bind (run row29424Orientation.signs 32 0x87a575b3b753b392b762b29192818561b2618621327085a7b16575b365b3b392b192b762913265b1b2919281b7517541b32187407340b192706291329281b2616321634081402140b16565846174217460748472716276429132874032408420))).map Grid.toRows)
private def box29424_0_gram19_run0 : Option (Grid 12) := box29424_0_gram19_run0Rows.map Grid.ofRows
private theorem box29424_0_gram19_run0_eq : (box29424_0_gram18_left.bind (run row29424Orientation.signs 32 0x87a575b3b753b392b762b29192818561b2618621327085a7b16575b365b3b392b192b762913265b1b2919281b7517541b32187407340b192706291329281b2616321634081402140b16565846174217460748472716276429132874032408420)) = box29424_0_gram19_run0 := by decide +kernel

private def box29424_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram19_run0.bind (run row29424Orientation.signs 16 0x87a575b3b753b392b762b29192818561b2618621327085a7b16575b365b3b392))).map Grid.toRows)
private def box29424_0_gram19_run32 : Option (Grid 12) := box29424_0_gram19_run32Rows.map Grid.ofRows
private theorem box29424_0_gram19_run32_eq : (box29424_0_gram19_run0.bind (run row29424Orientation.signs 16 0x87a575b3b753b392b762b29192818561b2618621327085a7b16575b365b3b392)) = box29424_0_gram19_run32 := by decide +kernel

private theorem box29424_0_gram19_run : box29424_0_gram18_left.bind (run row29424Orientation.signs 48 0x87a575b3b753b392b762b29192818561b2618621327085a7b16575b365b3b392b192b762913265b1b2919281b7517541b32187407340b192706291329281b2616321634081402140b16565846174217460748472716276429132874032408420) = box29424_0_gram19_run32 :=
  run_from_eq row29424Orientation.signs 32 16 0x87a575b3b753b392b762b29192818561b2618621327085a7b16575b365b3b392b192b762913265b1b2919281b7517541b32187407340b192706291329281b2616321634081402140b16565846174217460748472716276429132874032408420 box29424_0_gram19_run0_eq (box29424_0_gram19_run32_eq)

def box29424_0_gram19 : Tree 12 := .close 48 0x87a575b3b753b392b762b29192818561b2618621327085a7b16575b365b3b392b192b762913265b1b2919281b7517541b32187407340b192706291329281b2616321634081402140b16565846174217460748472716276429132874032408420
private theorem box29424_0_gram19_checked : box29424_0_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box29424_0_gram19_run (by decide +kernel)

private def box29424_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram18_right.bind (run row29424Orientation.signs 32 0x8651862181302130832085a76174876475b365b3b763b753b3928732b261b75175418621b3216321874073403240714032106174b192706276426042913265819281b26132416021814021408420))).map Grid.toRows)
private def box29424_0_gram20_run0 : Option (Grid 12) := box29424_0_gram20_run0Rows.map Grid.ofRows
private theorem box29424_0_gram20_run0_eq : (box29424_0_gram18_right.bind (run row29424Orientation.signs 32 0x8651862181302130832085a76174876475b365b3b763b753b3928732b261b75175418621b3216321874073403240714032106174b192706276426042913265819281b26132416021814021408420)) = box29424_0_gram20_run0 := by decide +kernel

private def box29424_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram20_run0.bind (run row29424Orientation.signs 7 0x8651862181302130832085a76174))).map Grid.toRows)
private def box29424_0_gram20_run32 : Option (Grid 12) := box29424_0_gram20_run32Rows.map Grid.ofRows
private theorem box29424_0_gram20_run32_eq : (box29424_0_gram20_run0.bind (run row29424Orientation.signs 7 0x8651862181302130832085a76174)) = box29424_0_gram20_run32 := by decide +kernel

private theorem box29424_0_gram20_run : box29424_0_gram18_right.bind (run row29424Orientation.signs 39 0x8651862181302130832085a76174876475b365b3b763b753b3928732b261b75175418621b3216321874073403240714032106174b192706276426042913265819281b26132416021814021408420) = box29424_0_gram20_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0x8651862181302130832085a76174876475b365b3b763b753b3928732b261b75175418621b3216321874073403240714032106174b192706276426042913265819281b26132416021814021408420 box29424_0_gram20_run0_eq (box29424_0_gram20_run32_eq)

def box29424_0_gram20 : Tree 12 := .close 39 0x8651862181302130832085a76174876475b365b3b763b753b3928732b261b75175418621b3216321874073403240714032106174b192706276426042913265819281b26132416021814021408420
private theorem box29424_0_gram20_checked : box29424_0_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box29424_0_gram20_run (by decide +kernel)

def box29424_0_gram18 : Tree 12 := .split 27 0x32707340714061742174708271408730b165708292818140873021748341734071408130708284728341874081408472873081308420 2 4 (-121872709696530) box29424_0_gram19 box29424_0_gram20
private theorem box29424_0_gram18_checked : box29424_0_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box29424_0_gram18_run box29424_0_gram18_left_eq box29424_0_gram18_right_eq box29424_0_gram19_checked box29424_0_gram20_checked

private def box29424_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram17_right.bind (run row29424Orientation.signs 4 0x8472873081308320))).map Grid.toRows)
private def box29424_0_gram21_run0 : Option (Grid 12) := box29424_0_gram21_run0Rows.map Grid.ofRows
private theorem box29424_0_gram21_run0_eq : (box29424_0_gram17_right.bind (run row29424Orientation.signs 4 0x8472873081308320)) = box29424_0_gram21_run0 := by decide +kernel

private theorem box29424_0_gram21_run : box29424_0_gram17_right.bind (run row29424Orientation.signs 4 0x8472873081308320) = box29424_0_gram21_run0 :=
  box29424_0_gram21_run0_eq

private def box29424_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram21_run0 0 0 2 4 (-121872709696530) false).map Grid.toRows)
private def box29424_0_gram21_left : Option (Grid 12) := box29424_0_gram21_leftRows.map Grid.ofRows
private theorem box29424_0_gram21_left_eq : splitChild? row29424Orientation.signs box29424_0_gram21_run0 0 0 2 4 (-121872709696530) false = box29424_0_gram21_left := by decide +kernel

private def box29424_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram21_run0 0 0 2 4 (-121872709696530) true).map Grid.toRows)
private def box29424_0_gram21_right : Option (Grid 12) := box29424_0_gram21_rightRows.map Grid.ofRows
private theorem box29424_0_gram21_right_eq : splitChild? row29424Orientation.signs box29424_0_gram21_run0 0 0 2 4 (-121872709696530) true = box29424_0_gram21_right := by decide +kernel

private def box29424_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram21_left.bind (run row29424Orientation.signs 32 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192913265b1b2919281b261b1652174b192913265b1b2919281b261b1656174b192913265b1b2919281b26163217140b1656174b192706265b1b29121746074b1929132b2919281b261814071408130b1658472706291326581928187618341814081306174217460748472837271627642874032408420))).map Grid.toRows)
private def box29424_0_gram22_run0 : Option (Grid 12) := box29424_0_gram22_run0Rows.map Grid.ofRows
private theorem box29424_0_gram22_run0_eq : (box29424_0_gram21_left.bind (run row29424Orientation.signs 32 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192913265b1b2919281b261b1652174b192913265b1b2919281b261b1656174b192913265b1b2919281b26163217140b1656174b192706265b1b29121746074b1929132b2919281b261814071408130b1658472706291326581928187618341814081306174217460748472837271627642874032408420)) = box29424_0_gram22_run0 := by decide +kernel

private def box29424_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram22_run0.bind (run row29424Orientation.signs 32 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192913265b1b2919281b261b1652174b192913265b1b2919281b261b1656174b192913265b1b2919281b26163217140b1656174b1927062))).map Grid.toRows)
private def box29424_0_gram22_run32 : Option (Grid 12) := box29424_0_gram22_run32Rows.map Grid.ofRows
private theorem box29424_0_gram22_run32_eq : (box29424_0_gram22_run0.bind (run row29424Orientation.signs 32 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192913265b1b2919281b261b1652174b192913265b1b2919281b261b1656174b192913265b1b2919281b26163217140b1656174b1927062)) = box29424_0_gram22_run32 := by decide +kernel

private def box29424_0_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram22_run32.bind (run row29424Orientation.signs 22 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192))).map Grid.toRows)
private def box29424_0_gram22_run64 : Option (Grid 12) := box29424_0_gram22_run64Rows.map Grid.ofRows
private theorem box29424_0_gram22_run64_eq : (box29424_0_gram22_run32.bind (run row29424Orientation.signs 22 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192)) = box29424_0_gram22_run64 := by decide +kernel

private theorem box29424_0_gram22_run : box29424_0_gram21_left.bind (run row29424Orientation.signs 86 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192913265b1b2919281b261b1652174b192913265b1b2919281b261b1656174b192913265b1b2919281b26163217140b1656174b192706265b1b29121746074b1929132b2919281b261814071408130b1658472706291326581928187618341814081306174217460748472837271627642874032408420) = box29424_0_gram22_run64 :=
  run_from_eq row29424Orientation.signs 32 54 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192913265b1b2919281b261b1652174b192913265b1b2919281b261b1656174b192913265b1b2919281b26163217140b1656174b192706265b1b29121746074b1929132b2919281b261814071408130b1658472706291326581928187618341814081306174217460748472837271627642874032408420 box29424_0_gram22_run0_eq (run_from_eq row29424Orientation.signs 32 22 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192913265b1b2919281b261b1652174b192913265b1b2919281b261b1656174b192913265b1b2919281b26163217140b1656174b1927062 box29424_0_gram22_run32_eq (box29424_0_gram22_run64_eq))

private def box29424_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram22_run64 0 0 0 8 (192552741893823) false).map Grid.toRows)
private def box29424_0_gram22_left : Option (Grid 12) := box29424_0_gram22_leftRows.map Grid.ofRows
private theorem box29424_0_gram22_left_eq : splitChild? row29424Orientation.signs box29424_0_gram22_run64 0 0 0 8 (192552741893823) false = box29424_0_gram22_left := by decide +kernel

private def box29424_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_0_gram22_run64 0 0 0 8 (192552741893823) true).map Grid.toRows)
private def box29424_0_gram22_right : Option (Grid 12) := box29424_0_gram22_rightRows.map Grid.ofRows
private theorem box29424_0_gram22_right_eq : splitChild? row29424Orientation.signs box29424_0_gram22_run64 0 0 0 8 (192552741893823) true = box29424_0_gram22_right := by decide +kernel

private def box29424_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram22_left.bind (run row29424Orientation.signs 32 0xb762b291b751765175a885a787a5b16575b365b3b753b392b192b7629132b2919281876185617561b2618621632185a7b1656174217475b3b392b192b762913265b1b2919281b7517541b32187407340634071406074b19270829132b2919281b26132808340814084308130))).map Grid.toRows)
private def box29424_0_gram23_run0 : Option (Grid 12) := box29424_0_gram23_run0Rows.map Grid.ofRows
private theorem box29424_0_gram23_run0_eq : (box29424_0_gram22_left.bind (run row29424Orientation.signs 32 0xb762b291b751765175a885a787a5b16575b365b3b753b392b192b7629132b2919281876185617561b2618621632185a7b1656174217475b3b392b192b762913265b1b2919281b7517541b32187407340634071406074b19270829132b2919281b26132808340814084308130)) = box29424_0_gram23_run0 := by decide +kernel

private def box29424_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram23_run0.bind (run row29424Orientation.signs 22 0xb762b291b751765175a885a787a5b16575b365b3b753b392b192b7629132b2919281876185617561b2618621))).map Grid.toRows)
private def box29424_0_gram23_run32 : Option (Grid 12) := box29424_0_gram23_run32Rows.map Grid.ofRows
private theorem box29424_0_gram23_run32_eq : (box29424_0_gram23_run0.bind (run row29424Orientation.signs 22 0xb762b291b751765175a885a787a5b16575b365b3b753b392b192b7629132b2919281876185617561b2618621)) = box29424_0_gram23_run32 := by decide +kernel

private theorem box29424_0_gram23_run : box29424_0_gram22_left.bind (run row29424Orientation.signs 54 0xb762b291b751765175a885a787a5b16575b365b3b753b392b192b7629132b2919281876185617561b2618621632185a7b1656174217475b3b392b192b762913265b1b2919281b7517541b32187407340634071406074b19270829132b2919281b26132808340814084308130) = box29424_0_gram23_run32 :=
  run_from_eq row29424Orientation.signs 32 22 0xb762b291b751765175a885a787a5b16575b365b3b753b392b192b7629132b2919281876185617561b2618621632185a7b1656174217475b3b392b192b762913265b1b2919281b7517541b32187407340634071406074b19270829132b2919281b26132808340814084308130 box29424_0_gram23_run0_eq (box29424_0_gram23_run32_eq)

def box29424_0_gram23 : Tree 12 := .close 54 0xb762b291b751765175a885a787a5b16575b365b3b753b392b192b7629132b2919281876185617561b2618621632185a7b1656174217475b3b392b192b762913265b1b2919281b7517541b32187407340634071406074b19270829132b2919281b26132808340814084308130
private theorem box29424_0_gram23_checked : box29424_0_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box29424_0_gram23_run (by decide +kernel)

private def box29424_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram22_right.bind (run row29424Orientation.signs 32 0x408787b6b786b87687a575b3b753b392b762b291856165b875a885a7b16575b365b3b392b1927092b762b891b2919281b8618561b261b751b16565b37563b392b192913265b1b2919281b261b3219740634094303298b16560849043b192978290828742913265b1b291948192818621328083408140843081308420))).map Grid.toRows)
private def box29424_0_gram24_run0 : Option (Grid 12) := box29424_0_gram24_run0Rows.map Grid.ofRows
private theorem box29424_0_gram24_run0_eq : (box29424_0_gram22_right.bind (run row29424Orientation.signs 32 0x408787b6b786b87687a575b3b753b392b762b291856165b875a885a7b16575b365b3b392b1927092b762b891b2919281b8618561b261b751b16565b37563b392b192913265b1b2919281b261b3219740634094303298b16560849043b192978290828742913265b1b291948192818621328083408140843081308420)) = box29424_0_gram24_run0 := by decide +kernel

private def box29424_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram24_run0.bind (run row29424Orientation.signs 30 0x408787b6b786b87687a575b3b753b392b762b291856165b875a885a7b16575b365b3b392b1927092b762b891b2919281b8618561b261b751b16565b3))).map Grid.toRows)
private def box29424_0_gram24_run32 : Option (Grid 12) := box29424_0_gram24_run32Rows.map Grid.ofRows
private theorem box29424_0_gram24_run32_eq : (box29424_0_gram24_run0.bind (run row29424Orientation.signs 30 0x408787b6b786b87687a575b3b753b392b762b291856165b875a885a7b16575b365b3b392b1927092b762b891b2919281b8618561b261b751b16565b3)) = box29424_0_gram24_run32 := by decide +kernel

private theorem box29424_0_gram24_run : box29424_0_gram22_right.bind (run row29424Orientation.signs 62 0x408787b6b786b87687a575b3b753b392b762b291856165b875a885a7b16575b365b3b392b1927092b762b891b2919281b8618561b261b751b16565b37563b392b192913265b1b2919281b261b3219740634094303298b16560849043b192978290828742913265b1b291948192818621328083408140843081308420) = box29424_0_gram24_run32 :=
  run_from_eq row29424Orientation.signs 32 30 0x408787b6b786b87687a575b3b753b392b762b291856165b875a885a7b16575b365b3b392b1927092b762b891b2919281b8618561b261b751b16565b37563b392b192913265b1b2919281b261b3219740634094303298b16560849043b192978290828742913265b1b291948192818621328083408140843081308420 box29424_0_gram24_run0_eq (box29424_0_gram24_run32_eq)

def box29424_0_gram24 : Tree 12 := .close 62 0x408787b6b786b87687a575b3b753b392b762b291856165b875a885a7b16575b365b3b392b1927092b762b891b2919281b8618561b261b751b16565b37563b392b192913265b1b2919281b261b3219740634094303298b16560849043b192978290828742913265b1b291948192818621328083408140843081308420
private theorem box29424_0_gram24_checked : box29424_0_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box29424_0_gram24_run (by decide +kernel)

def box29424_0_gram22 : Tree 12 := .split 86 0xb165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b19265b1b291b261b165b192913265b1b2919281b261b1652174b192913265b1b2919281b261b1656174b192913265b1b2919281b26163217140b1656174b192706265b1b29121746074b1929132b2919281b261814071408130b1658472706291326581928187618341814081306174217460748472837271627642874032408420 0 8 (192552741893823) box29424_0_gram23 box29424_0_gram24
private theorem box29424_0_gram22_checked : box29424_0_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box29424_0_gram22_run box29424_0_gram22_left_eq box29424_0_gram22_right_eq box29424_0_gram23_checked box29424_0_gram24_checked

private def box29424_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram21_right.bind (run row29424Orientation.signs 8 0x84308420804383418431832181408420))).map Grid.toRows)
private def box29424_0_gram25_run0 : Option (Grid 12) := box29424_0_gram25_run0Rows.map Grid.ofRows
private theorem box29424_0_gram25_run0_eq : (box29424_0_gram21_right.bind (run row29424Orientation.signs 8 0x84308420804383418431832181408420)) = box29424_0_gram25_run0 := by decide +kernel

private theorem box29424_0_gram25_run : box29424_0_gram21_right.bind (run row29424Orientation.signs 8 0x84308420804383418431832181408420) = box29424_0_gram25_run0 :=
  box29424_0_gram25_run0_eq

def box29424_0_gram25 : Tree 12 := .close 8 0x84308420804383418431832181408420
private theorem box29424_0_gram25_checked : box29424_0_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box29424_0_gram25_run (by decide +kernel)

def box29424_0_gram21 : Tree 12 := .split 4 0x8472873081308320 2 4 (-121872709696530) box29424_0_gram22 box29424_0_gram25
private theorem box29424_0_gram21_checked : box29424_0_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_0_gram21_run box29424_0_gram21_left_eq box29424_0_gram21_right_eq box29424_0_gram22_checked box29424_0_gram25_checked

def box29424_0_gram17 : Tree 12 := .split 2 0x21747642 0 8 (180948164742201) box29424_0_gram18 box29424_0_gram21
private theorem box29424_0_gram17_checked : box29424_0_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box29424_0_gram17_run box29424_0_gram17_left_eq box29424_0_gram17_right_eq box29424_0_gram18_checked box29424_0_gram21_checked

def box29424_0_gram15 : Tree 12 := .split 1 0x8320 2 4 (-142550317843509) box29424_0_gram16 box29424_0_gram17
private theorem box29424_0_gram15_checked : box29424_0_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box29424_0_gram15_run box29424_0_gram15_left_eq box29424_0_gram15_right_eq box29424_0_gram16_checked box29424_0_gram17_checked

def box29424_0_gram7 : Tree 12 := .split 1 0x3240 0 8 (157739010438956) box29424_0_gram8 box29424_0_gram15
private theorem box29424_0_gram7_checked : box29424_0_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box29424_0_gram7_run box29424_0_gram7_left_eq box29424_0_gram7_right_eq box29424_0_gram8_checked box29424_0_gram15_checked

private def box29424_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_0_gram6_right.bind (run row29424Orientation.signs 13 0x3210324021404230321032412140217071407062603160747642))).map Grid.toRows)
private def box29424_0_gram26_run0 : Option (Grid 12) := box29424_0_gram26_run0Rows.map Grid.ofRows
private theorem box29424_0_gram26_run0_eq : (box29424_0_gram6_right.bind (run row29424Orientation.signs 13 0x3210324021404230321032412140217071407062603160747642)) = box29424_0_gram26_run0 := by decide +kernel

private theorem box29424_0_gram26_run : box29424_0_gram6_right.bind (run row29424Orientation.signs 13 0x3210324021404230321032412140217071407062603160747642) = box29424_0_gram26_run0 :=
  box29424_0_gram26_run0_eq

def box29424_0_gram26 : Tree 12 := .close 13 0x3210324021404230321032412140217071407062603160747642
private theorem box29424_0_gram26_checked : box29424_0_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_0_gram26_run (by decide +kernel)

def box29424_0_gram6 : Tree 12 := .split 0 0x0 2 4 (-101195101549551) box29424_0_gram7 box29424_0_gram26
theorem box29424_0_gram6_checked : box29424_0_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_0_gram6_run box29424_0_gram6_left_eq box29424_0_gram6_right_eq box29424_0_gram7_checked box29424_0_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
