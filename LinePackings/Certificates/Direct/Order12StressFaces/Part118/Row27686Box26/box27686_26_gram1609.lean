module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1601_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_26_gram1609_run0 : Option (Grid 12) := box27686_26_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1609_run0_eq : (box27686_26_gram1601_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_26_gram1609_run0 := by decide +kernel

private theorem box27686_26_gram1609_run : box27686_26_gram1601_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_26_gram1609_run0 :=
  box27686_26_gram1609_run0_eq

private def box27686_26_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1609_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram1609_left : Option (Grid 12) := box27686_26_gram1609_leftRows.map Grid.ofRows
private theorem box27686_26_gram1609_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1609_run0 0 0 3 7 (108545294314623) false = box27686_26_gram1609_left := by decide +kernel

private def box27686_26_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1609_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram1609_right : Option (Grid 12) := box27686_26_gram1609_rightRows.map Grid.ofRows
private theorem box27686_26_gram1609_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1609_run0 0 0 3 7 (108545294314623) true = box27686_26_gram1609_right := by decide +kernel

private def box27686_26_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1609_left.bind (run row27686Orientation.signs 10 0x7653637221737653637232705073607253717031))).map Grid.toRows)
private def box27686_26_gram1610_run0 : Option (Grid 12) := box27686_26_gram1610_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1610_run0_eq : (box27686_26_gram1609_left.bind (run row27686Orientation.signs 10 0x7653637221737653637232705073607253717031)) = box27686_26_gram1610_run0 := by decide +kernel

private theorem box27686_26_gram1610_run : box27686_26_gram1609_left.bind (run row27686Orientation.signs 10 0x7653637221737653637232705073607253717031) = box27686_26_gram1610_run0 :=
  box27686_26_gram1610_run0_eq

private def box27686_26_gram1610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1610_run0 0 0 1 10 (89933002526626) false).map Grid.toRows)
private def box27686_26_gram1610_left : Option (Grid 12) := box27686_26_gram1610_leftRows.map Grid.ofRows
private theorem box27686_26_gram1610_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1610_run0 0 0 1 10 (89933002526626) false = box27686_26_gram1610_left := by decide +kernel

private def box27686_26_gram1610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1610_run0 0 0 1 10 (89933002526626) true).map Grid.toRows)
private def box27686_26_gram1610_right : Option (Grid 12) := box27686_26_gram1610_rightRows.map Grid.ofRows
private theorem box27686_26_gram1610_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1610_run0 0 0 1 10 (89933002526626) true = box27686_26_gram1610_right := by decide +kernel

private def box27686_26_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1610_left.bind (run row27686Orientation.signs 11 0x765363707653405163705273765354715371637275a1))).map Grid.toRows)
private def box27686_26_gram1611_run0 : Option (Grid 12) := box27686_26_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1611_run0_eq : (box27686_26_gram1610_left.bind (run row27686Orientation.signs 11 0x765363707653405163705273765354715371637275a1)) = box27686_26_gram1611_run0 := by decide +kernel

private theorem box27686_26_gram1611_run : box27686_26_gram1610_left.bind (run row27686Orientation.signs 11 0x765363707653405163705273765354715371637275a1) = box27686_26_gram1611_run0 :=
  box27686_26_gram1611_run0_eq

private def box27686_26_gram1611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1611_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram1611_left : Option (Grid 12) := box27686_26_gram1611_leftRows.map Grid.ofRows
private theorem box27686_26_gram1611_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1611_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram1611_left := by decide +kernel

private def box27686_26_gram1611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1611_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram1611_right : Option (Grid 12) := box27686_26_gram1611_rightRows.map Grid.ofRows
private theorem box27686_26_gram1611_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1611_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram1611_right := by decide +kernel

private def box27686_26_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1611_left.bind (run row27686Orientation.signs 32 0x6180816086b996b8967586756175608484939783867385738173807397536453984387a16471637153714371405195418541762184a021a0983043a761a561758173a0738073a65391436472a0726072635287a175a154a142a1a471a37153714371a271327170316370))).map Grid.toRows)
private def box27686_26_gram1612_run0 : Option (Grid 12) := box27686_26_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1612_run0_eq : (box27686_26_gram1611_left.bind (run row27686Orientation.signs 32 0x6180816086b996b8967586756175608484939783867385738173807397536453984387a16471637153714371405195418541762184a021a0983043a761a561758173a0738073a65391436472a0726072635287a175a154a142a1a471a37153714371a271327170316370)) = box27686_26_gram1612_run0 := by decide +kernel

private def box27686_26_gram1612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1612_run0.bind (run row27686Orientation.signs 21 0x6180816086b996b8967586756175608484939783867385738173807397536453984387a1647163715371))).map Grid.toRows)
private def box27686_26_gram1612_run32 : Option (Grid 12) := box27686_26_gram1612_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1612_run32_eq : (box27686_26_gram1612_run0.bind (run row27686Orientation.signs 21 0x6180816086b996b8967586756175608484939783867385738173807397536453984387a1647163715371)) = box27686_26_gram1612_run32 := by decide +kernel

private theorem box27686_26_gram1612_run : box27686_26_gram1611_left.bind (run row27686Orientation.signs 53 0x6180816086b996b8967586756175608484939783867385738173807397536453984387a16471637153714371405195418541762184a021a0983043a761a561758173a0738073a65391436472a0726072635287a175a154a142a1a471a37153714371a271327170316370) = box27686_26_gram1612_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x6180816086b996b8967586756175608484939783867385738173807397536453984387a16471637153714371405195418541762184a021a0983043a761a561758173a0738073a65391436472a0726072635287a175a154a142a1a471a37153714371a271327170316370 box27686_26_gram1612_run0_eq (box27686_26_gram1612_run32_eq)

def box27686_26_gram1612 : Tree 12 := .close 53 0x6180816086b996b8967586756175608484939783867385738173807397536453984387a16471637153714371405195418541762184a021a0983043a761a561758173a0738073a65391436472a0726072635287a175a154a142a1a471a37153714371a271327170316370
private theorem box27686_26_gram1612_checked : box27686_26_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1611_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1612_run (by decide +kernel)

private def box27686_26_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1611_right.bind (run row27686Orientation.signs 32 0x98b686a5a6759675857387a1a6719571762121a0983096b886756175978386738573817380737632637032709830607587a3a07380735073765391439043a072607287a175a1a371637153714371a2717031))).map Grid.toRows)
private def box27686_26_gram1613_run0 : Option (Grid 12) := box27686_26_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1613_run0_eq : (box27686_26_gram1611_right.bind (run row27686Orientation.signs 32 0x98b686a5a6759675857387a1a6719571762121a0983096b886756175978386738573817380737632637032709830607587a3a07380735073765391439043a072607287a175a1a371637153714371a2717031)) = box27686_26_gram1613_run0 := by decide +kernel

private def box27686_26_gram1613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1613_run0.bind (run row27686Orientation.signs 9 0x98b686a5a6759675857387a1a67195717621))).map Grid.toRows)
private def box27686_26_gram1613_run32 : Option (Grid 12) := box27686_26_gram1613_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1613_run32_eq : (box27686_26_gram1613_run0.bind (run row27686Orientation.signs 9 0x98b686a5a6759675857387a1a67195717621)) = box27686_26_gram1613_run32 := by decide +kernel

private theorem box27686_26_gram1613_run : box27686_26_gram1611_right.bind (run row27686Orientation.signs 41 0x98b686a5a6759675857387a1a6719571762121a0983096b886756175978386738573817380737632637032709830607587a3a07380735073765391439043a072607287a175a1a371637153714371a2717031) = box27686_26_gram1613_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b686a5a6759675857387a1a6719571762121a0983096b886756175978386738573817380737632637032709830607587a3a07380735073765391439043a072607287a175a1a371637153714371a2717031 box27686_26_gram1613_run0_eq (box27686_26_gram1613_run32_eq)

def box27686_26_gram1613 : Tree 12 := .close 41 0x98b686a5a6759675857387a1a6719571762121a0983096b886756175978386738573817380737632637032709830607587a3a07380735073765391439043a072607287a175a1a371637153714371a2717031
private theorem box27686_26_gram1613_checked : box27686_26_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1611_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1613_run (by decide +kernel)

def box27686_26_gram1611 : Tree 12 := .split 11 0x765363707653405163705273765354715371637275a1 1 7 (-33314313670592) box27686_26_gram1612 box27686_26_gram1613
private theorem box27686_26_gram1611_checked : box27686_26_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1610_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1611_run box27686_26_gram1611_left_eq box27686_26_gram1611_right_eq box27686_26_gram1612_checked box27686_26_gram1613_checked

private def box27686_26_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1610_right.bind (run row27686Orientation.signs 9 0x7653405150316370765354715371637275a1))).map Grid.toRows)
private def box27686_26_gram1614_run0 : Option (Grid 12) := box27686_26_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1614_run0_eq : (box27686_26_gram1610_right.bind (run row27686Orientation.signs 9 0x7653405150316370765354715371637275a1)) = box27686_26_gram1614_run0 := by decide +kernel

private theorem box27686_26_gram1614_run : box27686_26_gram1610_right.bind (run row27686Orientation.signs 9 0x7653405150316370765354715371637275a1) = box27686_26_gram1614_run0 :=
  box27686_26_gram1614_run0_eq

private def box27686_26_gram1614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1614_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram1614_left : Option (Grid 12) := box27686_26_gram1614_leftRows.map Grid.ofRows
private theorem box27686_26_gram1614_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1614_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram1614_left := by decide +kernel

private def box27686_26_gram1614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1614_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram1614_right : Option (Grid 12) := box27686_26_gram1614_rightRows.map Grid.ofRows
private theorem box27686_26_gram1614_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1614_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram1614_right := by decide +kernel

private def box27686_26_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1614_left.bind (run row27686Orientation.signs 32 0x64a06490a680968064809840864086b960a996b864a596758675647597838673857380739753a653984390436352763252a154716371537143715271405195418541503184a021a0849063703270a940983043a732a7a6756175607587a38173a0738073507376539143a072607287a175a184a154a1a4715471a37153714371a27170316370))).map Grid.toRows)
private def box27686_26_gram1615_run0 : Option (Grid 12) := box27686_26_gram1615_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1615_run0_eq : (box27686_26_gram1614_left.bind (run row27686Orientation.signs 32 0x64a06490a680968064809840864086b960a996b864a596758675647597838673857380739753a653984390436352763252a154716371537143715271405195418541503184a021a0849063703270a940983043a732a7a6756175607587a38173a0738073507376539143a072607287a175a184a154a1a4715471a37153714371a27170316370)) = box27686_26_gram1615_run0 := by decide +kernel

private def box27686_26_gram1615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1615_run0.bind (run row27686Orientation.signs 32 0x64a06490a680968064809840864086b960a996b864a596758675647597838673857380739753a653984390436352763252a154716371537143715271405195418541503184a0))).map Grid.toRows)
private def box27686_26_gram1615_run32 : Option (Grid 12) := box27686_26_gram1615_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1615_run32_eq : (box27686_26_gram1615_run0.bind (run row27686Orientation.signs 32 0x64a06490a680968064809840864086b960a996b864a596758675647597838673857380739753a653984390436352763252a154716371537143715271405195418541503184a0)) = box27686_26_gram1615_run32 := by decide +kernel

private def box27686_26_gram1615_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1615_run32.bind (run row27686Orientation.signs 3 0x64a06490a680))).map Grid.toRows)
private def box27686_26_gram1615_run64 : Option (Grid 12) := box27686_26_gram1615_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1615_run64_eq : (box27686_26_gram1615_run32.bind (run row27686Orientation.signs 3 0x64a06490a680)) = box27686_26_gram1615_run64 := by decide +kernel

private theorem box27686_26_gram1615_run : box27686_26_gram1614_left.bind (run row27686Orientation.signs 67 0x64a06490a680968064809840864086b960a996b864a596758675647597838673857380739753a653984390436352763252a154716371537143715271405195418541503184a021a0849063703270a940983043a732a7a6756175607587a38173a0738073507376539143a072607287a175a184a154a1a4715471a37153714371a27170316370) = box27686_26_gram1615_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x64a06490a680968064809840864086b960a996b864a596758675647597838673857380739753a653984390436352763252a154716371537143715271405195418541503184a021a0849063703270a940983043a732a7a6756175607587a38173a0738073507376539143a072607287a175a184a154a1a4715471a37153714371a27170316370 box27686_26_gram1615_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x64a06490a680968064809840864086b960a996b864a596758675647597838673857380739753a653984390436352763252a154716371537143715271405195418541503184a0 box27686_26_gram1615_run32_eq (box27686_26_gram1615_run64_eq))

def box27686_26_gram1615 : Tree 12 := .close 67 0x64a06490a680968064809840864086b960a996b864a596758675647597838673857380739753a653984390436352763252a154716371537143715271405195418541503184a021a0849063703270a940983043a732a7a6756175607587a38173a0738073507376539143a072607287a175a184a154a1a4715471a37153714371a27170316370
private theorem box27686_26_gram1615_checked : box27686_26_gram1615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1614_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1615_run (by decide +kernel)

private def box27686_26_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1614_right.bind (run row27686Orientation.signs 32 0x98b6967586719571762121a0983096b88675617597838673857380737632637132706340983032a764a5a675617587a3a0738073a65364539143607287a175a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_26_gram1616_run0 : Option (Grid 12) := box27686_26_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1616_run0_eq : (box27686_26_gram1614_right.bind (run row27686Orientation.signs 32 0x98b6967586719571762121a0983096b88675617597838673857380737632637132706340983032a764a5a675617587a3a0738073a65364539143607287a175a1a4715471a371637153714371a2717031)) = box27686_26_gram1616_run0 := by decide +kernel

private def box27686_26_gram1616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1616_run0.bind (run row27686Orientation.signs 8 0x98b6967586719571762121a0983096b8))).map Grid.toRows)
private def box27686_26_gram1616_run32 : Option (Grid 12) := box27686_26_gram1616_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1616_run32_eq : (box27686_26_gram1616_run0.bind (run row27686Orientation.signs 8 0x98b6967586719571762121a0983096b8)) = box27686_26_gram1616_run32 := by decide +kernel

private theorem box27686_26_gram1616_run : box27686_26_gram1614_right.bind (run row27686Orientation.signs 40 0x98b6967586719571762121a0983096b88675617597838673857380737632637132706340983032a764a5a675617587a3a0738073a65364539143607287a175a1a4715471a371637153714371a2717031) = box27686_26_gram1616_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6967586719571762121a0983096b88675617597838673857380737632637132706340983032a764a5a675617587a3a0738073a65364539143607287a175a1a4715471a371637153714371a2717031 box27686_26_gram1616_run0_eq (box27686_26_gram1616_run32_eq)

def box27686_26_gram1616 : Tree 12 := .close 40 0x98b6967586719571762121a0983096b88675617597838673857380737632637132706340983032a764a5a675617587a3a0738073a65364539143607287a175a1a4715471a371637153714371a2717031
private theorem box27686_26_gram1616_checked : box27686_26_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1614_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1616_run (by decide +kernel)

def box27686_26_gram1614 : Tree 12 := .split 9 0x7653405150316370765354715371637275a1 1 7 (-33314313670592) box27686_26_gram1615 box27686_26_gram1616
private theorem box27686_26_gram1614_checked : box27686_26_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1610_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1614_run box27686_26_gram1614_left_eq box27686_26_gram1614_right_eq box27686_26_gram1615_checked box27686_26_gram1616_checked

def box27686_26_gram1610 : Tree 12 := .split 10 0x7653637221737653637232705073607253717031 1 10 (89933002526626) box27686_26_gram1611 box27686_26_gram1614
private theorem box27686_26_gram1610_checked : box27686_26_gram1610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1609_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1610_run box27686_26_gram1610_left_eq box27686_26_gram1610_right_eq box27686_26_gram1611_checked box27686_26_gram1614_checked

private def box27686_26_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1609_right.bind (run row27686Orientation.signs 9 0x32702173507376536372a072607270313270))).map Grid.toRows)
private def box27686_26_gram1617_run0 : Option (Grid 12) := box27686_26_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1617_run0_eq : (box27686_26_gram1609_right.bind (run row27686Orientation.signs 9 0x32702173507376536372a072607270313270)) = box27686_26_gram1617_run0 := by decide +kernel

private theorem box27686_26_gram1617_run : box27686_26_gram1609_right.bind (run row27686Orientation.signs 9 0x32702173507376536372a072607270313270) = box27686_26_gram1617_run0 :=
  box27686_26_gram1617_run0_eq

private def box27686_26_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1617_run0 0 0 1 10 (89933002526626) false).map Grid.toRows)
private def box27686_26_gram1617_left : Option (Grid 12) := box27686_26_gram1617_leftRows.map Grid.ofRows
private theorem box27686_26_gram1617_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1617_run0 0 0 1 10 (89933002526626) false = box27686_26_gram1617_left := by decide +kernel

private def box27686_26_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1617_run0 0 0 1 10 (89933002526626) true).map Grid.toRows)
private def box27686_26_gram1617_right : Option (Grid 12) := box27686_26_gram1617_rightRows.map Grid.ofRows
private theorem box27686_26_gram1617_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1617_run0 0 0 1 10 (89933002526626) true = box27686_26_gram1617_right := by decide +kernel

private def box27686_26_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1617_left.bind (run row27686Orientation.signs 28 0x765352a1602121a0637061757653637098306120765363725371a271405121a08173a07380737653637287a175a154a150a1a471a371a271))).map Grid.toRows)
private def box27686_26_gram1618_run0 : Option (Grid 12) := box27686_26_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1618_run0_eq : (box27686_26_gram1617_left.bind (run row27686Orientation.signs 28 0x765352a1602121a0637061757653637098306120765363725371a271405121a08173a07380737653637287a175a154a150a1a471a371a271)) = box27686_26_gram1618_run0 := by decide +kernel

private theorem box27686_26_gram1618_run : box27686_26_gram1617_left.bind (run row27686Orientation.signs 28 0x765352a1602121a0637061757653637098306120765363725371a271405121a08173a07380737653637287a175a154a150a1a471a371a271) = box27686_26_gram1618_run0 :=
  box27686_26_gram1618_run0_eq

private def box27686_26_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1618_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram1618_left : Option (Grid 12) := box27686_26_gram1618_leftRows.map Grid.ofRows
private theorem box27686_26_gram1618_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1618_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram1618_left := by decide +kernel

private def box27686_26_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1618_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram1618_right : Option (Grid 12) := box27686_26_gram1618_rightRows.map Grid.ofRows
private theorem box27686_26_gram1618_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1618_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram1618_right := by decide +kernel

private def box27686_26_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1618_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386739753984387a185a195418541762184a021a043a761a561758173a0738073a6539143a072635287a175a154a1a4715471a371637153714371a2715271327170316370))).map Grid.toRows)
private def box27686_26_gram1619_run0 : Option (Grid 12) := box27686_26_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1619_run0_eq : (box27686_26_gram1618_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386739753984387a185a195418541762184a021a043a761a561758173a0738073a6539143a072635287a175a154a1a4715471a371637153714371a2715271327170316370)) = box27686_26_gram1619_run0 := by decide +kernel

private def box27686_26_gram1619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1619_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978386739753))).map Grid.toRows)
private def box27686_26_gram1619_run32 : Option (Grid 12) := box27686_26_gram1619_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1619_run32_eq : (box27686_26_gram1619_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978386739753)) = box27686_26_gram1619_run32 := by decide +kernel

private theorem box27686_26_gram1619_run : box27686_26_gram1618_left.bind (run row27686Orientation.signs 40 0x86b996b898b696758675978386739753984387a185a195418541762184a021a043a761a561758173a0738073a6539143a072635287a175a154a1a4715471a371637153714371a2715271327170316370) = box27686_26_gram1619_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696758675978386739753984387a185a195418541762184a021a043a761a561758173a0738073a6539143a072635287a175a154a1a4715471a371637153714371a2715271327170316370 box27686_26_gram1619_run0_eq (box27686_26_gram1619_run32_eq)

def box27686_26_gram1619 : Tree 12 := .close 40 0x86b996b898b696758675978386739753984387a185a195418541762184a021a043a761a561758173a0738073a6539143a072635287a175a154a1a4715471a371637153714371a2715271327170316370
private theorem box27686_26_gram1619_checked : box27686_26_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1618_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1619_run (by decide +kernel)

private def box27686_26_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1618_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967586756175978386738573763295716371537163703270983032a761756075817380735073765391439043607287a175a1a3715371437197317031))).map Grid.toRows)
private def box27686_26_gram1620_run0 : Option (Grid 12) := box27686_26_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1620_run0_eq : (box27686_26_gram1618_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967586756175978386738573763295716371537163703270983032a761756075817380735073765391439043607287a175a1a3715371437197317031)) = box27686_26_gram1620_run0 := by decide +kernel

private def box27686_26_gram1620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1620_run0.bind (run row27686Orientation.signs 3 0x706276816081))).map Grid.toRows)
private def box27686_26_gram1620_run32 : Option (Grid 12) := box27686_26_gram1620_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1620_run32_eq : (box27686_26_gram1620_run0.bind (run row27686Orientation.signs 3 0x706276816081)) = box27686_26_gram1620_run32 := by decide +kernel

private theorem box27686_26_gram1620_run : box27686_26_gram1618_right.bind (run row27686Orientation.signs 35 0x70627681608186b996b8967586756175978386738573763295716371537163703270983032a761756075817380735073765391439043607287a175a1a3715371437197317031) = box27686_26_gram1620_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x70627681608186b996b8967586756175978386738573763295716371537163703270983032a761756075817380735073765391439043607287a175a1a3715371437197317031 box27686_26_gram1620_run0_eq (box27686_26_gram1620_run32_eq)

def box27686_26_gram1620 : Tree 12 := .close 35 0x70627681608186b996b8967586756175978386738573763295716371537163703270983032a761756075817380735073765391439043607287a175a1a3715371437197317031
private theorem box27686_26_gram1620_checked : box27686_26_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1618_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1620_run (by decide +kernel)

def box27686_26_gram1618 : Tree 12 := .split 28 0x765352a1602121a0637061757653637098306120765363725371a271405121a08173a07380737653637287a175a154a150a1a471a371a271 1 7 (-33314313670592) box27686_26_gram1619 box27686_26_gram1620
private theorem box27686_26_gram1618_checked : box27686_26_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1617_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1618_run box27686_26_gram1618_left_eq box27686_26_gram1618_right_eq box27686_26_gram1619_checked box27686_26_gram1620_checked

private def box27686_26_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1617_right.bind (run row27686Orientation.signs 25 0x21a0439076539043637252a1a271405150317653537121a0983043a732a78173a0738073637287a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_26_gram1621_run0 : Option (Grid 12) := box27686_26_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1621_run0_eq : (box27686_26_gram1617_right.bind (run row27686Orientation.signs 25 0x21a0439076539043637252a1a271405150317653537121a0983043a732a78173a0738073637287a175a154a1a471a371a271)) = box27686_26_gram1621_run0 := by decide +kernel

private theorem box27686_26_gram1621_run : box27686_26_gram1617_right.bind (run row27686Orientation.signs 25 0x21a0439076539043637252a1a271405150317653537121a0983043a732a78173a0738073637287a175a154a1a471a371a271) = box27686_26_gram1621_run0 :=
  box27686_26_gram1621_run0_eq

private def box27686_26_gram1621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1621_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram1621_left : Option (Grid 12) := box27686_26_gram1621_leftRows.map Grid.ofRows
private theorem box27686_26_gram1621_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1621_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram1621_left := by decide +kernel

private def box27686_26_gram1621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1621_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram1621_right : Option (Grid 12) := box27686_26_gram1621_rightRows.map Grid.ofRows
private theorem box27686_26_gram1621_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1621_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram1621_right := by decide +kernel

private def box27686_26_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1621_left.bind (run row27686Orientation.signs 32 0x6490968064809840864086b960a996b8967597838673975398436472635252a142a1647163715371527195414031762184a021a084903270a94043a732a7a6756175a07380737653914390436072615287a175a184a154a1a4715471a3714371a27152717031))).map Grid.toRows)
private def box27686_26_gram1622_run0 : Option (Grid 12) := box27686_26_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1622_run0_eq : (box27686_26_gram1621_left.bind (run row27686Orientation.signs 32 0x6490968064809840864086b960a996b8967597838673975398436472635252a142a1647163715371527195414031762184a021a084903270a94043a732a7a6756175a07380737653914390436072615287a175a184a154a1a4715471a3714371a27152717031)) = box27686_26_gram1622_run0 := by decide +kernel

private def box27686_26_gram1622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1622_run0.bind (run row27686Orientation.signs 19 0x6490968064809840864086b960a996b8967597838673975398436472635252a142a164716371))).map Grid.toRows)
private def box27686_26_gram1622_run32 : Option (Grid 12) := box27686_26_gram1622_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1622_run32_eq : (box27686_26_gram1622_run0.bind (run row27686Orientation.signs 19 0x6490968064809840864086b960a996b8967597838673975398436472635252a142a164716371)) = box27686_26_gram1622_run32 := by decide +kernel

private theorem box27686_26_gram1622_run : box27686_26_gram1621_left.bind (run row27686Orientation.signs 51 0x6490968064809840864086b960a996b8967597838673975398436472635252a142a1647163715371527195414031762184a021a084903270a94043a732a7a6756175a07380737653914390436072615287a175a184a154a1a4715471a3714371a27152717031) = box27686_26_gram1622_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x6490968064809840864086b960a996b8967597838673975398436472635252a142a1647163715371527195414031762184a021a084903270a94043a732a7a6756175a07380737653914390436072615287a175a184a154a1a4715471a3714371a27152717031 box27686_26_gram1622_run0_eq (box27686_26_gram1622_run32_eq)

def box27686_26_gram1622 : Tree 12 := .close 51 0x6490968064809840864086b960a996b8967597838673975398436472635252a142a1647163715371527195414031762184a021a084903270a94043a732a7a6756175a07380737653914390436072615287a175a184a154a1a4715471a3714371a27152717031
private theorem box27686_26_gram1622_checked : box27686_26_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1621_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1622_run (by decide +kernel)

private def box27686_26_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1621_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617586738573817397537632957163715371974163703270983032a76175607587a3978380737653914390436372607287a175a1a371537143717031))).map Grid.toRows)
private def box27686_26_gram1623_run0 : Option (Grid 12) := box27686_26_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1623_run0_eq : (box27686_26_gram1621_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617586738573817397537632957163715371974163703270983032a76175607587a3978380737653914390436372607287a175a1a371537143717031)) = box27686_26_gram1623_run0 := by decide +kernel

private def box27686_26_gram1623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1623_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8))).map Grid.toRows)
private def box27686_26_gram1623_run32 : Option (Grid 12) := box27686_26_gram1623_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1623_run32_eq : (box27686_26_gram1623_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8)) = box27686_26_gram1623_run32 := by decide +kernel

private theorem box27686_26_gram1623_run : box27686_26_gram1621_right.bind (run row27686Orientation.signs 37 0x70627681608186b996b896758675617586738573817397537632957163715371974163703270983032a76175607587a3978380737653914390436372607287a175a1a371537143717031) = box27686_26_gram1623_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x70627681608186b996b896758675617586738573817397537632957163715371974163703270983032a76175607587a3978380737653914390436372607287a175a1a371537143717031 box27686_26_gram1623_run0_eq (box27686_26_gram1623_run32_eq)

def box27686_26_gram1623 : Tree 12 := .close 37 0x70627681608186b996b896758675617586738573817397537632957163715371974163703270983032a76175607587a3978380737653914390436372607287a175a1a371537143717031
private theorem box27686_26_gram1623_checked : box27686_26_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1621_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1623_run (by decide +kernel)

def box27686_26_gram1621 : Tree 12 := .split 25 0x21a0439076539043637252a1a271405150317653537121a0983043a732a78173a0738073637287a175a154a1a471a371a271 1 7 (-33314313670592) box27686_26_gram1622 box27686_26_gram1623
private theorem box27686_26_gram1621_checked : box27686_26_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1617_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1621_run box27686_26_gram1621_left_eq box27686_26_gram1621_right_eq box27686_26_gram1622_checked box27686_26_gram1623_checked

def box27686_26_gram1617 : Tree 12 := .split 9 0x32702173507376536372a072607270313270 1 10 (89933002526626) box27686_26_gram1618 box27686_26_gram1621
private theorem box27686_26_gram1617_checked : box27686_26_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1609_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1617_run box27686_26_gram1617_left_eq box27686_26_gram1617_right_eq box27686_26_gram1618_checked box27686_26_gram1621_checked

def box27686_26_gram1609 : Tree 12 := .split 2 0x75a17031 3 7 (108545294314623) box27686_26_gram1610 box27686_26_gram1617
theorem box27686_26_gram1609_checked : box27686_26_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1601_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1609_run box27686_26_gram1609_left_eq box27686_26_gram1609_right_eq box27686_26_gram1610_checked box27686_26_gram1617_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
