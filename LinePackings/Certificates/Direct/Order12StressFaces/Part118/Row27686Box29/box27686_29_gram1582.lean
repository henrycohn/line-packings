module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1581_left.bind (run row27686Orientation.signs 2 0x708387a1))).map Grid.toRows)
private def box27686_29_gram1582_run0 : Option (Grid 12) := box27686_29_gram1582_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1582_run0_eq : (box27686_29_gram1581_left.bind (run row27686Orientation.signs 2 0x708387a1)) = box27686_29_gram1582_run0 := by decide +kernel

private theorem box27686_29_gram1582_run : box27686_29_gram1581_left.bind (run row27686Orientation.signs 2 0x708387a1) = box27686_29_gram1582_run0 :=
  box27686_29_gram1582_run0_eq

private def box27686_29_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1582_run0 0 0 1 7 (-50296228486066) false).map Grid.toRows)
private def box27686_29_gram1582_left : Option (Grid 12) := box27686_29_gram1582_leftRows.map Grid.ofRows
private theorem box27686_29_gram1582_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1582_run0 0 0 1 7 (-50296228486066) false = box27686_29_gram1582_left := by decide +kernel

private def box27686_29_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1582_run0 0 0 1 7 (-50296228486066) true).map Grid.toRows)
private def box27686_29_gram1582_right : Option (Grid 12) := box27686_29_gram1582_rightRows.map Grid.ofRows
private theorem box27686_29_gram1582_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1582_run0 0 0 1 7 (-50296228486066) true = box27686_29_gram1582_right := by decide +kernel

private def box27686_29_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1582_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984084a771838173807387a1a47187317031))).map Grid.toRows)
private def box27686_29_gram1583_run0 : Option (Grid 12) := box27686_29_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1583_run0_eq : (box27686_29_gram1582_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984084a771838173807387a1a47187317031)) = box27686_29_gram1583_run0 := by decide +kernel

private theorem box27686_29_gram1583_run : box27686_29_gram1582_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984084a771838173807387a1a47187317031) = box27686_29_gram1583_run0 :=
  box27686_29_gram1583_run0_eq

def box27686_29_gram1583 : Tree 12 := .close 13 0x8174817387a18490984084a771838173807387a1a47187317031
private theorem box27686_29_gram1583_checked : box27686_29_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1582_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1583_run (by decide +kernel)

private def box27686_29_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1582_right.bind (run row27686Orientation.signs 4 0x9830807375a17031))).map Grid.toRows)
private def box27686_29_gram1584_run0 : Option (Grid 12) := box27686_29_gram1584_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1584_run0_eq : (box27686_29_gram1582_right.bind (run row27686Orientation.signs 4 0x9830807375a17031)) = box27686_29_gram1584_run0 := by decide +kernel

private theorem box27686_29_gram1584_run : box27686_29_gram1582_right.bind (run row27686Orientation.signs 4 0x9830807375a17031) = box27686_29_gram1584_run0 :=
  box27686_29_gram1584_run0_eq

private def box27686_29_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1584_run0 0 0 3 7 (103608754035414) false).map Grid.toRows)
private def box27686_29_gram1584_left : Option (Grid 12) := box27686_29_gram1584_leftRows.map Grid.ofRows
private theorem box27686_29_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1584_run0 0 0 3 7 (103608754035414) false = box27686_29_gram1584_left := by decide +kernel

private def box27686_29_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1584_run0 0 0 3 7 (103608754035414) true).map Grid.toRows)
private def box27686_29_gram1584_right : Option (Grid 12) := box27686_29_gram1584_rightRows.map Grid.ofRows
private theorem box27686_29_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1584_run0 0 0 3 7 (103608754035414) true = box27686_29_gram1584_right := by decide +kernel

private def box27686_29_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1584_left.bind (run row27686Orientation.signs 17 0xb783b183b083637287a1918032709830b3a892878273807376536372a37170313270))).map Grid.toRows)
private def box27686_29_gram1585_run0 : Option (Grid 12) := box27686_29_gram1585_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1585_run0_eq : (box27686_29_gram1584_left.bind (run row27686Orientation.signs 17 0xb783b183b083637287a1918032709830b3a892878273807376536372a37170313270)) = box27686_29_gram1585_run0 := by decide +kernel

private theorem box27686_29_gram1585_run : box27686_29_gram1584_left.bind (run row27686Orientation.signs 17 0xb783b183b083637287a1918032709830b3a892878273807376536372a37170313270) = box27686_29_gram1585_run0 :=
  box27686_29_gram1585_run0_eq

private def box27686_29_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1585_run0 0 0 1 10 (40577268231256) false).map Grid.toRows)
private def box27686_29_gram1585_left : Option (Grid 12) := box27686_29_gram1585_leftRows.map Grid.ofRows
private theorem box27686_29_gram1585_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1585_run0 0 0 1 10 (40577268231256) false = box27686_29_gram1585_left := by decide +kernel

private def box27686_29_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1585_run0 0 0 1 10 (40577268231256) true).map Grid.toRows)
private def box27686_29_gram1585_right : Option (Grid 12) := box27686_29_gram1585_rightRows.map Grid.ofRows
private theorem box27686_29_gram1585_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1585_run0 0 0 1 10 (40577268231256) true = box27686_29_gram1585_right := by decide +kernel

private def box27686_29_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1585_left.bind (run row27686Orientation.signs 32 0x61a5817387a184a154a1a481903184904390637070814081a67161a59183817380736073607287a184a17081a671a45184909831903161a56375918381738073765387a175a154a1a671a471))).map Grid.toRows)
private def box27686_29_gram1586_run0 : Option (Grid 12) := box27686_29_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1586_run0_eq : (box27686_29_gram1585_left.bind (run row27686Orientation.signs 32 0x61a5817387a184a154a1a481903184904390637070814081a67161a59183817380736073607287a184a17081a671a45184909831903161a56375918381738073765387a175a154a1a671a471)) = box27686_29_gram1586_run0 := by decide +kernel

private def box27686_29_gram1586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1586_run0.bind (run row27686Orientation.signs 6 0x61a5817387a184a154a1a481))).map Grid.toRows)
private def box27686_29_gram1586_run32 : Option (Grid 12) := box27686_29_gram1586_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1586_run32_eq : (box27686_29_gram1586_run0.bind (run row27686Orientation.signs 6 0x61a5817387a184a154a1a481)) = box27686_29_gram1586_run32 := by decide +kernel

private theorem box27686_29_gram1586_run : box27686_29_gram1585_left.bind (run row27686Orientation.signs 38 0x61a5817387a184a154a1a481903184904390637070814081a67161a59183817380736073607287a184a17081a671a45184909831903161a56375918381738073765387a175a154a1a671a471) = box27686_29_gram1586_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5817387a184a154a1a481903184904390637070814081a67161a59183817380736073607287a184a17081a671a45184909831903161a56375918381738073765387a175a154a1a671a471 box27686_29_gram1586_run0_eq (box27686_29_gram1586_run32_eq)

private def box27686_29_gram1586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1586_run32 0 0 1 7 (-39811676574953) false).map Grid.toRows)
private def box27686_29_gram1586_left : Option (Grid 12) := box27686_29_gram1586_leftRows.map Grid.ofRows
private theorem box27686_29_gram1586_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1586_run32 0 0 1 7 (-39811676574953) false = box27686_29_gram1586_left := by decide +kernel

private def box27686_29_gram1586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1586_run32 0 0 1 7 (-39811676574953) true).map Grid.toRows)
private def box27686_29_gram1586_right : Option (Grid 12) := box27686_29_gram1586_rightRows.map Grid.ofRows
private theorem box27686_29_gram1586_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1586_run32 0 0 1 7 (-39811676574953) true = box27686_29_gram1586_right := by decide +kernel

private def box27686_29_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1586_left.bind (run row27686Orientation.signs 3 0x8731817487a1))).map Grid.toRows)
private def box27686_29_gram1587_run0 : Option (Grid 12) := box27686_29_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1587_run0_eq : (box27686_29_gram1586_left.bind (run row27686Orientation.signs 3 0x8731817487a1)) = box27686_29_gram1587_run0 := by decide +kernel

private theorem box27686_29_gram1587_run : box27686_29_gram1586_left.bind (run row27686Orientation.signs 3 0x8731817487a1) = box27686_29_gram1587_run0 :=
  box27686_29_gram1587_run0_eq

def box27686_29_gram1587 : Tree 12 := .close 3 0x8731817487a1
private theorem box27686_29_gram1587_checked : box27686_29_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1586_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1587_run (by decide +kernel)

private def box27686_29_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1586_right.bind (run row27686Orientation.signs 32 0xb490b480b062b28582735273b253537185417541849032709840b398b0986087b5868573527381738073765387a184a182a17081408154715371a45185417541903184906370327098408640608791838173807376536453607287a175a154a17081a471637153714371645175417031))).map Grid.toRows)
private def box27686_29_gram1588_run0 : Option (Grid 12) := box27686_29_gram1588_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1588_run0_eq : (box27686_29_gram1586_right.bind (run row27686Orientation.signs 32 0xb490b480b062b28582735273b253537185417541849032709840b398b0986087b5868573527381738073765387a184a182a17081408154715371a45185417541903184906370327098408640608791838173807376536453607287a175a154a17081a471637153714371645175417031)) = box27686_29_gram1588_run0 := by decide +kernel

private def box27686_29_gram1588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1588_run0.bind (run row27686Orientation.signs 24 0xb490b480b062b28582735273b253537185417541849032709840b398b0986087b5868573527381738073765387a184a1))).map Grid.toRows)
private def box27686_29_gram1588_run32 : Option (Grid 12) := box27686_29_gram1588_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1588_run32_eq : (box27686_29_gram1588_run0.bind (run row27686Orientation.signs 24 0xb490b480b062b28582735273b253537185417541849032709840b398b0986087b5868573527381738073765387a184a1)) = box27686_29_gram1588_run32 := by decide +kernel

private theorem box27686_29_gram1588_run : box27686_29_gram1586_right.bind (run row27686Orientation.signs 56 0xb490b480b062b28582735273b253537185417541849032709840b398b0986087b5868573527381738073765387a184a182a17081408154715371a45185417541903184906370327098408640608791838173807376536453607287a175a154a17081a471637153714371645175417031) = box27686_29_gram1588_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb490b480b062b28582735273b253537185417541849032709840b398b0986087b5868573527381738073765387a184a182a17081408154715371a45185417541903184906370327098408640608791838173807376536453607287a175a154a17081a471637153714371645175417031 box27686_29_gram1588_run0_eq (box27686_29_gram1588_run32_eq)

def box27686_29_gram1588 : Tree 12 := .close 56 0xb490b480b062b28582735273b253537185417541849032709840b398b0986087b5868573527381738073765387a184a182a17081408154715371a45185417541903184906370327098408640608791838173807376536453607287a175a154a17081a471637153714371645175417031
private theorem box27686_29_gram1588_checked : box27686_29_gram1588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1586_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1588_run (by decide +kernel)

def box27686_29_gram1586 : Tree 12 := .split 38 0x61a5817387a184a154a1a481903184904390637070814081a67161a59183817380736073607287a184a17081a671a45184909831903161a56375918381738073765387a175a154a1a671a471 1 7 (-39811676574953) box27686_29_gram1587 box27686_29_gram1588
private theorem box27686_29_gram1586_checked : box27686_29_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1585_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1586_run box27686_29_gram1586_left_eq box27686_29_gram1586_right_eq box27686_29_gram1587_checked box27686_29_gram1588_checked

private def box27686_29_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1585_right.bind (run row27686Orientation.signs 7 0x8490817387a198319183817387a1))).map Grid.toRows)
private def box27686_29_gram1589_run0 : Option (Grid 12) := box27686_29_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1589_run0_eq : (box27686_29_gram1585_right.bind (run row27686Orientation.signs 7 0x8490817387a198319183817387a1)) = box27686_29_gram1589_run0 := by decide +kernel

private theorem box27686_29_gram1589_run : box27686_29_gram1585_right.bind (run row27686Orientation.signs 7 0x8490817387a198319183817387a1) = box27686_29_gram1589_run0 :=
  box27686_29_gram1589_run0_eq

private def box27686_29_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1589_run0 0 0 1 7 (-39811676574953) false).map Grid.toRows)
private def box27686_29_gram1589_left : Option (Grid 12) := box27686_29_gram1589_leftRows.map Grid.ofRows
private theorem box27686_29_gram1589_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1589_run0 0 0 1 7 (-39811676574953) false = box27686_29_gram1589_left := by decide +kernel

private def box27686_29_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1589_run0 0 0 1 7 (-39811676574953) true).map Grid.toRows)
private def box27686_29_gram1589_right : Option (Grid 12) := box27686_29_gram1589_rightRows.map Grid.ofRows
private theorem box27686_29_gram1589_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1589_run0 0 0 1 7 (-39811676574953) true = box27686_29_gram1589_right := by decide +kernel

private def box27686_29_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1589_left.bind (run row27686Orientation.signs 21 0x87418490809481938173807387a170814081987184719031917497839183817387a184a19871a4719741))).map Grid.toRows)
private def box27686_29_gram1590_run0 : Option (Grid 12) := box27686_29_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1590_run0_eq : (box27686_29_gram1589_left.bind (run row27686Orientation.signs 21 0x87418490809481938173807387a170814081987184719031917497839183817387a184a19871a4719741)) = box27686_29_gram1590_run0 := by decide +kernel

private theorem box27686_29_gram1590_run : box27686_29_gram1589_left.bind (run row27686Orientation.signs 21 0x87418490809481938173807387a170814081987184719031917497839183817387a184a19871a4719741) = box27686_29_gram1590_run0 :=
  box27686_29_gram1590_run0_eq

def box27686_29_gram1590 : Tree 12 := .close 21 0x87418490809481938173807387a170814081987184719031917497839183817387a184a19871a4719741
private theorem box27686_29_gram1590_checked : box27686_29_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1589_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1590_run (by decide +kernel)

private def box27686_29_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1589_right.bind (run row27686Orientation.signs 32 0x4081a671849063706087765384a1a271903184906370217380736073765385715471637153719831637032706175b193978391837653607287a175a1a4717031))).map Grid.toRows)
private def box27686_29_gram1591_run0 : Option (Grid 12) := box27686_29_gram1591_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1591_run0_eq : (box27686_29_gram1589_right.bind (run row27686Orientation.signs 32 0x4081a671849063706087765384a1a271903184906370217380736073765385715471637153719831637032706175b193978391837653607287a175a1a4717031)) = box27686_29_gram1591_run0 := by decide +kernel

private theorem box27686_29_gram1591_run : box27686_29_gram1589_right.bind (run row27686Orientation.signs 32 0x4081a671849063706087765384a1a271903184906370217380736073765385715471637153719831637032706175b193978391837653607287a175a1a4717031) = box27686_29_gram1591_run0 :=
  box27686_29_gram1591_run0_eq

private def box27686_29_gram1591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1591_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1591_left : Option (Grid 12) := box27686_29_gram1591_leftRows.map Grid.ofRows
private theorem box27686_29_gram1591_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1591_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1591_left := by decide +kernel

private def box27686_29_gram1591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1591_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1591_right : Option (Grid 12) := box27686_29_gram1591_rightRows.map Grid.ofRows
private theorem box27686_29_gram1591_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1591_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1591_right := by decide +kernel

private def box27686_29_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1591_left.bind (run row27686Orientation.signs 32 0x98b0b0629831b0986087b285827381738073b253763287a163a8b398b5865273a65385a1a6719831637032708640608764a591838573817361738073a65376536072a37153717031))).map Grid.toRows)
private def box27686_29_gram1592_run0 : Option (Grid 12) := box27686_29_gram1592_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1592_run0_eq : (box27686_29_gram1591_left.bind (run row27686Orientation.signs 32 0x98b0b0629831b0986087b285827381738073b253763287a163a8b398b5865273a65385a1a6719831637032708640608764a591838573817361738073a65376536072a37153717031)) = box27686_29_gram1592_run0 := by decide +kernel

private def box27686_29_gram1592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1592_run0.bind (run row27686Orientation.signs 4 0x98b0b0629831b098))).map Grid.toRows)
private def box27686_29_gram1592_run32 : Option (Grid 12) := box27686_29_gram1592_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1592_run32_eq : (box27686_29_gram1592_run0.bind (run row27686Orientation.signs 4 0x98b0b0629831b098)) = box27686_29_gram1592_run32 := by decide +kernel

private theorem box27686_29_gram1592_run : box27686_29_gram1591_left.bind (run row27686Orientation.signs 36 0x98b0b0629831b0986087b285827381738073b253763287a163a8b398b5865273a65385a1a6719831637032708640608764a591838573817361738073a65376536072a37153717031) = box27686_29_gram1592_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b0b0629831b0986087b285827381738073b253763287a163a8b398b5865273a65385a1a6719831637032708640608764a591838573817361738073a65376536072a37153717031 box27686_29_gram1592_run0_eq (box27686_29_gram1592_run32_eq)

def box27686_29_gram1592 : Tree 12 := .close 36 0x98b0b0629831b0986087b285827381738073b253763287a163a8b398b5865273a65385a1a6719831637032708640608764a591838573817361738073a65376536072a37153717031
private theorem box27686_29_gram1592_checked : box27686_29_gram1592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1591_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1592_run (by decide +kernel)

private def box27686_29_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1591_right.bind (run row27686Orientation.signs 32 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b781954198319731903192a0b18063703270b098b197a983918352738173a07380736073b781a37197317031))).map Grid.toRows)
private def box27686_29_gram1593_run0 : Option (Grid 12) := box27686_29_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1593_run0_eq : (box27686_29_gram1591_right.bind (run row27686Orientation.signs 32 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b781954198319731903192a0b18063703270b098b197a983918352738173a07380736073b781a37197317031)) = box27686_29_gram1593_run0 := by decide +kernel

private def box27686_29_gram1593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1593_run0.bind (run row27686Orientation.signs 10 0x918398b0b062b281b180b098b297b19760879783))).map Grid.toRows)
private def box27686_29_gram1593_run32 : Option (Grid 12) := box27686_29_gram1593_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1593_run32_eq : (box27686_29_gram1593_run0.bind (run row27686Orientation.signs 10 0x918398b0b062b281b180b098b297b19760879783)) = box27686_29_gram1593_run32 := by decide +kernel

private theorem box27686_29_gram1593_run : box27686_29_gram1591_right.bind (run row27686Orientation.signs 42 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b781954198319731903192a0b18063703270b098b197a983918352738173a07380736073b781a37197317031) = box27686_29_gram1593_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b781954198319731903192a0b18063703270b098b197a983918352738173a07380736073b781a37197317031 box27686_29_gram1593_run0_eq (box27686_29_gram1593_run32_eq)

def box27686_29_gram1593 : Tree 12 := .close 42 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b781954198319731903192a0b18063703270b098b197a983918352738173a07380736073b781a37197317031
private theorem box27686_29_gram1593_checked : box27686_29_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1591_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1593_run (by decide +kernel)

def box27686_29_gram1591 : Tree 12 := .split 32 0x4081a671849063706087765384a1a271903184906370217380736073765385715471637153719831637032706175b193978391837653607287a175a1a4717031 3 7 (97735383607242) box27686_29_gram1592 box27686_29_gram1593
private theorem box27686_29_gram1591_checked : box27686_29_gram1591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1589_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1591_run box27686_29_gram1591_left_eq box27686_29_gram1591_right_eq box27686_29_gram1592_checked box27686_29_gram1593_checked

def box27686_29_gram1589 : Tree 12 := .split 7 0x8490817387a198319183817387a1 1 7 (-39811676574953) box27686_29_gram1590 box27686_29_gram1591
private theorem box27686_29_gram1589_checked : box27686_29_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1585_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1589_run box27686_29_gram1589_left_eq box27686_29_gram1589_right_eq box27686_29_gram1590_checked box27686_29_gram1591_checked

def box27686_29_gram1585 : Tree 12 := .split 17 0xb783b183b083637287a1918032709830b3a892878273807376536372a37170313270 1 10 (40577268231256) box27686_29_gram1586 box27686_29_gram1589
private theorem box27686_29_gram1585_checked : box27686_29_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1584_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1585_run box27686_29_gram1585_left_eq box27686_29_gram1585_right_eq box27686_29_gram1586_checked box27686_29_gram1589_checked

private def box27686_29_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1584_right.bind (run row27686Orientation.signs 14 0xb18321733270b3989831b783918370838173a0738073914343717031))).map Grid.toRows)
private def box27686_29_gram1594_run0 : Option (Grid 12) := box27686_29_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1594_run0_eq : (box27686_29_gram1584_right.bind (run row27686Orientation.signs 14 0xb18321733270b3989831b783918370838173a0738073914343717031)) = box27686_29_gram1594_run0 := by decide +kernel

private theorem box27686_29_gram1594_run : box27686_29_gram1584_right.bind (run row27686Orientation.signs 14 0xb18321733270b3989831b783918370838173a0738073914343717031) = box27686_29_gram1594_run0 :=
  box27686_29_gram1594_run0_eq

private def box27686_29_gram1594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1594_run0 0 0 1 10 (40577268231256) false).map Grid.toRows)
private def box27686_29_gram1594_left : Option (Grid 12) := box27686_29_gram1594_leftRows.map Grid.ofRows
private theorem box27686_29_gram1594_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1594_run0 0 0 1 10 (40577268231256) false = box27686_29_gram1594_left := by decide +kernel

private def box27686_29_gram1594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1594_run0 0 0 1 10 (40577268231256) true).map Grid.toRows)
private def box27686_29_gram1594_right : Option (Grid 12) := box27686_29_gram1594_rightRows.map Grid.ofRows
private theorem box27686_29_gram1594_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1594_run0 0 0 1 10 (40577268231256) true = box27686_29_gram1594_right := by decide +kernel

private def box27686_29_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1594_left.bind (run row27686Orientation.signs 23 0x90b8b072b2a1ba81b7817081a271803121a0b198b1979783b781a081a271983197318731b19391837183817387a1))).map Grid.toRows)
private def box27686_29_gram1595_run0 : Option (Grid 12) := box27686_29_gram1595_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1595_run0_eq : (box27686_29_gram1594_left.bind (run row27686Orientation.signs 23 0x90b8b072b2a1ba81b7817081a271803121a0b198b1979783b781a081a271983197318731b19391837183817387a1)) = box27686_29_gram1595_run0 := by decide +kernel

private theorem box27686_29_gram1595_run : box27686_29_gram1594_left.bind (run row27686Orientation.signs 23 0x90b8b072b2a1ba81b7817081a271803121a0b198b1979783b781a081a271983197318731b19391837183817387a1) = box27686_29_gram1595_run0 :=
  box27686_29_gram1595_run0_eq

def box27686_29_gram1595 : Tree 12 := .close 23 0x90b8b072b2a1ba81b7817081a271803121a0b198b1979783b781a081a271983197318731b19391837183817387a1
private theorem box27686_29_gram1595_checked : box27686_29_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1594_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1595_run (by decide +kernel)

private def box27686_29_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1594_right.bind (run row27686Orientation.signs 32 0xb197b781b197b781b197b183b7818490b398b197978387a1b781a08140819831903180318490a980b197b1839183817387a1b781b398b1979783817387a198319183817387a1))).map Grid.toRows)
private def box27686_29_gram1596_run0 : Option (Grid 12) := box27686_29_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1596_run0_eq : (box27686_29_gram1594_right.bind (run row27686Orientation.signs 32 0xb197b781b197b781b197b183b7818490b398b197978387a1b781a08140819831903180318490a980b197b1839183817387a1b781b398b1979783817387a198319183817387a1)) = box27686_29_gram1596_run0 := by decide +kernel

private def box27686_29_gram1596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1596_run0.bind (run row27686Orientation.signs 3 0xb197b781b197))).map Grid.toRows)
private def box27686_29_gram1596_run32 : Option (Grid 12) := box27686_29_gram1596_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1596_run32_eq : (box27686_29_gram1596_run0.bind (run row27686Orientation.signs 3 0xb197b781b197)) = box27686_29_gram1596_run32 := by decide +kernel

private theorem box27686_29_gram1596_run : box27686_29_gram1594_right.bind (run row27686Orientation.signs 35 0xb197b781b197b781b197b183b7818490b398b197978387a1b781a08140819831903180318490a980b197b1839183817387a1b781b398b1979783817387a198319183817387a1) = box27686_29_gram1596_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb197b781b197b781b197b183b7818490b398b197978387a1b781a08140819831903180318490a980b197b1839183817387a1b781b398b1979783817387a198319183817387a1 box27686_29_gram1596_run0_eq (box27686_29_gram1596_run32_eq)

private def box27686_29_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1596_run32 0 0 1 7 (-39811676574953) false).map Grid.toRows)
private def box27686_29_gram1596_left : Option (Grid 12) := box27686_29_gram1596_leftRows.map Grid.ofRows
private theorem box27686_29_gram1596_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1596_run32 0 0 1 7 (-39811676574953) false = box27686_29_gram1596_left := by decide +kernel

private def box27686_29_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1596_run32 0 0 1 7 (-39811676574953) true).map Grid.toRows)
private def box27686_29_gram1596_right : Option (Grid 12) := box27686_29_gram1596_rightRows.map Grid.ofRows
private theorem box27686_29_gram1596_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1596_run32 0 0 1 7 (-39811676574953) true = box27686_29_gram1596_right := by decide +kernel

private def box27686_29_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1596_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_29_gram1597_run0 : Option (Grid 12) := box27686_29_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1597_run0_eq : (box27686_29_gram1596_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_29_gram1597_run0 := by decide +kernel

private theorem box27686_29_gram1597_run : box27686_29_gram1596_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_29_gram1597_run0 :=
  box27686_29_gram1597_run0_eq

def box27686_29_gram1597 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_29_gram1597_checked : box27686_29_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1596_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1597_run (by decide +kernel)

private def box27686_29_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1596_right.bind (run row27686Orientation.signs 30 0x831080b990b881738073b07287a1b2a1ba81b7817081a271983121a0b1a9b197a98397839183817387a1ba81b781ba71a971a371a271973187317031))).map Grid.toRows)
private def box27686_29_gram1598_run0 : Option (Grid 12) := box27686_29_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1598_run0_eq : (box27686_29_gram1596_right.bind (run row27686Orientation.signs 30 0x831080b990b881738073b07287a1b2a1ba81b7817081a271983121a0b1a9b197a98397839183817387a1ba81b781ba71a971a371a271973187317031)) = box27686_29_gram1598_run0 := by decide +kernel

private theorem box27686_29_gram1598_run : box27686_29_gram1596_right.bind (run row27686Orientation.signs 30 0x831080b990b881738073b07287a1b2a1ba81b7817081a271983121a0b1a9b197a98397839183817387a1ba81b781ba71a971a371a271973187317031) = box27686_29_gram1598_run0 :=
  box27686_29_gram1598_run0_eq

def box27686_29_gram1598 : Tree 12 := .close 30 0x831080b990b881738073b07287a1b2a1ba81b7817081a271983121a0b1a9b197a98397839183817387a1ba81b781ba71a971a371a271973187317031
private theorem box27686_29_gram1598_checked : box27686_29_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1596_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1598_run (by decide +kernel)

def box27686_29_gram1596 : Tree 12 := .split 35 0xb197b781b197b781b197b183b7818490b398b197978387a1b781a08140819831903180318490a980b197b1839183817387a1b781b398b1979783817387a198319183817387a1 1 7 (-39811676574953) box27686_29_gram1597 box27686_29_gram1598
private theorem box27686_29_gram1596_checked : box27686_29_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1594_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1596_run box27686_29_gram1596_left_eq box27686_29_gram1596_right_eq box27686_29_gram1597_checked box27686_29_gram1598_checked

def box27686_29_gram1594 : Tree 12 := .split 14 0xb18321733270b3989831b783918370838173a0738073914343717031 1 10 (40577268231256) box27686_29_gram1595 box27686_29_gram1596
private theorem box27686_29_gram1594_checked : box27686_29_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1584_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1594_run box27686_29_gram1594_left_eq box27686_29_gram1594_right_eq box27686_29_gram1595_checked box27686_29_gram1596_checked

def box27686_29_gram1584 : Tree 12 := .split 4 0x9830807375a17031 3 7 (103608754035414) box27686_29_gram1585 box27686_29_gram1594
private theorem box27686_29_gram1584_checked : box27686_29_gram1584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1582_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1584_run box27686_29_gram1584_left_eq box27686_29_gram1584_right_eq box27686_29_gram1585_checked box27686_29_gram1594_checked

def box27686_29_gram1582 : Tree 12 := .split 2 0x708387a1 1 7 (-50296228486066) box27686_29_gram1583 box27686_29_gram1584
theorem box27686_29_gram1582_checked : box27686_29_gram1582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1581_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1582_run box27686_29_gram1582_left_eq box27686_29_gram1582_right_eq box27686_29_gram1583_checked box27686_29_gram1584_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
