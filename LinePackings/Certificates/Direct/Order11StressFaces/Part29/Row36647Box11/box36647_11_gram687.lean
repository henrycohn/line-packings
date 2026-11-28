module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_11_gram687_run : box36647_11_gram686_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram686_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram686_left

private def box36647_11_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram686_left 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram687_left : Option (Grid 11) := box36647_11_gram687_leftRows.map Grid.ofRows
private theorem box36647_11_gram687_left_eq : splitChild? row36647Orientation.signs box36647_11_gram686_left 0 0 4 6 (-174423483979418) false = box36647_11_gram687_left := by decide +kernel

private def box36647_11_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram686_left 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram687_right : Option (Grid 11) := box36647_11_gram687_rightRows.map Grid.ofRows
private theorem box36647_11_gram687_right_eq : splitChild? row36647Orientation.signs box36647_11_gram686_left 0 0 4 6 (-174423483979418) true = box36647_11_gram687_right := by decide +kernel

private def box36647_11_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram687_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_11_gram688_run0 : Option (Grid 11) := box36647_11_gram688_run0Rows.map Grid.ofRows
private theorem box36647_11_gram688_run0_eq : (box36647_11_gram687_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_11_gram688_run0 := by decide +kernel

private theorem box36647_11_gram688_run : box36647_11_gram687_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_11_gram688_run0 :=
  box36647_11_gram688_run0_eq

private def box36647_11_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram688_run0 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram688_left : Option (Grid 11) := box36647_11_gram688_leftRows.map Grid.ofRows
private theorem box36647_11_gram688_left_eq : splitChild? row36647Orientation.signs box36647_11_gram688_run0 0 0 5 6 (87089276379343) false = box36647_11_gram688_left := by decide +kernel

private def box36647_11_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram688_run0 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram688_right : Option (Grid 11) := box36647_11_gram688_rightRows.map Grid.ofRows
private theorem box36647_11_gram688_right_eq : splitChild? row36647Orientation.signs box36647_11_gram688_run0 0 0 5 6 (87089276379343) true = box36647_11_gram688_right := by decide +kernel

private def box36647_11_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram688_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_11_gram689_run0 : Option (Grid 11) := box36647_11_gram689_run0Rows.map Grid.ofRows
private theorem box36647_11_gram689_run0_eq : (box36647_11_gram688_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_11_gram689_run0 := by decide +kernel

private theorem box36647_11_gram689_run : box36647_11_gram688_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_11_gram689_run0 :=
  box36647_11_gram689_run0_eq

private def box36647_11_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram689_run0 0 0 4 5 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram689_left : Option (Grid 11) := box36647_11_gram689_leftRows.map Grid.ofRows
private theorem box36647_11_gram689_left_eq : splitChild? row36647Orientation.signs box36647_11_gram689_run0 0 0 4 5 (112041907122222) false = box36647_11_gram689_left := by decide +kernel

private def box36647_11_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram689_run0 0 0 4 5 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram689_right : Option (Grid 11) := box36647_11_gram689_rightRows.map Grid.ofRows
private theorem box36647_11_gram689_right_eq : splitChild? row36647Orientation.signs box36647_11_gram689_run0 0 0 4 5 (112041907122222) true = box36647_11_gram689_right := by decide +kernel

private def box36647_11_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram689_left.bind (run row36647Orientation.signs 8 0x615242512154425121a66194915442659564))).map Grid.toRows)
private def box36647_11_gram690_run0 : Option (Grid 11) := box36647_11_gram690_run0Rows.map Grid.ofRows
private theorem box36647_11_gram690_run0_eq : (box36647_11_gram689_left.bind (run row36647Orientation.signs 8 0x615242512154425121a66194915442659564)) = box36647_11_gram690_run0 := by decide +kernel

private def box36647_11_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram690_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_11_gram690_run8 : Option (Grid 11) := box36647_11_gram690_run8Rows.map Grid.ofRows
private theorem box36647_11_gram690_run8_eq : (box36647_11_gram690_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_11_gram690_run8 := by decide +kernel

private theorem box36647_11_gram690_run : box36647_11_gram689_left.bind (run row36647Orientation.signs 9 0x615242512154425121a66194915442659564) = box36647_11_gram690_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x615242512154425121a66194915442659564 box36647_11_gram690_run0_eq (box36647_11_gram690_run8_eq)

private def box36647_11_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram690_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram690_left : Option (Grid 11) := box36647_11_gram690_leftRows.map Grid.ofRows
private theorem box36647_11_gram690_left_eq : splitChild? row36647Orientation.signs box36647_11_gram690_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram690_left := by decide +kernel

private def box36647_11_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram690_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram690_right : Option (Grid 11) := box36647_11_gram690_rightRows.map Grid.ofRows
private theorem box36647_11_gram690_right_eq : splitChild? row36647Orientation.signs box36647_11_gram690_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram690_right := by decide +kernel

private def box36647_11_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram690_left.bind (run row36647Orientation.signs 4 0xa961915495646154))).map Grid.toRows)
private def box36647_11_gram691_run0 : Option (Grid 11) := box36647_11_gram691_run0Rows.map Grid.ofRows
private theorem box36647_11_gram691_run0_eq : (box36647_11_gram690_left.bind (run row36647Orientation.signs 4 0xa961915495646154)) = box36647_11_gram691_run0 := by decide +kernel

private theorem box36647_11_gram691_run : box36647_11_gram690_left.bind (run row36647Orientation.signs 4 0xa961915495646154) = box36647_11_gram691_run0 :=
  box36647_11_gram691_run0_eq

private def box36647_11_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram691_run0 0 0 4 5 (105803749436502) false).map Grid.toRows)
private def box36647_11_gram691_left : Option (Grid 11) := box36647_11_gram691_leftRows.map Grid.ofRows
private theorem box36647_11_gram691_left_eq : splitChild? row36647Orientation.signs box36647_11_gram691_run0 0 0 4 5 (105803749436502) false = box36647_11_gram691_left := by decide +kernel

private def box36647_11_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram691_run0 0 0 4 5 (105803749436502) true).map Grid.toRows)
private def box36647_11_gram691_right : Option (Grid 11) := box36647_11_gram691_rightRows.map Grid.ofRows
private theorem box36647_11_gram691_right_eq : splitChild? row36647Orientation.signs box36647_11_gram691_run0 0 0 4 5 (105803749436502) true = box36647_11_gram691_right := by decide +kernel

private def box36647_11_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram691_left.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051502186a97195a4654265a1652165986495648654825491546154a05250424251))).map Grid.toRows)
private def box36647_11_gram692_run0 : Option (Grid 11) := box36647_11_gram692_run0Rows.map Grid.ofRows
private theorem box36647_11_gram692_run0_eq : (box36647_11_gram691_left.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051502186a97195a4654265a1652165986495648654825491546154a05250424251)) = box36647_11_gram692_run0 := by decide +kernel

private def box36647_11_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram692_run0.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051502186a97195a4654265a16521659864))).map Grid.toRows)
private def box36647_11_gram692_run8 : Option (Grid 11) := box36647_11_gram692_run8Rows.map Grid.ofRows
private theorem box36647_11_gram692_run8_eq : (box36647_11_gram692_run0.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051502186a97195a4654265a16521659864)) = box36647_11_gram692_run8 := by decide +kernel

private def box36647_11_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram692_run8.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051))).map Grid.toRows)
private def box36647_11_gram692_run16 : Option (Grid 11) := box36647_11_gram692_run16Rows.map Grid.ofRows
private theorem box36647_11_gram692_run16_eq : (box36647_11_gram692_run8.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051)) = box36647_11_gram692_run16 := by decide +kernel

private def box36647_11_gram692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram692_run16.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5))).map Grid.toRows)
private def box36647_11_gram692_run24 : Option (Grid 11) := box36647_11_gram692_run24Rows.map Grid.ofRows
private theorem box36647_11_gram692_run24_eq : (box36647_11_gram692_run16.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5)) = box36647_11_gram692_run24 := by decide +kernel

private def box36647_11_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram692_run24.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a042804270427691))).map Grid.toRows)
private def box36647_11_gram692_run32 : Option (Grid 11) := box36647_11_gram692_run32Rows.map Grid.ofRows
private theorem box36647_11_gram692_run32_eq : (box36647_11_gram692_run24.bind (run row36647Orientation.signs 8 0x21707240712040a87165706570838073749260528742a042804270427691)) = box36647_11_gram692_run32 := by decide +kernel

private def box36647_11_gram692_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram692_run32.bind (run row36647Orientation.signs 7 0x21707240712040a8716570657083))).map Grid.toRows)
private def box36647_11_gram692_run40 : Option (Grid 11) := box36647_11_gram692_run40Rows.map Grid.ofRows
private theorem box36647_11_gram692_run40_eq : (box36647_11_gram692_run32.bind (run row36647Orientation.signs 7 0x21707240712040a8716570657083)) = box36647_11_gram692_run40 := by decide +kernel

private theorem box36647_11_gram692_run : box36647_11_gram691_left.bind (run row36647Orientation.signs 47 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051502186a97195a4654265a1652165986495648654825491546154a05250424251) = box36647_11_gram692_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051502186a97195a4654265a1652165986495648654825491546154a05250424251 box36647_11_gram692_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051502186a97195a4654265a16521659864 box36647_11_gram692_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051 box36647_11_gram692_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5 box36647_11_gram692_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x21707240712040a87165706570838073749260528742a042804270427691 box36647_11_gram692_run32_eq (box36647_11_gram692_run40_eq)))))

def box36647_11_gram692 : Tree 11 := .close 47 0x21707240712040a87165706570838073749260528742a0428042704276914051804182a981a992a642a6749672a5716598645042a7917691a96176514051502186a97195a4654265a1652165986495648654825491546154a05250424251
private theorem box36647_11_gram692_checked : box36647_11_gram692.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram691_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram692_run (by decide +kernel)

private def box36647_11_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram691_right.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a96176514051502186a942a67195a465a16521659864956486548254915461544251))).map Grid.toRows)
private def box36647_11_gram693_run0 : Option (Grid 11) := box36647_11_gram693_run0Rows.map Grid.ofRows
private theorem box36647_11_gram693_run0_eq : (box36647_11_gram691_right.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a96176514051502186a942a67195a465a16521659864956486548254915461544251)) = box36647_11_gram693_run0 := by decide +kernel

private def box36647_11_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram693_run0.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a96176514051502186a942a67195a465a165))).map Grid.toRows)
private def box36647_11_gram693_run8 : Option (Grid 11) := box36647_11_gram693_run8Rows.map Grid.ofRows
private theorem box36647_11_gram693_run8_eq : (box36647_11_gram693_run0.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a96176514051502186a942a67195a465a165)) = box36647_11_gram693_run8 := by decide +kernel

private def box36647_11_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram693_run8.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a961))).map Grid.toRows)
private def box36647_11_gram693_run16 : Option (Grid 11) := box36647_11_gram693_run16Rows.map Grid.ofRows
private theorem box36647_11_gram693_run16_eq : (box36647_11_gram693_run8.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a961)) = box36647_11_gram693_run16 := by decide +kernel

private def box36647_11_gram693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram693_run16.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a5))).map Grid.toRows)
private def box36647_11_gram693_run24 : Option (Grid 11) := box36647_11_gram693_run24Rows.map Grid.ofRows
private theorem box36647_11_gram693_run24_eq : (box36647_11_gram693_run16.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a5)) = box36647_11_gram693_run24 := by decide +kernel

private def box36647_11_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram693_run24.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a961))).map Grid.toRows)
private def box36647_11_gram693_run32 : Option (Grid 11) := box36647_11_gram693_run32Rows.map Grid.ofRows
private theorem box36647_11_gram693_run32_eq : (box36647_11_gram693_run24.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a961)) = box36647_11_gram693_run32 := by decide +kernel

private def box36647_11_gram693_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram693_run32.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a650769864))).map Grid.toRows)
private def box36647_11_gram693_run40 : Option (Grid 11) := box36647_11_gram693_run40Rows.map Grid.ofRows
private theorem box36647_11_gram693_run40_eq : (box36647_11_gram693_run32.bind (run row36647Orientation.signs 8 0x7043748243824372407270428732405182703270873082a992a650769864)) = box36647_11_gram693_run40 := by decide +kernel

private def box36647_11_gram693_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram693_run40.bind (run row36647Orientation.signs 7 0x7043748243824372407270428732))).map Grid.toRows)
private def box36647_11_gram693_run48 : Option (Grid 11) := box36647_11_gram693_run48Rows.map Grid.ofRows
private theorem box36647_11_gram693_run48_eq : (box36647_11_gram693_run40.bind (run row36647Orientation.signs 7 0x7043748243824372407270428732)) = box36647_11_gram693_run48 := by decide +kernel

private theorem box36647_11_gram693_run : box36647_11_gram691_right.bind (run row36647Orientation.signs 55 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a96176514051502186a942a67195a465a16521659864956486548254915461544251) = box36647_11_gram693_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a96176514051502186a942a67195a465a16521659864956486548254915461544251 box36647_11_gram693_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a96176514051502186a942a67195a465a165 box36647_11_gram693_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a961 box36647_11_gram693_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a5 box36647_11_gram693_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a961 box36647_11_gram693_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x7043748243824372407270428732405182703270873082a992a650769864 box36647_11_gram693_run40_eq (box36647_11_gram693_run48_eq))))))

def box36647_11_gram693 : Tree 11 := .close 55 0x7043748243824372407270428732405182703270873082a992a6507698647083807374928742804270427691a9614051804186a982a981a992a6749672a571659864915460525042a7917691a96176514051502186a942a67195a465a16521659864956486548254915461544251
private theorem box36647_11_gram693_checked : box36647_11_gram693.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram691_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram693_run (by decide +kernel)

def box36647_11_gram691 : Tree 11 := .split 4 0xa961915495646154 4 5 (105803749436502) box36647_11_gram692 box36647_11_gram693
private theorem box36647_11_gram691_checked : box36647_11_gram691.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram690_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram691_run box36647_11_gram691_left_eq box36647_11_gram691_right_eq box36647_11_gram692_checked box36647_11_gram693_checked

private def box36647_11_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram690_right.bind (run row36647Orientation.signs 3 0x654242a6a465))).map Grid.toRows)
private def box36647_11_gram694_run0 : Option (Grid 11) := box36647_11_gram694_run0Rows.map Grid.ofRows
private theorem box36647_11_gram694_run0_eq : (box36647_11_gram690_right.bind (run row36647Orientation.signs 3 0x654242a6a465)) = box36647_11_gram694_run0 := by decide +kernel

private theorem box36647_11_gram694_run : box36647_11_gram690_right.bind (run row36647Orientation.signs 3 0x654242a6a465) = box36647_11_gram694_run0 :=
  box36647_11_gram694_run0_eq

def box36647_11_gram694 : Tree 11 := .close 3 0x654242a6a465
private theorem box36647_11_gram694_checked : box36647_11_gram694.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram690_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram694_run (by decide +kernel)

def box36647_11_gram690 : Tree 11 := .split 9 0x615242512154425121a66194915442659564 4 6 (-186899799350857) box36647_11_gram691 box36647_11_gram694
private theorem box36647_11_gram690_checked : box36647_11_gram690.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram689_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram690_run box36647_11_gram690_left_eq box36647_11_gram690_right_eq box36647_11_gram691_checked box36647_11_gram694_checked

private def box36647_11_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram689_right.bind (run row36647Orientation.signs 8 0x95a69154a96195616184904181a982546152a96142516184215461524251405181a921a9a9649154a465986495648654))).map Grid.toRows)
private def box36647_11_gram695_run0 : Option (Grid 11) := box36647_11_gram695_run0Rows.map Grid.ofRows
private theorem box36647_11_gram695_run0_eq : (box36647_11_gram689_right.bind (run row36647Orientation.signs 8 0x95a69154a96195616184904181a982546152a96142516184215461524251405181a921a9a9649154a465986495648654)) = box36647_11_gram695_run0 := by decide +kernel

private def box36647_11_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram695_run0.bind (run row36647Orientation.signs 8 0x95a69154a96195616184904181a982546152a961425161842154615242514051))).map Grid.toRows)
private def box36647_11_gram695_run8 : Option (Grid 11) := box36647_11_gram695_run8Rows.map Grid.ofRows
private theorem box36647_11_gram695_run8_eq : (box36647_11_gram695_run0.bind (run row36647Orientation.signs 8 0x95a69154a96195616184904181a982546152a961425161842154615242514051)) = box36647_11_gram695_run8 := by decide +kernel

private def box36647_11_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram695_run8.bind (run row36647Orientation.signs 8 0x95a69154a96195616184904181a98254))).map Grid.toRows)
private def box36647_11_gram695_run16 : Option (Grid 11) := box36647_11_gram695_run16Rows.map Grid.ofRows
private theorem box36647_11_gram695_run16_eq : (box36647_11_gram695_run8.bind (run row36647Orientation.signs 8 0x95a69154a96195616184904181a98254)) = box36647_11_gram695_run16 := by decide +kernel

private theorem box36647_11_gram695_run : box36647_11_gram689_right.bind (run row36647Orientation.signs 24 0x95a69154a96195616184904181a982546152a96142516184215461524251405181a921a9a9649154a465986495648654) = box36647_11_gram695_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x95a69154a96195616184904181a982546152a96142516184215461524251405181a921a9a9649154a465986495648654 box36647_11_gram695_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x95a69154a96195616184904181a982546152a961425161842154615242514051 box36647_11_gram695_run8_eq (box36647_11_gram695_run16_eq))

private def box36647_11_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram695_run16 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram695_left : Option (Grid 11) := box36647_11_gram695_leftRows.map Grid.ofRows
private theorem box36647_11_gram695_left_eq : splitChild? row36647Orientation.signs box36647_11_gram695_run16 0 0 4 6 (-186899799350857) false = box36647_11_gram695_left := by decide +kernel

private def box36647_11_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram695_run16 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram695_right : Option (Grid 11) := box36647_11_gram695_rightRows.map Grid.ofRows
private theorem box36647_11_gram695_right_eq : splitChild? row36647Orientation.signs box36647_11_gram695_run16 0 0 4 6 (-186899799350857) true = box36647_11_gram695_right := by decide +kernel

private def box36647_11_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram695_left.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694915471542154a0525042a96142a6a496a4657465618498649564865491549561))).map Grid.toRows)
private def box36647_11_gram696_run0 : Option (Grid 11) := box36647_11_gram696_run0Rows.map Grid.ofRows
private theorem box36647_11_gram696_run0_eq : (box36647_11_gram695_left.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694915471542154a0525042a96142a6a496a4657465618498649564865491549561)) = box36647_11_gram696_run0 := by decide +kernel

private def box36647_11_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram696_run0.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694915471542154a0525042a96142a6a496))).map Grid.toRows)
private def box36647_11_gram696_run8 : Option (Grid 11) := box36647_11_gram696_run8Rows.map Grid.ofRows
private theorem box36647_11_gram696_run8_eq : (box36647_11_gram696_run0.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694915471542154a0525042a96142a6a496)) = box36647_11_gram696_run8 := by decide +kernel

private def box36647_11_gram696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram696_run8.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694))).map Grid.toRows)
private def box36647_11_gram696_run16 : Option (Grid 11) := box36647_11_gram696_run16Rows.map Grid.ofRows
private theorem box36647_11_gram696_run16_eq : (box36647_11_gram696_run8.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694)) = box36647_11_gram696_run16 := by decide +kernel

private def box36647_11_gram696_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram696_run16.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a961405171546154))).map Grid.toRows)
private def box36647_11_gram696_run24 : Option (Grid 11) := box36647_11_gram696_run24Rows.map Grid.ofRows
private theorem box36647_11_gram696_run24_eq : (box36647_11_gram696_run16.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a961405171546154)) = box36647_11_gram696_run24 := by decide +kernel

private def box36647_11_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram696_run24.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5))).map Grid.toRows)
private def box36647_11_gram696_run32 : Option (Grid 11) := box36647_11_gram696_run32Rows.map Grid.ofRows
private theorem box36647_11_gram696_run32_eq : (box36647_11_gram696_run24.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5)) = box36647_11_gram696_run32 := by decide +kernel

private def box36647_11_gram696_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram696_run32.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a99864))).map Grid.toRows)
private def box36647_11_gram696_run40 : Option (Grid 11) := box36647_11_gram696_run40Rows.map Grid.ofRows
private theorem box36647_11_gram696_run40_eq : (box36647_11_gram696_run32.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a99864)) = box36647_11_gram696_run40 := by decide +kernel

private def box36647_11_gram696_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram696_run40.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084))).map Grid.toRows)
private def box36647_11_gram696_run48 : Option (Grid 11) := box36647_11_gram696_run48Rows.map Grid.ofRows
private theorem box36647_11_gram696_run48_eq : (box36647_11_gram696_run40.bind (run row36647Orientation.signs 8 0xa084807370828742a042804240a1a480821080a990a882a6a084)) = box36647_11_gram696_run48 := by decide +kernel

private def box36647_11_gram696_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram696_run48.bind (run row36647Orientation.signs 5 0xa084807370828742a042))).map Grid.toRows)
private def box36647_11_gram696_run56 : Option (Grid 11) := box36647_11_gram696_run56Rows.map Grid.ofRows
private theorem box36647_11_gram696_run56_eq : (box36647_11_gram696_run48.bind (run row36647Orientation.signs 5 0xa084807370828742a042)) = box36647_11_gram696_run56 := by decide +kernel

private theorem box36647_11_gram696_run : box36647_11_gram695_left.bind (run row36647Orientation.signs 61 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694915471542154a0525042a96142a6a496a4657465618498649564865491549561) = box36647_11_gram696_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694915471542154a0525042a96142a6a496a4657465618498649564865491549561 box36647_11_gram696_run0_eq (run_from_eq row36647Orientation.signs 8 45 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694915471542154a0525042a96142a6a496 box36647_11_gram696_run8_eq (run_from_eq row36647Orientation.signs 8 37 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694 box36647_11_gram696_run16_eq (run_from_eq row36647Orientation.signs 8 29 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a961405171546154 box36647_11_gram696_run24_eq (run_from_eq row36647Orientation.signs 8 21 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5 box36647_11_gram696_run32_eq (run_from_eq row36647Orientation.signs 8 13 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a99864 box36647_11_gram696_run40_eq (run_from_eq row36647Orientation.signs 8 5 0xa084807370828742a042804240a1a480821080a990a882a6a084 box36647_11_gram696_run48_eq (box36647_11_gram696_run56_eq)))))))

def box36647_11_gram696 : Tree 11 := .close 61 0xa084807370828742a042804240a1a480821080a990a882a6a084986480738742a0427042405186a9986474925042405186a992a682a6749672a5a7655042a7917691a96140517154615450427496618476914051502186a97694915471542154a0525042a96142a6a496a4657465618498649564865491549561
private theorem box36647_11_gram696_checked : box36647_11_gram696.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram695_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram696_run (by decide +kernel)

private def box36647_11_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram695_right.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a57465716598a491547492a46293a192a1a7917691a961312092a642a674957195a465a1652165956491646154))).map Grid.toRows)
private def box36647_11_gram697_run0 : Option (Grid 11) := box36647_11_gram697_run0Rows.map Grid.ofRows
private theorem box36647_11_gram697_run0_eq : (box36647_11_gram695_right.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a57465716598a491547492a46293a192a1a7917691a961312092a642a674957195a465a1652165956491646154)) = box36647_11_gram697_run0 := by decide +kernel

private def box36647_11_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram697_run0.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a57465716598a491547492a46293a192a1a7917691a961312092a642a6))).map Grid.toRows)
private def box36647_11_gram697_run8 : Option (Grid 11) := box36647_11_gram697_run8Rows.map Grid.ofRows
private theorem box36647_11_gram697_run8_eq : (box36647_11_gram697_run0.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a57465716598a491547492a46293a192a1a7917691a961312092a642a6)) = box36647_11_gram697_run8 := by decide +kernel

private def box36647_11_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram697_run8.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a57465716598a491547492a462))).map Grid.toRows)
private def box36647_11_gram697_run16 : Option (Grid 11) := box36647_11_gram697_run16Rows.map Grid.ofRows
private theorem box36647_11_gram697_run16_eq : (box36647_11_gram697_run8.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a57465716598a491547492a462)) = box36647_11_gram697_run16 := by decide +kernel

private def box36647_11_gram697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram697_run16.bind (run row36647Orientation.signs 4 0x87428732321082a9))).map Grid.toRows)
private def box36647_11_gram697_run24 : Option (Grid 11) := box36647_11_gram697_run24Rows.map Grid.ofRows
private theorem box36647_11_gram697_run24_eq : (box36647_11_gram697_run16.bind (run row36647Orientation.signs 4 0x87428732321082a9)) = box36647_11_gram697_run24 := by decide +kernel

private theorem box36647_11_gram697_run : box36647_11_gram695_right.bind (run row36647Orientation.signs 28 0x87428732321082a9319772a57465716598a491547492a46293a192a1a7917691a961312092a642a674957195a465a1652165956491646154) = box36647_11_gram697_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x87428732321082a9319772a57465716598a491547492a46293a192a1a7917691a961312092a642a674957195a465a1652165956491646154 box36647_11_gram697_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x87428732321082a9319772a57465716598a491547492a46293a192a1a7917691a961312092a642a6 box36647_11_gram697_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x87428732321082a9319772a57465716598a491547492a462 box36647_11_gram697_run16_eq (box36647_11_gram697_run24_eq)))

def box36647_11_gram697 : Tree 11 := .close 28 0x87428732321082a9319772a57465716598a491547492a46293a192a1a7917691a961312092a642a674957195a465a1652165956491646154
private theorem box36647_11_gram697_checked : box36647_11_gram697.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram695_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram697_run (by decide +kernel)

def box36647_11_gram695 : Tree 11 := .split 24 0x95a69154a96195616184904181a982546152a96142516184215461524251405181a921a9a9649154a465986495648654 4 6 (-186899799350857) box36647_11_gram696 box36647_11_gram697
private theorem box36647_11_gram695_checked : box36647_11_gram695.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram689_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram695_run box36647_11_gram695_left_eq box36647_11_gram695_right_eq box36647_11_gram696_checked box36647_11_gram697_checked

def box36647_11_gram689 : Tree 11 := .split 2 0x42a6a265 4 5 (112041907122222) box36647_11_gram690 box36647_11_gram695
private theorem box36647_11_gram689_checked : box36647_11_gram689.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram688_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram689_run box36647_11_gram689_left_eq box36647_11_gram689_right_eq box36647_11_gram690_checked box36647_11_gram695_checked

private def box36647_11_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram688_right.bind (run row36647Orientation.signs 7 0x21a9a964915442a6a465a2659564))).map Grid.toRows)
private def box36647_11_gram698_run0 : Option (Grid 11) := box36647_11_gram698_run0Rows.map Grid.ofRows
private theorem box36647_11_gram698_run0_eq : (box36647_11_gram688_right.bind (run row36647Orientation.signs 7 0x21a9a964915442a6a465a2659564)) = box36647_11_gram698_run0 := by decide +kernel

private theorem box36647_11_gram698_run : box36647_11_gram688_right.bind (run row36647Orientation.signs 7 0x21a9a964915442a6a465a2659564) = box36647_11_gram698_run0 :=
  box36647_11_gram698_run0_eq

private def box36647_11_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram698_run0 0 0 4 5 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram698_left : Option (Grid 11) := box36647_11_gram698_leftRows.map Grid.ofRows
private theorem box36647_11_gram698_left_eq : splitChild? row36647Orientation.signs box36647_11_gram698_run0 0 0 4 5 (112041907122222) false = box36647_11_gram698_left := by decide +kernel

private def box36647_11_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram698_run0 0 0 4 5 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram698_right : Option (Grid 11) := box36647_11_gram698_rightRows.map Grid.ofRows
private theorem box36647_11_gram698_right_eq : splitChild? row36647Orientation.signs box36647_11_gram698_run0 0 0 4 5 (112041907122222) true = box36647_11_gram698_right := by decide +kernel

private def box36647_11_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram698_left.bind (run row36647Orientation.signs 8 0x618481a9a9618254615242514051915421545042425121a99864956486549154))).map Grid.toRows)
private def box36647_11_gram699_run0 : Option (Grid 11) := box36647_11_gram699_run0Rows.map Grid.ofRows
private theorem box36647_11_gram699_run0_eq : (box36647_11_gram698_left.bind (run row36647Orientation.signs 8 0x618481a9a9618254615242514051915421545042425121a99864956486549154)) = box36647_11_gram699_run0 := by decide +kernel

private def box36647_11_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram699_run0.bind (run row36647Orientation.signs 8 0x618481a9a96182546152425140519154))).map Grid.toRows)
private def box36647_11_gram699_run8 : Option (Grid 11) := box36647_11_gram699_run8Rows.map Grid.ofRows
private theorem box36647_11_gram699_run8_eq : (box36647_11_gram699_run0.bind (run row36647Orientation.signs 8 0x618481a9a96182546152425140519154)) = box36647_11_gram699_run8 := by decide +kernel

private theorem box36647_11_gram699_run : box36647_11_gram698_left.bind (run row36647Orientation.signs 16 0x618481a9a9618254615242514051915421545042425121a99864956486549154) = box36647_11_gram699_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x618481a9a9618254615242514051915421545042425121a99864956486549154 box36647_11_gram699_run0_eq (box36647_11_gram699_run8_eq)

private def box36647_11_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram699_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram699_left : Option (Grid 11) := box36647_11_gram699_leftRows.map Grid.ofRows
private theorem box36647_11_gram699_left_eq : splitChild? row36647Orientation.signs box36647_11_gram699_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram699_left := by decide +kernel

private def box36647_11_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram699_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram699_right : Option (Grid 11) := box36647_11_gram699_rightRows.map Grid.ofRows
private theorem box36647_11_gram699_right_eq : splitChild? row36647Orientation.signs box36647_11_gram699_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram699_right := by decide +kernel

private def box36647_11_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram699_left.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051502181a974969276769491542154904142a6a496a4657465a165618495648654))).map Grid.toRows)
private def box36647_11_gram700_run0 : Option (Grid 11) := box36647_11_gram700_run0Rows.map Grid.ofRows
private theorem box36647_11_gram700_run0_eq : (box36647_11_gram699_left.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051502181a974969276769491542154904142a6a496a4657465a165618495648654)) = box36647_11_gram700_run0 := by decide +kernel

private def box36647_11_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run0.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051502181a9749692767694915421549041))).map Grid.toRows)
private def box36647_11_gram700_run8 : Option (Grid 11) := box36647_11_gram700_run8Rows.map Grid.ofRows
private theorem box36647_11_gram700_run8_eq : (box36647_11_gram700_run0.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051502181a9749692767694915421549041)) = box36647_11_gram700_run8 := by decide +kernel

private def box36647_11_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run8.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051))).map Grid.toRows)
private def box36647_11_gram700_run16 : Option (Grid 11) := box36647_11_gram700_run16Rows.map Grid.ofRows
private theorem box36647_11_gram700_run16_eq : (box36647_11_gram700_run8.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051)) = box36647_11_gram700_run16 := by decide +kernel

private def box36647_11_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run16.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a165))).map Grid.toRows)
private def box36647_11_gram700_run24 : Option (Grid 11) := box36647_11_gram700_run24Rows.map Grid.ofRows
private theorem box36647_11_gram700_run24_eq : (box36647_11_gram700_run16.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a165)) = box36647_11_gram700_run24 := by decide +kernel

private def box36647_11_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run24.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542))).map Grid.toRows)
private def box36647_11_gram700_run32 : Option (Grid 11) := box36647_11_gram700_run32Rows.map Grid.ofRows
private theorem box36647_11_gram700_run32_eq : (box36647_11_gram700_run24.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542)) = box36647_11_gram700_run32 := by decide +kernel

private def box36647_11_gram700_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run32.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a165618498649154))).map Grid.toRows)
private def box36647_11_gram700_run40 : Option (Grid 11) := box36647_11_gram700_run40Rows.map Grid.ofRows
private theorem box36647_11_gram700_run40_eq : (box36647_11_gram700_run32.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a165618498649154)) = box36647_11_gram700_run40 := by decide +kernel

private def box36647_11_gram700_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run40.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a1656184))).map Grid.toRows)
private def box36647_11_gram700_run48 : Option (Grid 11) := box36647_11_gram700_run48Rows.map Grid.ofRows
private theorem box36647_11_gram700_run48_eq : (box36647_11_gram700_run40.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a1656184)) = box36647_11_gram700_run48 := by decide +kernel

private def box36647_11_gram700_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run48.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a1656184))).map Grid.toRows)
private def box36647_11_gram700_run56 : Option (Grid 11) := box36647_11_gram700_run56Rows.map Grid.ofRows
private theorem box36647_11_gram700_run56_eq : (box36647_11_gram700_run48.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a1656184)) = box36647_11_gram700_run56 := by decide +kernel

private def box36647_11_gram700_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run56.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a165))).map Grid.toRows)
private def box36647_11_gram700_run64 : Option (Grid 11) := box36647_11_gram700_run64Rows.map Grid.ofRows
private theorem box36647_11_gram700_run64_eq : (box36647_11_gram700_run56.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a165)) = box36647_11_gram700_run64 := by decide +kernel

private def box36647_11_gram700_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run64.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a99864))).map Grid.toRows)
private def box36647_11_gram700_run72 : Option (Grid 11) := box36647_11_gram700_run72Rows.map Grid.ofRows
private theorem box36647_11_gram700_run72_eq : (box36647_11_gram700_run64.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a99864)) = box36647_11_gram700_run72 := by decide +kernel

private def box36647_11_gram700_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run72.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a16561547492))).map Grid.toRows)
private def box36647_11_gram700_run80 : Option (Grid 11) := box36647_11_gram700_run80Rows.map Grid.ofRows
private theorem box36647_11_gram700_run80_eq : (box36647_11_gram700_run72.bind (run row36647Orientation.signs 8 0x80a943a890a8a08480738742a3427042a961a361804181a9a16561547492)) = box36647_11_gram700_run80 := by decide +kernel

private def box36647_11_gram700_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_run80.bind (run row36647Orientation.signs 7 0x80a943a890a8a08480738742a342))).map Grid.toRows)
private def box36647_11_gram700_run88 : Option (Grid 11) := box36647_11_gram700_run88Rows.map Grid.ofRows
private theorem box36647_11_gram700_run88_eq : (box36647_11_gram700_run80.bind (run row36647Orientation.signs 7 0x80a943a890a8a08480738742a342)) = box36647_11_gram700_run88 := by decide +kernel

private theorem box36647_11_gram700_run : box36647_11_gram699_left.bind (run row36647Orientation.signs 95 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051502181a974969276769491542154904142a6a496a4657465a165618495648654) = box36647_11_gram700_run88 :=
  run_from_eq row36647Orientation.signs 8 87 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051502181a974969276769491542154904142a6a496a4657465a165618495648654 box36647_11_gram700_run0_eq (run_from_eq row36647Orientation.signs 8 79 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051502181a9749692767694915421549041 box36647_11_gram700_run8_eq (run_from_eq row36647Orientation.signs 8 71 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051 box36647_11_gram700_run16_eq (run_from_eq row36647Orientation.signs 8 63 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a165 box36647_11_gram700_run24_eq (run_from_eq row36647Orientation.signs 8 55 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542 box36647_11_gram700_run32_eq (run_from_eq row36647Orientation.signs 8 47 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a165618498649154 box36647_11_gram700_run40_eq (run_from_eq row36647Orientation.signs 8 39 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a1656184 box36647_11_gram700_run48_eq (run_from_eq row36647Orientation.signs 8 31 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a1656184 box36647_11_gram700_run56_eq (run_from_eq row36647Orientation.signs 8 23 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a165 box36647_11_gram700_run64_eq (run_from_eq row36647Orientation.signs 8 15 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a99864 box36647_11_gram700_run72_eq (run_from_eq row36647Orientation.signs 8 7 0x80a943a890a8a08480738742a3427042a961a361804181a9a16561547492 box36647_11_gram700_run80_eq (box36647_11_gram700_run88_eq)))))))))))

private def box36647_11_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram700_run88 0 0 5 6 (93327434065063) false).map Grid.toRows)
private def box36647_11_gram700_left : Option (Grid 11) := box36647_11_gram700_leftRows.map Grid.ofRows
private theorem box36647_11_gram700_left_eq : splitChild? row36647Orientation.signs box36647_11_gram700_run88 0 0 5 6 (93327434065063) false = box36647_11_gram700_left := by decide +kernel

private def box36647_11_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram700_run88 0 0 5 6 (93327434065063) true).map Grid.toRows)
private def box36647_11_gram700_right : Option (Grid 11) := box36647_11_gram700_rightRows.map Grid.ofRows
private theorem box36647_11_gram700_right_eq : splitChild? row36647Orientation.signs box36647_11_gram700_run88 0 0 5 6 (93327434065063) true = box36647_11_gram700_right := by decide +kernel

private def box36647_11_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_left.bind (run row36647Orientation.signs 8 0x80737082807287428732324082a642a6a26570834382))).map Grid.toRows)
private def box36647_11_gram701_run0 : Option (Grid 11) := box36647_11_gram701_run0Rows.map Grid.ofRows
private theorem box36647_11_gram701_run0_eq : (box36647_11_gram700_left.bind (run row36647Orientation.signs 8 0x80737082807287428732324082a642a6a26570834382)) = box36647_11_gram701_run0 := by decide +kernel

private def box36647_11_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram701_run0.bind (run row36647Orientation.signs 3 0x807370828072))).map Grid.toRows)
private def box36647_11_gram701_run8 : Option (Grid 11) := box36647_11_gram701_run8Rows.map Grid.ofRows
private theorem box36647_11_gram701_run8_eq : (box36647_11_gram701_run0.bind (run row36647Orientation.signs 3 0x807370828072)) = box36647_11_gram701_run8 := by decide +kernel

private theorem box36647_11_gram701_run : box36647_11_gram700_left.bind (run row36647Orientation.signs 11 0x80737082807287428732324082a642a6a26570834382) = box36647_11_gram701_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x80737082807287428732324082a642a6a26570834382 box36647_11_gram701_run0_eq (box36647_11_gram701_run8_eq)

def box36647_11_gram701 : Tree 11 := .close 11 0x80737082807287428732324082a642a6a26570834382
private theorem box36647_11_gram701_checked : box36647_11_gram701.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram700_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram701_run (by decide +kernel)

private def box36647_11_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram700_right.bind (run row36647Orientation.signs 8 0x8073708280728732324082a9a26570834382))).map Grid.toRows)
private def box36647_11_gram702_run0 : Option (Grid 11) := box36647_11_gram702_run0Rows.map Grid.ofRows
private theorem box36647_11_gram702_run0_eq : (box36647_11_gram700_right.bind (run row36647Orientation.signs 8 0x8073708280728732324082a9a26570834382)) = box36647_11_gram702_run0 := by decide +kernel

private def box36647_11_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram702_run0.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_11_gram702_run8 : Option (Grid 11) := box36647_11_gram702_run8Rows.map Grid.ofRows
private theorem box36647_11_gram702_run8_eq : (box36647_11_gram702_run0.bind (run row36647Orientation.signs 1 0x8073)) = box36647_11_gram702_run8 := by decide +kernel

private theorem box36647_11_gram702_run : box36647_11_gram700_right.bind (run row36647Orientation.signs 9 0x8073708280728732324082a9a26570834382) = box36647_11_gram702_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x8073708280728732324082a9a26570834382 box36647_11_gram702_run0_eq (box36647_11_gram702_run8_eq)

def box36647_11_gram702 : Tree 11 := .close 9 0x8073708280728732324082a9a26570834382
private theorem box36647_11_gram702_checked : box36647_11_gram702.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram700_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram702_run (by decide +kernel)

def box36647_11_gram700 : Tree 11 := .split 95 0x80a943a890a8a08480738742a3427042a961a361804181a9a165615474926372437272a56184a791769186a9986471547492a96186a97496927672a5a16561849864a7917691a96186a9a165618498647154a96186a982a67496a165618498647691a96186a9a1656184986491547154a96186a97496a165618498649542a04292a17691a9614051312086a9a1657694618498647154a0525042a9614051502181a974969276769491542154904142a6a496a4657465a165618495648654 5 6 (93327434065063) box36647_11_gram701 box36647_11_gram702
private theorem box36647_11_gram700_checked : box36647_11_gram700.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram699_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram700_run box36647_11_gram700_left_eq box36647_11_gram700_right_eq box36647_11_gram701_checked box36647_11_gram702_checked

private def box36647_11_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram699_right.bind (run row36647Orientation.signs 8 0x874287323210319782a672a574957165915493a1a7917691a9619561312071954265a1652165956491646154))).map Grid.toRows)
private def box36647_11_gram703_run0 : Option (Grid 11) := box36647_11_gram703_run0Rows.map Grid.ofRows
private theorem box36647_11_gram703_run0_eq : (box36647_11_gram699_right.bind (run row36647Orientation.signs 8 0x874287323210319782a672a574957165915493a1a7917691a9619561312071954265a1652165956491646154)) = box36647_11_gram703_run0 := by decide +kernel

private def box36647_11_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram703_run0.bind (run row36647Orientation.signs 8 0x874287323210319782a672a574957165915493a1a7917691a9619561))).map Grid.toRows)
private def box36647_11_gram703_run8 : Option (Grid 11) := box36647_11_gram703_run8Rows.map Grid.ofRows
private theorem box36647_11_gram703_run8_eq : (box36647_11_gram703_run0.bind (run row36647Orientation.signs 8 0x874287323210319782a672a574957165915493a1a7917691a9619561)) = box36647_11_gram703_run8 := by decide +kernel

private def box36647_11_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram703_run8.bind (run row36647Orientation.signs 6 0x874287323210319782a672a5))).map Grid.toRows)
private def box36647_11_gram703_run16 : Option (Grid 11) := box36647_11_gram703_run16Rows.map Grid.ofRows
private theorem box36647_11_gram703_run16_eq : (box36647_11_gram703_run8.bind (run row36647Orientation.signs 6 0x874287323210319782a672a5)) = box36647_11_gram703_run16 := by decide +kernel

private theorem box36647_11_gram703_run : box36647_11_gram699_right.bind (run row36647Orientation.signs 22 0x874287323210319782a672a574957165915493a1a7917691a9619561312071954265a1652165956491646154) = box36647_11_gram703_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x874287323210319782a672a574957165915493a1a7917691a9619561312071954265a1652165956491646154 box36647_11_gram703_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x874287323210319782a672a574957165915493a1a7917691a9619561 box36647_11_gram703_run8_eq (box36647_11_gram703_run16_eq))

def box36647_11_gram703 : Tree 11 := .close 22 0x874287323210319782a672a574957165915493a1a7917691a9619561312071954265a1652165956491646154
private theorem box36647_11_gram703_checked : box36647_11_gram703.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram699_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram703_run (by decide +kernel)

def box36647_11_gram699 : Tree 11 := .split 16 0x618481a9a9618254615242514051915421545042425121a99864956486549154 4 6 (-186899799350857) box36647_11_gram700 box36647_11_gram703
private theorem box36647_11_gram699_checked : box36647_11_gram699.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram698_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram699_run box36647_11_gram699_left_eq box36647_11_gram699_right_eq box36647_11_gram700_checked box36647_11_gram703_checked

private def box36647_11_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram698_right.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a461849154815461528542425181a921a982a6a465a9649864956486549154a4524251))).map Grid.toRows)
private def box36647_11_gram704_run0 : Option (Grid 11) := box36647_11_gram704_run0Rows.map Grid.ofRows
private theorem box36647_11_gram704_run0_eq : (box36647_11_gram698_right.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a461849154815461528542425181a921a982a6a465a9649864956486549154a4524251)) = box36647_11_gram704_run0 := by decide +kernel

private def box36647_11_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run0.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a461849154815461528542425181a921a982a6))).map Grid.toRows)
private def box36647_11_gram704_run8 : Option (Grid 11) := box36647_11_gram704_run8Rows.map Grid.ofRows
private theorem box36647_11_gram704_run8_eq : (box36647_11_gram704_run0.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a461849154815461528542425181a921a982a6)) = box36647_11_gram704_run8 := by decide +kernel

private def box36647_11_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run8.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a46184))).map Grid.toRows)
private def box36647_11_gram704_run16 : Option (Grid 11) := box36647_11_gram704_run16Rows.map Grid.ofRows
private theorem box36647_11_gram704_run16_eq : (box36647_11_gram704_run8.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a46184)) = box36647_11_gram704_run16 := by decide +kernel

private def box36647_11_gram704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run16.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a961956174519276716576948254915471549562))).map Grid.toRows)
private def box36647_11_gram704_run24 : Option (Grid 11) := box36647_11_gram704_run24Rows.map Grid.ofRows
private theorem box36647_11_gram704_run24_eq : (box36647_11_gram704_run16.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a961956174519276716576948254915471549562)) = box36647_11_gram704_run24 := by decide +kernel

private def box36647_11_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run24.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a9619561))).map Grid.toRows)
private def box36647_11_gram704_run32 : Option (Grid 11) := box36647_11_gram704_run32Rows.map Grid.ofRows
private theorem box36647_11_gram704_run32_eq : (box36647_11_gram704_run24.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a9619561)) = box36647_11_gram704_run32 := by decide +kernel

private def box36647_11_gram704_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run32.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496))).map Grid.toRows)
private def box36647_11_gram704_run40 : Option (Grid 11) := box36647_11_gram704_run40Rows.map Grid.ofRows
private theorem box36647_11_gram704_run40_eq : (box36647_11_gram704_run32.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496)) = box36647_11_gram704_run40 := by decide +kernel

private def box36647_11_gram704_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run40.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a96195617496))).map Grid.toRows)
private def box36647_11_gram704_run48 : Option (Grid 11) := box36647_11_gram704_run48Rows.map Grid.ofRows
private theorem box36647_11_gram704_run48_eq : (box36647_11_gram704_run40.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a96195617496)) = box36647_11_gram704_run48 := by decide +kernel

private def box36647_11_gram704_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run48.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a176919561749691547154769195617496))).map Grid.toRows)
private def box36647_11_gram704_run56 : Option (Grid 11) := box36647_11_gram704_run56Rows.map Grid.ofRows
private theorem box36647_11_gram704_run56_eq : (box36647_11_gram704_run48.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a176919561749691547154769195617496)) = box36647_11_gram704_run56 := by decide +kernel

private def box36647_11_gram704_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run56.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a1))).map Grid.toRows)
private def box36647_11_gram704_run64 : Option (Grid 11) := box36647_11_gram704_run64Rows.map Grid.ofRows
private theorem box36647_11_gram704_run64_eq : (box36647_11_gram704_run56.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a1)) = box36647_11_gram704_run64 := by decide +kernel

private def box36647_11_gram704_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run64.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a1))).map Grid.toRows)
private def box36647_11_gram704_run72 : Option (Grid 11) := box36647_11_gram704_run72Rows.map Grid.ofRows
private theorem box36647_11_gram704_run72_eq : (box36647_11_gram704_run64.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a1)) = box36647_11_gram704_run72 := by decide +kernel

private def box36647_11_gram704_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run72.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051))).map Grid.toRows)
private def box36647_11_gram704_run80 : Option (Grid 11) := box36647_11_gram704_run80Rows.map Grid.ofRows
private theorem box36647_11_gram704_run80_eq : (box36647_11_gram704_run72.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051)) = box36647_11_gram704_run80 := by decide +kernel

private def box36647_11_gram704_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run80.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562))).map Grid.toRows)
private def box36647_11_gram704_run88 : Option (Grid 11) := box36647_11_gram704_run88Rows.map Grid.ofRows
private theorem box36647_11_gram704_run88_eq : (box36647_11_gram704_run80.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562)) = box36647_11_gram704_run88 := by decide +kernel

private def box36647_11_gram704_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run88.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5))).map Grid.toRows)
private def box36647_11_gram704_run96 : Option (Grid 11) := box36647_11_gram704_run96Rows.map Grid.ofRows
private theorem box36647_11_gram704_run96_eq : (box36647_11_gram704_run88.bind (run row36647Orientation.signs 8 0x43a842969276a4757492a3427042504292a17691a9614296927672a5)) = box36647_11_gram704_run96 := by decide +kernel

private def box36647_11_gram704_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_run96.bind (run row36647Orientation.signs 6 0x43a842969276a4757492a342))).map Grid.toRows)
private def box36647_11_gram704_run104 : Option (Grid 11) := box36647_11_gram704_run104Rows.map Grid.ofRows
private theorem box36647_11_gram704_run104_eq : (box36647_11_gram704_run96.bind (run row36647Orientation.signs 6 0x43a842969276a4757492a342)) = box36647_11_gram704_run104 := by decide +kernel

private theorem box36647_11_gram704_run : box36647_11_gram698_right.bind (run row36647Orientation.signs 110 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a461849154815461528542425181a921a982a6a465a9649864956486549154a4524251) = box36647_11_gram704_run104 :=
  run_from_eq row36647Orientation.signs 8 102 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a461849154815461528542425181a921a982a6a465a9649864956486549154a4524251 box36647_11_gram704_run0_eq (run_from_eq row36647Orientation.signs 8 94 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a461849154815461528542425181a921a982a6 box36647_11_gram704_run8_eq (run_from_eq row36647Orientation.signs 8 86 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a46184 box36647_11_gram704_run16_eq (run_from_eq row36647Orientation.signs 8 78 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a961956174519276716576948254915471549562 box36647_11_gram704_run24_eq (run_from_eq row36647Orientation.signs 8 70 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a9619561 box36647_11_gram704_run32_eq (run_from_eq row36647Orientation.signs 8 62 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496 box36647_11_gram704_run40_eq (run_from_eq row36647Orientation.signs 8 54 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a96195617496 box36647_11_gram704_run48_eq (run_from_eq row36647Orientation.signs 8 46 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a176919561749691547154769195617496 box36647_11_gram704_run56_eq (run_from_eq row36647Orientation.signs 8 38 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a1 box36647_11_gram704_run64_eq (run_from_eq row36647Orientation.signs 8 30 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a1 box36647_11_gram704_run72_eq (run_from_eq row36647Orientation.signs 8 22 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051 box36647_11_gram704_run80_eq (run_from_eq row36647Orientation.signs 8 14 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562 box36647_11_gram704_run88_eq (run_from_eq row36647Orientation.signs 8 6 0x43a842969276a4757492a3427042504292a17691a9614296927672a5 box36647_11_gram704_run96_eq (box36647_11_gram704_run104_eq)))))))))))))

private def box36647_11_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram704_run104 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram704_left : Option (Grid 11) := box36647_11_gram704_leftRows.map Grid.ofRows
private theorem box36647_11_gram704_left_eq : splitChild? row36647Orientation.signs box36647_11_gram704_run104 0 0 4 6 (-186899799350857) false = box36647_11_gram704_left := by decide +kernel

private def box36647_11_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram704_run104 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram704_right : Option (Grid 11) := box36647_11_gram704_rightRows.map Grid.ofRows
private theorem box36647_11_gram704_right_eq : splitChild? row36647Orientation.signs box36647_11_gram704_run104 0 0 4 6 (-186899799350857) true = box36647_11_gram704_right := by decide +kernel

private def box36647_11_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_left.bind (run row36647Orientation.signs 8 0x4287749676948273748287428732324043a842a6a496a34240513270))).map Grid.toRows)
private def box36647_11_gram705_run0 : Option (Grid 11) := box36647_11_gram705_run0Rows.map Grid.ofRows
private theorem box36647_11_gram705_run0_eq : (box36647_11_gram704_left.bind (run row36647Orientation.signs 8 0x4287749676948273748287428732324043a842a6a496a34240513270)) = box36647_11_gram705_run0 := by decide +kernel

private def box36647_11_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram705_run0.bind (run row36647Orientation.signs 6 0x428774967694827374828742))).map Grid.toRows)
private def box36647_11_gram705_run8 : Option (Grid 11) := box36647_11_gram705_run8Rows.map Grid.ofRows
private theorem box36647_11_gram705_run8_eq : (box36647_11_gram705_run0.bind (run row36647Orientation.signs 6 0x428774967694827374828742)) = box36647_11_gram705_run8 := by decide +kernel

private theorem box36647_11_gram705_run : box36647_11_gram704_left.bind (run row36647Orientation.signs 14 0x4287749676948273748287428732324043a842a6a496a34240513270) = box36647_11_gram705_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x4287749676948273748287428732324043a842a6a496a34240513270 box36647_11_gram705_run0_eq (box36647_11_gram705_run8_eq)

def box36647_11_gram705 : Tree 11 := .close 14 0x4287749676948273748287428732324043a842a6a496a34240513270
private theorem box36647_11_gram705_checked : box36647_11_gram705.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram704_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram705_run (by decide +kernel)

private def box36647_11_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram704_right.bind (run row36647Orientation.signs 8 0x2084408382738073438270828742873240515021324043a842a621656184807374928742a342704240513270))).map Grid.toRows)
private def box36647_11_gram706_run0 : Option (Grid 11) := box36647_11_gram706_run0Rows.map Grid.ofRows
private theorem box36647_11_gram706_run0_eq : (box36647_11_gram704_right.bind (run row36647Orientation.signs 8 0x2084408382738073438270828742873240515021324043a842a621656184807374928742a342704240513270)) = box36647_11_gram706_run0 := by decide +kernel

private def box36647_11_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram706_run0.bind (run row36647Orientation.signs 8 0x2084408382738073438270828742873240515021324043a842a62165))).map Grid.toRows)
private def box36647_11_gram706_run8 : Option (Grid 11) := box36647_11_gram706_run8Rows.map Grid.ofRows
private theorem box36647_11_gram706_run8_eq : (box36647_11_gram706_run0.bind (run row36647Orientation.signs 8 0x2084408382738073438270828742873240515021324043a842a62165)) = box36647_11_gram706_run8 := by decide +kernel

private def box36647_11_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram706_run8.bind (run row36647Orientation.signs 6 0x208440838273807343827082))).map Grid.toRows)
private def box36647_11_gram706_run16 : Option (Grid 11) := box36647_11_gram706_run16Rows.map Grid.ofRows
private theorem box36647_11_gram706_run16_eq : (box36647_11_gram706_run8.bind (run row36647Orientation.signs 6 0x208440838273807343827082)) = box36647_11_gram706_run16 := by decide +kernel

private theorem box36647_11_gram706_run : box36647_11_gram704_right.bind (run row36647Orientation.signs 22 0x2084408382738073438270828742873240515021324043a842a621656184807374928742a342704240513270) = box36647_11_gram706_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x2084408382738073438270828742873240515021324043a842a621656184807374928742a342704240513270 box36647_11_gram706_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x2084408382738073438270828742873240515021324043a842a62165 box36647_11_gram706_run8_eq (box36647_11_gram706_run16_eq))

def box36647_11_gram706 : Tree 11 := .close 22 0x2084408382738073438270828742873240515021324043a842a621656184807374928742a342704240513270
private theorem box36647_11_gram706_checked : box36647_11_gram706.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram704_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram706_run (by decide +kernel)

def box36647_11_gram704 : Tree 11 := .split 110 0x43a842969276a4757492a3427042504292a17691a9614296927672a5a475a765769491547154749243729562927672a592a1a7917691a96195614051749642969276915471549562504292a17691a9619561749642969154715492a17691956174969154715476919561749691547154956292a17691a9619561749691547154956292a17691a96195617496927691547154956292a17691a96195617451927671657694825491547154956261529561745142517165216592a461849154815461528542425181a921a982a6a465a9649864956486549154a4524251 4 6 (-186899799350857) box36647_11_gram705 box36647_11_gram706
private theorem box36647_11_gram704_checked : box36647_11_gram704.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram698_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram704_run box36647_11_gram704_left_eq box36647_11_gram704_right_eq box36647_11_gram705_checked box36647_11_gram706_checked

def box36647_11_gram698 : Tree 11 := .split 7 0x21a9a964915442a6a465a2659564 4 5 (112041907122222) box36647_11_gram699 box36647_11_gram704
private theorem box36647_11_gram698_checked : box36647_11_gram698.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram688_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram698_run box36647_11_gram698_left_eq box36647_11_gram698_right_eq box36647_11_gram699_checked box36647_11_gram704_checked

def box36647_11_gram688 : Tree 11 := .split 1 0xa496 5 6 (87089276379343) box36647_11_gram689 box36647_11_gram698
private theorem box36647_11_gram688_checked : box36647_11_gram688.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram687_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram688_run box36647_11_gram688_left_eq box36647_11_gram688_right_eq box36647_11_gram689_checked box36647_11_gram698_checked

private theorem box36647_11_gram707_run : box36647_11_gram687_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram687_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram687_right

private def box36647_11_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram687_right 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram707_left : Option (Grid 11) := box36647_11_gram707_leftRows.map Grid.ofRows
private theorem box36647_11_gram707_left_eq : splitChild? row36647Orientation.signs box36647_11_gram687_right 0 0 5 6 (87089276379343) false = box36647_11_gram707_left := by decide +kernel

private def box36647_11_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram687_right 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram707_right : Option (Grid 11) := box36647_11_gram707_rightRows.map Grid.ofRows
private theorem box36647_11_gram707_right_eq : splitChild? row36647Orientation.signs box36647_11_gram687_right 0 0 5 6 (87089276379343) true = box36647_11_gram707_right := by decide +kernel

private def box36647_11_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram707_left.bind (run row36647Orientation.signs 8 0x654242512154425142a621a6615221a661949154a465a2659564))).map Grid.toRows)
private def box36647_11_gram708_run0 : Option (Grid 11) := box36647_11_gram708_run0Rows.map Grid.ofRows
private theorem box36647_11_gram708_run0_eq : (box36647_11_gram707_left.bind (run row36647Orientation.signs 8 0x654242512154425142a621a6615221a661949154a465a2659564)) = box36647_11_gram708_run0 := by decide +kernel

private def box36647_11_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram708_run0.bind (run row36647Orientation.signs 5 0x654242512154425142a6))).map Grid.toRows)
private def box36647_11_gram708_run8 : Option (Grid 11) := box36647_11_gram708_run8Rows.map Grid.ofRows
private theorem box36647_11_gram708_run8_eq : (box36647_11_gram708_run0.bind (run row36647Orientation.signs 5 0x654242512154425142a6)) = box36647_11_gram708_run8 := by decide +kernel

private theorem box36647_11_gram708_run : box36647_11_gram707_left.bind (run row36647Orientation.signs 13 0x654242512154425142a621a6615221a661949154a465a2659564) = box36647_11_gram708_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x654242512154425142a621a6615221a661949154a465a2659564 box36647_11_gram708_run0_eq (box36647_11_gram708_run8_eq)

def box36647_11_gram708 : Tree 11 := .close 13 0x654242512154425142a621a6615221a661949154a465a2659564
private theorem box36647_11_gram708_checked : box36647_11_gram708.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram707_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram708_run (by decide +kernel)

private def box36647_11_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram707_right.bind (run row36647Orientation.signs 8 0x654242512154425121a9a964915442a6a465a2659564))).map Grid.toRows)
private def box36647_11_gram709_run0 : Option (Grid 11) := box36647_11_gram709_run0Rows.map Grid.ofRows
private theorem box36647_11_gram709_run0_eq : (box36647_11_gram707_right.bind (run row36647Orientation.signs 8 0x654242512154425121a9a964915442a6a465a2659564)) = box36647_11_gram709_run0 := by decide +kernel

private def box36647_11_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram709_run0.bind (run row36647Orientation.signs 3 0x654242512154))).map Grid.toRows)
private def box36647_11_gram709_run8 : Option (Grid 11) := box36647_11_gram709_run8Rows.map Grid.ofRows
private theorem box36647_11_gram709_run8_eq : (box36647_11_gram709_run0.bind (run row36647Orientation.signs 3 0x654242512154)) = box36647_11_gram709_run8 := by decide +kernel

private theorem box36647_11_gram709_run : box36647_11_gram707_right.bind (run row36647Orientation.signs 11 0x654242512154425121a9a964915442a6a465a2659564) = box36647_11_gram709_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x654242512154425121a9a964915442a6a465a2659564 box36647_11_gram709_run0_eq (box36647_11_gram709_run8_eq)

def box36647_11_gram709 : Tree 11 := .close 11 0x654242512154425121a9a964915442a6a465a2659564
private theorem box36647_11_gram709_checked : box36647_11_gram709.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram707_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram709_run (by decide +kernel)

def box36647_11_gram707 : Tree 11 := .split 0 0x0 5 6 (87089276379343) box36647_11_gram708 box36647_11_gram709
private theorem box36647_11_gram707_checked : box36647_11_gram707.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram687_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram707_run box36647_11_gram707_left_eq box36647_11_gram707_right_eq box36647_11_gram708_checked box36647_11_gram709_checked

def box36647_11_gram687 : Tree 11 := .split 0 0x0 4 6 (-174423483979418) box36647_11_gram688 box36647_11_gram707
theorem box36647_11_gram687_checked : box36647_11_gram687.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram686_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram687_run box36647_11_gram687_left_eq box36647_11_gram687_right_eq box36647_11_gram688_checked box36647_11_gram707_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
