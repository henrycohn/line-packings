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
private def box36647_11_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram649_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_11_gram667_run0 : Option (Grid 11) := box36647_11_gram667_run0Rows.map Grid.ofRows
private theorem box36647_11_gram667_run0_eq : (box36647_11_gram649_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_11_gram667_run0 := by decide +kernel

private theorem box36647_11_gram667_run : box36647_11_gram649_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_11_gram667_run0 :=
  box36647_11_gram667_run0_eq

private def box36647_11_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram667_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram667_left : Option (Grid 11) := box36647_11_gram667_leftRows.map Grid.ofRows
private theorem box36647_11_gram667_left_eq : splitChild? row36647Orientation.signs box36647_11_gram667_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram667_left := by decide +kernel

private def box36647_11_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram667_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram667_right : Option (Grid 11) := box36647_11_gram667_rightRows.map Grid.ofRows
private theorem box36647_11_gram667_right_eq : splitChild? row36647Orientation.signs box36647_11_gram667_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram667_right := by decide +kernel

private def box36647_11_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram667_left.bind (run row36647Orientation.signs 5 0x81a9a964a49698648654))).map Grid.toRows)
private def box36647_11_gram668_run0 : Option (Grid 11) := box36647_11_gram668_run0Rows.map Grid.ofRows
private theorem box36647_11_gram668_run0_eq : (box36647_11_gram667_left.bind (run row36647Orientation.signs 5 0x81a9a964a49698648654)) = box36647_11_gram668_run0 := by decide +kernel

private theorem box36647_11_gram668_run : box36647_11_gram667_left.bind (run row36647Orientation.signs 5 0x81a9a964a49698648654) = box36647_11_gram668_run0 :=
  box36647_11_gram668_run0_eq

private def box36647_11_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram668_run0 0 0 4 5 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram668_left : Option (Grid 11) := box36647_11_gram668_leftRows.map Grid.ofRows
private theorem box36647_11_gram668_left_eq : splitChild? row36647Orientation.signs box36647_11_gram668_run0 0 0 4 5 (136994537865100) false = box36647_11_gram668_left := by decide +kernel

private def box36647_11_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram668_run0 0 0 4 5 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram668_right : Option (Grid 11) := box36647_11_gram668_rightRows.map Grid.ofRows
private theorem box36647_11_gram668_right_eq : splitChild? row36647Orientation.signs box36647_11_gram668_run0 0 0 4 5 (136994537865100) true = box36647_11_gram668_right := by decide +kernel

private def box36647_11_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram668_left.bind (run row36647Orientation.signs 8 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a921a66152a96121a66152405121a66184615281a942a621a66184986486549154))).map Grid.toRows)
private def box36647_11_gram669_run0 : Option (Grid 11) := box36647_11_gram669_run0Rows.map Grid.ofRows
private theorem box36647_11_gram669_run0_eq : (box36647_11_gram668_left.bind (run row36647Orientation.signs 8 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a921a66152a96121a66152405121a66184615281a942a621a66184986486549154)) = box36647_11_gram669_run0 := by decide +kernel

private def box36647_11_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram669_run0.bind (run row36647Orientation.signs 8 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a921a66152a96121a66152405121a66184))).map Grid.toRows)
private def box36647_11_gram669_run8 : Option (Grid 11) := box36647_11_gram669_run8Rows.map Grid.ofRows
private theorem box36647_11_gram669_run8_eq : (box36647_11_gram669_run0.bind (run row36647Orientation.signs 8 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a921a66152a96121a66152405121a66184)) = box36647_11_gram669_run8 := by decide +kernel

private def box36647_11_gram669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram669_run8.bind (run row36647Orientation.signs 8 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a9))).map Grid.toRows)
private def box36647_11_gram669_run16 : Option (Grid 11) := box36647_11_gram669_run16Rows.map Grid.ofRows
private theorem box36647_11_gram669_run16_eq : (box36647_11_gram669_run8.bind (run row36647Orientation.signs 8 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a9)) = box36647_11_gram669_run16 := by decide +kernel

private def box36647_11_gram669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram669_run16.bind (run row36647Orientation.signs 8 0x825442512154425121a6618481a9a9616184615281a921a6))).map Grid.toRows)
private def box36647_11_gram669_run24 : Option (Grid 11) := box36647_11_gram669_run24Rows.map Grid.ofRows
private theorem box36647_11_gram669_run24_eq : (box36647_11_gram669_run16.bind (run row36647Orientation.signs 8 0x825442512154425121a6618481a9a9616184615281a921a6)) = box36647_11_gram669_run24 := by decide +kernel

private def box36647_11_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram669_run24.bind (run row36647Orientation.signs 4 0x8254425121544251))).map Grid.toRows)
private def box36647_11_gram669_run32 : Option (Grid 11) := box36647_11_gram669_run32Rows.map Grid.ofRows
private theorem box36647_11_gram669_run32_eq : (box36647_11_gram669_run24.bind (run row36647Orientation.signs 4 0x8254425121544251)) = box36647_11_gram669_run32 := by decide +kernel

private theorem box36647_11_gram669_run : box36647_11_gram668_left.bind (run row36647Orientation.signs 36 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a921a66152a96121a66152405121a66184615281a942a621a66184986486549154) = box36647_11_gram669_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a921a66152a96121a66152405121a66184615281a942a621a66184986486549154 box36647_11_gram669_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a921a66152a96121a66152405121a66184 box36647_11_gram669_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a9 box36647_11_gram669_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x825442512154425121a6618481a9a9616184615281a921a6 box36647_11_gram669_run24_eq (box36647_11_gram669_run32_eq))))

private def box36647_11_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram669_run32 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram669_left : Option (Grid 11) := box36647_11_gram669_leftRows.map Grid.ofRows
private theorem box36647_11_gram669_left_eq : splitChild? row36647Orientation.signs box36647_11_gram669_run32 0 0 4 6 (-186899799350857) false = box36647_11_gram669_left := by decide +kernel

private def box36647_11_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram669_run32 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram669_right : Option (Grid 11) := box36647_11_gram669_rightRows.map Grid.ofRows
private theorem box36647_11_gram669_right_eq : splitChild? row36647Orientation.signs box36647_11_gram669_run32 0 0 4 6 (-186899799350857) true = box36647_11_gram669_right := by decide +kernel

private def box36647_11_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram669_left.bind (run row36647Orientation.signs 8 0x95a6a96161849154a052504281a9a496a964986495648654))).map Grid.toRows)
private def box36647_11_gram670_run0 : Option (Grid 11) := box36647_11_gram670_run0Rows.map Grid.ofRows
private theorem box36647_11_gram670_run0_eq : (box36647_11_gram669_left.bind (run row36647Orientation.signs 8 0x95a6a96161849154a052504281a9a496a964986495648654)) = box36647_11_gram670_run0 := by decide +kernel

private def box36647_11_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram670_run0.bind (run row36647Orientation.signs 4 0x95a6a96161849154))).map Grid.toRows)
private def box36647_11_gram670_run8 : Option (Grid 11) := box36647_11_gram670_run8Rows.map Grid.ofRows
private theorem box36647_11_gram670_run8_eq : (box36647_11_gram670_run0.bind (run row36647Orientation.signs 4 0x95a6a96161849154)) = box36647_11_gram670_run8 := by decide +kernel

private theorem box36647_11_gram670_run : box36647_11_gram669_left.bind (run row36647Orientation.signs 12 0x95a6a96161849154a052504281a9a496a964986495648654) = box36647_11_gram670_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x95a6a96161849154a052504281a9a496a964986495648654 box36647_11_gram670_run0_eq (box36647_11_gram670_run8_eq)

private def box36647_11_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram670_run8 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram670_left : Option (Grid 11) := box36647_11_gram670_leftRows.map Grid.ofRows
private theorem box36647_11_gram670_left_eq : splitChild? row36647Orientation.signs box36647_11_gram670_run8 0 0 5 6 (62136645636465) false = box36647_11_gram670_left := by decide +kernel

private def box36647_11_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram670_run8 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram670_right : Option (Grid 11) := box36647_11_gram670_rightRows.map Grid.ofRows
private theorem box36647_11_gram670_right_eq : splitChild? row36647Orientation.signs box36647_11_gram670_run8 0 0 5 6 (62136645636465) true = box36647_11_gram670_right := by decide +kernel

private def box36647_11_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram670_left.bind (run row36647Orientation.signs 8 0x86a992a6a9615021a265216561546152))).map Grid.toRows)
private def box36647_11_gram671_run0 : Option (Grid 11) := box36647_11_gram671_run0Rows.map Grid.ofRows
private theorem box36647_11_gram671_run0_eq : (box36647_11_gram670_left.bind (run row36647Orientation.signs 8 0x86a992a6a9615021a265216561546152)) = box36647_11_gram671_run0 := by decide +kernel

private theorem box36647_11_gram671_run : box36647_11_gram670_left.bind (run row36647Orientation.signs 8 0x86a992a6a9615021a265216561546152) = box36647_11_gram671_run0 :=
  box36647_11_gram671_run0_eq

private def box36647_11_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram671_run0 0 0 4 5 (130756380179380) false).map Grid.toRows)
private def box36647_11_gram671_left : Option (Grid 11) := box36647_11_gram671_leftRows.map Grid.ofRows
private theorem box36647_11_gram671_left_eq : splitChild? row36647Orientation.signs box36647_11_gram671_run0 0 0 4 5 (130756380179380) false = box36647_11_gram671_left := by decide +kernel

private def box36647_11_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram671_run0 0 0 4 5 (130756380179380) true).map Grid.toRows)
private def box36647_11_gram671_right : Option (Grid 11) := box36647_11_gram671_rightRows.map Grid.ofRows
private theorem box36647_11_gram671_right_eq : splitChild? row36647Orientation.signs box36647_11_gram671_run0 0 0 4 5 (130756380179380) true = box36647_11_gram671_right := by decide +kernel

private def box36647_11_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram671_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a674925042a9614051502174954265a165216598649564825461544251))).map Grid.toRows)
private def box36647_11_gram672_run0 : Option (Grid 11) := box36647_11_gram672_run0Rows.map Grid.ofRows
private theorem box36647_11_gram672_run0_eq : (box36647_11_gram671_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a674925042a9614051502174954265a165216598649564825461544251)) = box36647_11_gram672_run0 := by decide +kernel

private def box36647_11_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram672_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a674925042a961405150217495))).map Grid.toRows)
private def box36647_11_gram672_run8 : Option (Grid 11) := box36647_11_gram672_run8Rows.map Grid.ofRows
private theorem box36647_11_gram672_run8_eq : (box36647_11_gram672_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a674925042a961405150217495)) = box36647_11_gram672_run8 := by decide +kernel

private def box36647_11_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram672_run8.bind (run row36647Orientation.signs 5 0x80738742804270424051))).map Grid.toRows)
private def box36647_11_gram672_run16 : Option (Grid 11) := box36647_11_gram672_run16Rows.map Grid.ofRows
private theorem box36647_11_gram672_run16_eq : (box36647_11_gram672_run8.bind (run row36647Orientation.signs 5 0x80738742804270424051)) = box36647_11_gram672_run16 := by decide +kernel

private theorem box36647_11_gram672_run : box36647_11_gram671_left.bind (run row36647Orientation.signs 21 0x8073874280427042405182a992a674925042a9614051502174954265a165216598649564825461544251) = box36647_11_gram672_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x8073874280427042405182a992a674925042a9614051502174954265a165216598649564825461544251 box36647_11_gram672_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x8073874280427042405182a992a674925042a961405150217495 box36647_11_gram672_run8_eq (box36647_11_gram672_run16_eq))

def box36647_11_gram672 : Tree 11 := .close 21 0x8073874280427042405182a992a674925042a9614051502174954265a165216598649564825461544251
private theorem box36647_11_gram672_checked : box36647_11_gram672.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram671_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram672_run (by decide +kernel)

private def box36647_11_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram671_right.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6986470838792749280425042a9614051502186a982a974954265a165216598649564825491546154504242514051))).map Grid.toRows)
private def box36647_11_gram673_run0 : Option (Grid 11) := box36647_11_gram673_run0Rows.map Grid.ofRows
private theorem box36647_11_gram673_run0_eq : (box36647_11_gram671_right.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6986470838792749280425042a9614051502186a982a974954265a165216598649564825491546154504242514051)) = box36647_11_gram673_run0 := by decide +kernel

private def box36647_11_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram673_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6986470838792749280425042a9614051502186a982a974954265a1652165))).map Grid.toRows)
private def box36647_11_gram673_run8 : Option (Grid 11) := box36647_11_gram673_run8Rows.map Grid.ofRows
private theorem box36647_11_gram673_run8_eq : (box36647_11_gram673_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6986470838792749280425042a9614051502186a982a974954265a1652165)) = box36647_11_gram673_run8 := by decide +kernel

private def box36647_11_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram673_run8.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6986470838792749280425042a961))).map Grid.toRows)
private def box36647_11_gram673_run16 : Option (Grid 11) := box36647_11_gram673_run16Rows.map Grid.ofRows
private theorem box36647_11_gram673_run16_eq : (box36647_11_gram673_run8.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6986470838792749280425042a961)) = box36647_11_gram673_run16 := by decide +kernel

private def box36647_11_gram673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram673_run16.bind (run row36647Orientation.signs 6 0x8073874280427042405182a9))).map Grid.toRows)
private def box36647_11_gram673_run24 : Option (Grid 11) := box36647_11_gram673_run24Rows.map Grid.ofRows
private theorem box36647_11_gram673_run24_eq : (box36647_11_gram673_run16.bind (run row36647Orientation.signs 6 0x8073874280427042405182a9)) = box36647_11_gram673_run24 := by decide +kernel

private theorem box36647_11_gram673_run : box36647_11_gram671_right.bind (run row36647Orientation.signs 30 0x8073874280427042405182a992a6986470838792749280425042a9614051502186a982a974954265a165216598649564825491546154504242514051) = box36647_11_gram673_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x8073874280427042405182a992a6986470838792749280425042a9614051502186a982a974954265a165216598649564825491546154504242514051 box36647_11_gram673_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x8073874280427042405182a992a6986470838792749280425042a9614051502186a982a974954265a1652165 box36647_11_gram673_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x8073874280427042405182a992a6986470838792749280425042a961 box36647_11_gram673_run16_eq (box36647_11_gram673_run24_eq)))

def box36647_11_gram673 : Tree 11 := .close 30 0x8073874280427042405182a992a6986470838792749280425042a9614051502186a982a974954265a165216598649564825491546154504242514051
private theorem box36647_11_gram673_checked : box36647_11_gram673.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram671_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram673_run (by decide +kernel)

def box36647_11_gram671 : Tree 11 := .split 8 0x86a992a6a9615021a265216561546152 4 5 (130756380179380) box36647_11_gram672 box36647_11_gram673
private theorem box36647_11_gram671_checked : box36647_11_gram671.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram670_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram671_run box36647_11_gram671_left_eq box36647_11_gram671_right_eq box36647_11_gram672_checked box36647_11_gram673_checked

private def box36647_11_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram670_right.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961405186a981a974967694915471545042a96142a6a4657465a265956486546152))).map Grid.toRows)
private def box36647_11_gram674_run0 : Option (Grid 11) := box36647_11_gram674_run0Rows.map Grid.ofRows
private theorem box36647_11_gram674_run0_eq : (box36647_11_gram670_right.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961405186a981a974967694915471545042a96142a6a4657465a265956486546152)) = box36647_11_gram674_run0 := by decide +kernel

private def box36647_11_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram674_run0.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961405186a981a974967694915471545042))).map Grid.toRows)
private def box36647_11_gram674_run8 : Option (Grid 11) := box36647_11_gram674_run8Rows.map Grid.ofRows
private theorem box36647_11_gram674_run8_eq : (box36647_11_gram674_run0.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961405186a981a974967694915471545042)) = box36647_11_gram674_run8 := by decide +kernel

private def box36647_11_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram674_run8.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961))).map Grid.toRows)
private def box36647_11_gram674_run16 : Option (Grid 11) := box36647_11_gram674_run16Rows.map Grid.ofRows
private theorem box36647_11_gram674_run16_eq : (box36647_11_gram674_run8.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961)) = box36647_11_gram674_run16 := by decide +kernel

private def box36647_11_gram674_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram674_run16.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6))).map Grid.toRows)
private def box36647_11_gram674_run24 : Option (Grid 11) := box36647_11_gram674_run24Rows.map Grid.ofRows
private theorem box36647_11_gram674_run24_eq : (box36647_11_gram674_run16.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6)) = box36647_11_gram674_run24 := by decide +kernel

private def box36647_11_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram674_run24.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a6))).map Grid.toRows)
private def box36647_11_gram674_run32 : Option (Grid 11) := box36647_11_gram674_run32Rows.map Grid.ofRows
private theorem box36647_11_gram674_run32_eq : (box36647_11_gram674_run24.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5708380737492874280427042a79182a6)) = box36647_11_gram674_run32 := by decide +kernel

private def box36647_11_gram674_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram674_run32.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5))).map Grid.toRows)
private def box36647_11_gram674_run40 : Option (Grid 11) := box36647_11_gram674_run40Rows.map Grid.ofRows
private theorem box36647_11_gram674_run40_eq : (box36647_11_gram674_run32.bind (run row36647Orientation.signs 8 0x807380728742704287323270824040a872a5)) = box36647_11_gram674_run40 := by decide +kernel

private def box36647_11_gram674_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram674_run40.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_11_gram674_run48 : Option (Grid 11) := box36647_11_gram674_run48Rows.map Grid.ofRows
private theorem box36647_11_gram674_run48_eq : (box36647_11_gram674_run40.bind (run row36647Orientation.signs 1 0x8073)) = box36647_11_gram674_run48 := by decide +kernel

private theorem box36647_11_gram674_run : box36647_11_gram670_right.bind (run row36647Orientation.signs 49 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961405186a981a974967694915471545042a96142a6a4657465a265956486546152) = box36647_11_gram674_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961405186a981a974967694915471545042a96142a6a4657465a265956486546152 box36647_11_gram674_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961405186a981a974967694915471545042 box36647_11_gram674_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961 box36647_11_gram674_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6 box36647_11_gram674_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x807380728742704287323270824040a872a5708380737492874280427042a79182a6 box36647_11_gram674_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x807380728742704287323270824040a872a5 box36647_11_gram674_run40_eq (box36647_11_gram674_run48_eq))))))

def box36647_11_gram674 : Tree 11 := .close 49 0x807380728742704287323270824040a872a5708380737492874280427042a79182a672a571547492a791a96186a980a992a6749690a4618498647154a0427691a961405186a981a974967694915471545042a96142a6a4657465a265956486546152
private theorem box36647_11_gram674_checked : box36647_11_gram674.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram670_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram674_run (by decide +kernel)

def box36647_11_gram670 : Tree 11 := .split 12 0x95a6a96161849154a052504281a9a496a964986495648654 5 6 (62136645636465) box36647_11_gram671 box36647_11_gram674
private theorem box36647_11_gram670_checked : box36647_11_gram670.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram669_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram670_run box36647_11_gram670_left_eq box36647_11_gram670_right_eq box36647_11_gram671_checked box36647_11_gram674_checked

private def box36647_11_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram669_right.bind (run row36647Orientation.signs 6 0xa961915442a6986495646154))).map Grid.toRows)
private def box36647_11_gram675_run0 : Option (Grid 11) := box36647_11_gram675_run0Rows.map Grid.ofRows
private theorem box36647_11_gram675_run0_eq : (box36647_11_gram669_right.bind (run row36647Orientation.signs 6 0xa961915442a6986495646154)) = box36647_11_gram675_run0 := by decide +kernel

private theorem box36647_11_gram675_run : box36647_11_gram669_right.bind (run row36647Orientation.signs 6 0xa961915442a6986495646154) = box36647_11_gram675_run0 :=
  box36647_11_gram675_run0_eq

private def box36647_11_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram675_run0 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram675_left : Option (Grid 11) := box36647_11_gram675_leftRows.map Grid.ofRows
private theorem box36647_11_gram675_left_eq : splitChild? row36647Orientation.signs box36647_11_gram675_run0 0 0 5 6 (62136645636465) false = box36647_11_gram675_left := by decide +kernel

private def box36647_11_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram675_run0 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram675_right : Option (Grid 11) := box36647_11_gram675_rightRows.map Grid.ofRows
private theorem box36647_11_gram675_right_eq : splitChild? row36647Orientation.signs box36647_11_gram675_run0 0 0 5 6 (62136645636465) true = box36647_11_gram675_right := by decide +kernel

private def box36647_11_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram675_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a674925042a9614051502192a6a2654265216561546152))).map Grid.toRows)
private def box36647_11_gram676_run0 : Option (Grid 11) := box36647_11_gram676_run0Rows.map Grid.ofRows
private theorem box36647_11_gram676_run0_eq : (box36647_11_gram675_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a674925042a9614051502192a6a2654265216561546152)) = box36647_11_gram676_run0 := by decide +kernel

private def box36647_11_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram676_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a674925042a961))).map Grid.toRows)
private def box36647_11_gram676_run8 : Option (Grid 11) := box36647_11_gram676_run8Rows.map Grid.ofRows
private theorem box36647_11_gram676_run8_eq : (box36647_11_gram676_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a674925042a961)) = box36647_11_gram676_run8 := by decide +kernel

private def box36647_11_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram676_run8.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_11_gram676_run16 : Option (Grid 11) := box36647_11_gram676_run16Rows.map Grid.ofRows
private theorem box36647_11_gram676_run16_eq : (box36647_11_gram676_run8.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_11_gram676_run16 := by decide +kernel

private theorem box36647_11_gram676_run : box36647_11_gram675_left.bind (run row36647Orientation.signs 18 0x8073874280427042405182a992a674925042a9614051502192a6a2654265216561546152) = box36647_11_gram676_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x8073874280427042405182a992a674925042a9614051502192a6a2654265216561546152 box36647_11_gram676_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x8073874280427042405182a992a674925042a961 box36647_11_gram676_run8_eq (box36647_11_gram676_run16_eq))

def box36647_11_gram676 : Tree 11 := .close 18 0x8073874280427042405182a992a674925042a9614051502192a6a2654265216561546152
private theorem box36647_11_gram676_checked : box36647_11_gram676.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram675_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram676_run (by decide +kernel)

private def box36647_11_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram675_right.bind (run row36647Orientation.signs 8 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a96174514051502192a674957195a465a2654265a16571652165956491646154a0626152))).map Grid.toRows)
private def box36647_11_gram677_run0 : Option (Grid 11) := box36647_11_gram677_run0Rows.map Grid.ofRows
private theorem box36647_11_gram677_run0_eq : (box36647_11_gram675_right.bind (run row36647Orientation.signs 8 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a96174514051502192a674957195a465a2654265a16571652165956491646154a0626152)) = box36647_11_gram677_run0 := by decide +kernel

private def box36647_11_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram677_run0.bind (run row36647Orientation.signs 8 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a96174514051502192a674957195a465a2654265))).map Grid.toRows)
private def box36647_11_gram677_run8 : Option (Grid 11) := box36647_11_gram677_run8Rows.map Grid.ofRows
private theorem box36647_11_gram677_run8_eq : (box36647_11_gram677_run0.bind (run row36647Orientation.signs 8 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a96174514051502192a674957195a465a2654265)) = box36647_11_gram677_run8 := by decide +kernel

private def box36647_11_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram677_run8.bind (run row36647Orientation.signs 8 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a9617451))).map Grid.toRows)
private def box36647_11_gram677_run16 : Option (Grid 11) := box36647_11_gram677_run16Rows.map Grid.ofRows
private theorem box36647_11_gram677_run16_eq : (box36647_11_gram677_run8.bind (run row36647Orientation.signs 8 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a9617451)) = box36647_11_gram677_run16 := by decide +kernel

private def box36647_11_gram677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram677_run16.bind (run row36647Orientation.signs 8 0xa075a084708380738742a042804270425042a791405182a9))).map Grid.toRows)
private def box36647_11_gram677_run24 : Option (Grid 11) := box36647_11_gram677_run24Rows.map Grid.ofRows
private theorem box36647_11_gram677_run24_eq : (box36647_11_gram677_run16.bind (run row36647Orientation.signs 8 0xa075a084708380738742a042804270425042a791405182a9)) = box36647_11_gram677_run24 := by decide +kernel

private def box36647_11_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram677_run24.bind (run row36647Orientation.signs 4 0xa075a08470838073))).map Grid.toRows)
private def box36647_11_gram677_run32 : Option (Grid 11) := box36647_11_gram677_run32Rows.map Grid.ofRows
private theorem box36647_11_gram677_run32_eq : (box36647_11_gram677_run24.bind (run row36647Orientation.signs 4 0xa075a08470838073)) = box36647_11_gram677_run32 := by decide +kernel

private theorem box36647_11_gram677_run : box36647_11_gram675_right.bind (run row36647Orientation.signs 36 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a96174514051502192a674957195a465a2654265a16571652165956491646154a0626152) = box36647_11_gram677_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a96174514051502192a674957195a465a2654265a16571652165956491646154a0626152 box36647_11_gram677_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a96174514051502192a674957195a465a2654265 box36647_11_gram677_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a9617451 box36647_11_gram677_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa075a084708380738742a042804270425042a791405182a9 box36647_11_gram677_run24_eq (box36647_11_gram677_run32_eq))))

def box36647_11_gram677 : Tree 11 := .close 36 0xa075a084708380738742a042804270425042a791405182a992a672a5715474925042a791a96174514051502192a674957195a465a2654265a16571652165956491646154a0626152
private theorem box36647_11_gram677_checked : box36647_11_gram677.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram675_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram677_run (by decide +kernel)

def box36647_11_gram675 : Tree 11 := .split 6 0xa961915442a6986495646154 5 6 (62136645636465) box36647_11_gram676 box36647_11_gram677
private theorem box36647_11_gram675_checked : box36647_11_gram675.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram669_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram675_run box36647_11_gram675_left_eq box36647_11_gram675_right_eq box36647_11_gram676_checked box36647_11_gram677_checked

def box36647_11_gram669 : Tree 11 := .split 36 0x825442512154425121a6618481a9a9616184615281a921a66184a96181a961846152a961904181a921a66152a96121a66152405121a66184615281a942a621a66184986486549154 4 6 (-186899799350857) box36647_11_gram670 box36647_11_gram675
private theorem box36647_11_gram669_checked : box36647_11_gram669.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram668_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram669_run box36647_11_gram669_left_eq box36647_11_gram669_right_eq box36647_11_gram670_checked box36647_11_gram675_checked

private def box36647_11_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram668_right.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a921a661849154615295a181a995a621a691a476946184a96498648654a4517451))).map Grid.toRows)
private def box36647_11_gram678_run0 : Option (Grid 11) := box36647_11_gram678_run0Rows.map Grid.ofRows
private theorem box36647_11_gram678_run0_eq : (box36647_11_gram668_right.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a921a661849154615295a181a995a621a691a476946184a96498648654a4517451)) = box36647_11_gram678_run0 := by decide +kernel

private def box36647_11_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram678_run0.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a921a661849154615295a181a995a621a6))).map Grid.toRows)
private def box36647_11_gram678_run8 : Option (Grid 11) := box36647_11_gram678_run8Rows.map Grid.ofRows
private theorem box36647_11_gram678_run8_eq : (box36647_11_gram678_run0.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a921a661849154615295a181a995a621a6)) = box36647_11_gram678_run8 := by decide +kernel

private def box36647_11_gram678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram678_run8.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a9))).map Grid.toRows)
private def box36647_11_gram678_run16 : Option (Grid 11) := box36647_11_gram678_run16Rows.map Grid.ofRows
private theorem box36647_11_gram678_run16_eq : (box36647_11_gram678_run8.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a9)) = box36647_11_gram678_run16 := by decide +kernel

private def box36647_11_gram678_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram678_run16.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a19154))).map Grid.toRows)
private def box36647_11_gram678_run24 : Option (Grid 11) := box36647_11_gram678_run24Rows.map Grid.ofRows
private theorem box36647_11_gram678_run24_eq : (box36647_11_gram678_run16.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a19154)) = box36647_11_gram678_run24 := by decide +kernel

private def box36647_11_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram678_run24.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a1))).map Grid.toRows)
private def box36647_11_gram678_run32 : Option (Grid 11) := box36647_11_gram678_run32Rows.map Grid.ofRows
private theorem box36647_11_gram678_run32_eq : (box36647_11_gram678_run24.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a1)) = box36647_11_gram678_run32 := by decide +kernel

private def box36647_11_gram678_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram678_run32.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a176917496))).map Grid.toRows)
private def box36647_11_gram678_run40 : Option (Grid 11) := box36647_11_gram678_run40Rows.map Grid.ofRows
private theorem box36647_11_gram678_run40_eq : (box36647_11_gram678_run32.bind (run row36647Orientation.signs 8 0x81a974969154715495a1769174969154715495a176917496)) = box36647_11_gram678_run40 := by decide +kernel

private def box36647_11_gram678_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram678_run40.bind (run row36647Orientation.signs 4 0x81a9749691547154))).map Grid.toRows)
private def box36647_11_gram678_run48 : Option (Grid 11) := box36647_11_gram678_run48Rows.map Grid.ofRows
private theorem box36647_11_gram678_run48_eq : (box36647_11_gram678_run40.bind (run row36647Orientation.signs 4 0x81a9749691547154)) = box36647_11_gram678_run48 := by decide +kernel

private theorem box36647_11_gram678_run : box36647_11_gram668_right.bind (run row36647Orientation.signs 52 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a921a661849154615295a181a995a621a691a476946184a96498648654a4517451) = box36647_11_gram678_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a921a661849154615295a181a995a621a691a476946184a96498648654a4517451 box36647_11_gram678_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a921a661849154615295a181a995a621a6 box36647_11_gram678_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a9 box36647_11_gram678_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a19154 box36647_11_gram678_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a1 box36647_11_gram678_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x81a974969154715495a1769174969154715495a176917496 box36647_11_gram678_run40_eq (box36647_11_gram678_run48_eq))))))

private def box36647_11_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram678_run48 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram678_left : Option (Grid 11) := box36647_11_gram678_leftRows.map Grid.ofRows
private theorem box36647_11_gram678_left_eq : splitChild? row36647Orientation.signs box36647_11_gram678_run48 0 0 4 6 (-186899799350857) false = box36647_11_gram678_left := by decide +kernel

private def box36647_11_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram678_run48 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram678_right : Option (Grid 11) := box36647_11_gram678_rightRows.map Grid.ofRows
private theorem box36647_11_gram678_right_eq : splitChild? row36647Orientation.signs box36647_11_gram678_run48 0 0 4 6 (-186899799350857) true = box36647_11_gram678_right := by decide +kernel

private def box36647_11_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram678_left.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a961425195a692a642a6a49674967465216561849864956486549154715495a17691a961))).map Grid.toRows)
private def box36647_11_gram679_run0 : Option (Grid 11) := box36647_11_gram679_run0Rows.map Grid.ofRows
private theorem box36647_11_gram679_run0_eq : (box36647_11_gram678_left.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a961425195a692a642a6a49674967465216561849864956486549154715495a17691a961)) = box36647_11_gram679_run0 := by decide +kernel

private def box36647_11_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run0.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a961425195a692a642a6a4967496746521656184))).map Grid.toRows)
private def box36647_11_gram679_run8 : Option (Grid 11) := box36647_11_gram679_run8Rows.map Grid.ofRows
private theorem box36647_11_gram679_run8_eq : (box36647_11_gram679_run0.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a961425195a692a642a6a4967496746521656184)) = box36647_11_gram679_run8 := by decide +kernel

private def box36647_11_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run8.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a9614251))).map Grid.toRows)
private def box36647_11_gram679_run16 : Option (Grid 11) := box36647_11_gram679_run16Rows.map Grid.ofRows
private theorem box36647_11_gram679_run16_eq : (box36647_11_gram679_run8.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a9614251)) = box36647_11_gram679_run16 := by decide +kernel

private def box36647_11_gram679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run16.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a6))).map Grid.toRows)
private def box36647_11_gram679_run24 : Option (Grid 11) := box36647_11_gram679_run24Rows.map Grid.ofRows
private theorem box36647_11_gram679_run24_eq : (box36647_11_gram679_run16.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a6)) = box36647_11_gram679_run24 := by decide +kernel

private def box36647_11_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run24.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a6749661849864))).map Grid.toRows)
private def box36647_11_gram679_run32 : Option (Grid 11) := box36647_11_gram679_run32Rows.map Grid.ofRows
private theorem box36647_11_gram679_run32_eq : (box36647_11_gram679_run24.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a6749661849864)) = box36647_11_gram679_run32 := by decide +kernel

private def box36647_11_gram679_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run32.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a97496618498649154))).map Grid.toRows)
private def box36647_11_gram679_run40 : Option (Grid 11) := box36647_11_gram679_run40Rows.map Grid.ofRows
private theorem box36647_11_gram679_run40_eq : (box36647_11_gram679_run32.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a97496618498649154)) = box36647_11_gram679_run40 := by decide +kernel

private def box36647_11_gram679_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run40.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a6749621656184986482547154))).map Grid.toRows)
private def box36647_11_gram679_run48 : Option (Grid 11) := box36647_11_gram679_run48Rows.map Grid.ofRows
private theorem box36647_11_gram679_run48_eq : (box36647_11_gram679_run40.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a6749621656184986482547154)) = box36647_11_gram679_run48 := by decide +kernel

private def box36647_11_gram679_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run48.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a96142514051))).map Grid.toRows)
private def box36647_11_gram679_run56 : Option (Grid 11) := box36647_11_gram679_run56Rows.map Grid.ofRows
private theorem box36647_11_gram679_run56_eq : (box36647_11_gram679_run48.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a96142514051)) = box36647_11_gram679_run56 := by decide +kernel

private def box36647_11_gram679_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run56.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a6749621656184986471548073))).map Grid.toRows)
private def box36647_11_gram679_run64 : Option (Grid 11) := box36647_11_gram679_run64Rows.map Grid.ofRows
private theorem box36647_11_gram679_run64_eq : (box36647_11_gram679_run56.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a6749621656184986471548073)) = box36647_11_gram679_run64 := by decide +kernel

private def box36647_11_gram679_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run64.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a961425140518240))).map Grid.toRows)
private def box36647_11_gram679_run72 : Option (Grid 11) := box36647_11_gram679_run72Rows.map Grid.ofRows
private theorem box36647_11_gram679_run72_eq : (box36647_11_gram679_run64.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a961425140518240)) = box36647_11_gram679_run72 := by decide +kernel

private def box36647_11_gram679_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run72.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a6749621656184986471548073))).map Grid.toRows)
private def box36647_11_gram679_run80 : Option (Grid 11) := box36647_11_gram679_run80Rows.map Grid.ofRows
private theorem box36647_11_gram679_run80_eq : (box36647_11_gram679_run72.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a6749621656184986471548073)) = box36647_11_gram679_run80 := by decide +kernel

private def box36647_11_gram679_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run80.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a961425140518240))).map Grid.toRows)
private def box36647_11_gram679_run88 : Option (Grid 11) := box36647_11_gram679_run88Rows.map Grid.ofRows
private theorem box36647_11_gram679_run88_eq : (box36647_11_gram679_run80.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a961425140518240)) = box36647_11_gram679_run88 := by decide +kernel

private def box36647_11_gram679_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run88.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a67496618498647154708380738742))).map Grid.toRows)
private def box36647_11_gram679_run96 : Option (Grid 11) := box36647_11_gram679_run96Rows.map Grid.ofRows
private theorem box36647_11_gram679_run96_eq : (box36647_11_gram679_run88.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a67496618498647154708380738742)) = box36647_11_gram679_run96 := by decide +kernel

private def box36647_11_gram679_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run96.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a9))).map Grid.toRows)
private def box36647_11_gram679_run104 : Option (Grid 11) := box36647_11_gram679_run104Rows.map Grid.ofRows
private theorem box36647_11_gram679_run104_eq : (box36647_11_gram679_run96.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a9)) = box36647_11_gram679_run104 := by decide +kernel

private def box36647_11_gram679_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run104.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a67496618498648073438287427042))).map Grid.toRows)
private def box36647_11_gram679_run112 : Option (Grid 11) := box36647_11_gram679_run112Rows.map Grid.ofRows
private theorem box36647_11_gram679_run112_eq : (box36647_11_gram679_run104.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a67496618498648073438287427042)) = box36647_11_gram679_run112 := by decide +kernel

private def box36647_11_gram679_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run112.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a9))).map Grid.toRows)
private def box36647_11_gram679_run120 : Option (Grid 11) := box36647_11_gram679_run120Rows.map Grid.ofRows
private theorem box36647_11_gram679_run120_eq : (box36647_11_gram679_run112.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a9)) = box36647_11_gram679_run120 := by decide +kernel

private def box36647_11_gram679_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run120.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a384638461849864715498737482938243829372))).map Grid.toRows)
private def box36647_11_gram679_run128 : Option (Grid 11) := box36647_11_gram679_run128Rows.map Grid.ofRows
private theorem box36647_11_gram679_run128_eq : (box36647_11_gram679_run120.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a384638461849864715498737482938243829372)) = box36647_11_gram679_run128 := by decide +kernel

private def box36647_11_gram679_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run128.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a3846384))).map Grid.toRows)
private def box36647_11_gram679_run136 : Option (Grid 11) := box36647_11_gram679_run136Rows.map Grid.ofRows
private theorem box36647_11_gram679_run136_eq : (box36647_11_gram679_run128.bind (run row36647Orientation.signs 8 0x213031203297938792a631768765216593a486947694a3846384)) = box36647_11_gram679_run136 := by decide +kernel

private def box36647_11_gram679_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram679_run136.bind (run row36647Orientation.signs 5 0x213031203297938792a6))).map Grid.toRows)
private def box36647_11_gram679_run144 : Option (Grid 11) := box36647_11_gram679_run144Rows.map Grid.ofRows
private theorem box36647_11_gram679_run144_eq : (box36647_11_gram679_run136.bind (run row36647Orientation.signs 5 0x213031203297938792a6)) = box36647_11_gram679_run144 := by decide +kernel

private theorem box36647_11_gram679_run : box36647_11_gram678_left.bind (run row36647Orientation.signs 149 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a961425195a692a642a6a49674967465216561849864956486549154715495a17691a961) = box36647_11_gram679_run144 :=
  run_from_eq row36647Orientation.signs 8 141 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a961425195a692a642a6a49674967465216561849864956486549154715495a17691a961 box36647_11_gram679_run0_eq (run_from_eq row36647Orientation.signs 8 133 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a961425195a692a642a6a4967496746521656184 box36647_11_gram679_run8_eq (run_from_eq row36647Orientation.signs 8 125 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a9614251 box36647_11_gram679_run16_eq (run_from_eq row36647Orientation.signs 8 117 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a6 box36647_11_gram679_run24_eq (run_from_eq row36647Orientation.signs 8 109 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a6749661849864 box36647_11_gram679_run32_eq (run_from_eq row36647Orientation.signs 8 101 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a97496618498649154 box36647_11_gram679_run40_eq (run_from_eq row36647Orientation.signs 8 93 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a6749621656184986482547154 box36647_11_gram679_run48_eq (run_from_eq row36647Orientation.signs 8 85 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a96142514051 box36647_11_gram679_run56_eq (run_from_eq row36647Orientation.signs 8 77 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a6749621656184986471548073 box36647_11_gram679_run64_eq (run_from_eq row36647Orientation.signs 8 69 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a961425140518240 box36647_11_gram679_run72_eq (run_from_eq row36647Orientation.signs 8 61 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a6749621656184986471548073 box36647_11_gram679_run80_eq (run_from_eq row36647Orientation.signs 8 53 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a961425140518240 box36647_11_gram679_run88_eq (run_from_eq row36647Orientation.signs 8 45 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a67496618498647154708380738742 box36647_11_gram679_run96_eq (run_from_eq row36647Orientation.signs 8 37 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a9 box36647_11_gram679_run104_eq (run_from_eq row36647Orientation.signs 8 29 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a67496618498648073438287427042 box36647_11_gram679_run112_eq (run_from_eq row36647Orientation.signs 8 21 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a9 box36647_11_gram679_run120_eq (run_from_eq row36647Orientation.signs 8 13 0x213031203297938792a631768765216593a486947694a384638461849864715498737482938243829372 box36647_11_gram679_run128_eq (run_from_eq row36647Orientation.signs 8 5 0x213031203297938792a631768765216593a486947694a3846384 box36647_11_gram679_run136_eq (box36647_11_gram679_run144_eq))))))))))))))))))

def box36647_11_gram679 : Tree 11 := .close 149 0x213031203297938792a631768765216593a486947694a38463846184986471549873748293824382937263724372a3428732a9618240324086a982a674966184986480734382874270427691a9614051854143803270824086a982a674966184986471547083807387428042704250427691a96142514051824086a982a67496216561849864715480738742704250427691a96142514051824086a982a674962165618498647154807387428042704250427691a9614251405186a982a674962165618498648254715450427691a96186a9749661849864915471547691a96186a995a67496618498649154715474927691a96186a995a692a642a6a475915471547492a791a961425195a692a642a6a49674967465216561849864956486549154715495a17691a961
private theorem box36647_11_gram679_checked : box36647_11_gram679.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram678_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram679_run (by decide +kernel)

private def box36647_11_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram678_right.bind (run row36647Orientation.signs 8 0x71547492405192a6825491545042a791a961425142a6749621656184986495647691))).map Grid.toRows)
private def box36647_11_gram680_run0 : Option (Grid 11) := box36647_11_gram680_run0Rows.map Grid.ofRows
private theorem box36647_11_gram680_run0_eq : (box36647_11_gram678_right.bind (run row36647Orientation.signs 8 0x71547492405192a6825491545042a791a961425142a6749621656184986495647691)) = box36647_11_gram680_run0 := by decide +kernel

private def box36647_11_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram680_run0.bind (run row36647Orientation.signs 8 0x71547492405192a6825491545042a791a961))).map Grid.toRows)
private def box36647_11_gram680_run8 : Option (Grid 11) := box36647_11_gram680_run8Rows.map Grid.ofRows
private theorem box36647_11_gram680_run8_eq : (box36647_11_gram680_run0.bind (run row36647Orientation.signs 8 0x71547492405192a6825491545042a791a961)) = box36647_11_gram680_run8 := by decide +kernel

private def box36647_11_gram680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram680_run8.bind (run row36647Orientation.signs 1 0x7154))).map Grid.toRows)
private def box36647_11_gram680_run16 : Option (Grid 11) := box36647_11_gram680_run16Rows.map Grid.ofRows
private theorem box36647_11_gram680_run16_eq : (box36647_11_gram680_run8.bind (run row36647Orientation.signs 1 0x7154)) = box36647_11_gram680_run16 := by decide +kernel

private theorem box36647_11_gram680_run : box36647_11_gram678_right.bind (run row36647Orientation.signs 17 0x71547492405192a6825491545042a791a961425142a6749621656184986495647691) = box36647_11_gram680_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x71547492405192a6825491545042a791a961425142a6749621656184986495647691 box36647_11_gram680_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x71547492405192a6825491545042a791a961 box36647_11_gram680_run8_eq (box36647_11_gram680_run16_eq))

private def box36647_11_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram680_run16 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram680_left : Option (Grid 11) := box36647_11_gram680_leftRows.map Grid.ofRows
private theorem box36647_11_gram680_left_eq : splitChild? row36647Orientation.signs box36647_11_gram680_run16 0 0 5 6 (62136645636465) false = box36647_11_gram680_left := by decide +kernel

private def box36647_11_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram680_run16 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram680_right : Option (Grid 11) := box36647_11_gram680_rightRows.map Grid.ofRows
private theorem box36647_11_gram680_right_eq : splitChild? row36647Orientation.signs box36647_11_gram680_run16 0 0 5 6 (62136645636465) true = box36647_11_gram680_right := by decide +kernel

private def box36647_11_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram680_left.bind (run row36647Orientation.signs 8 0x873232713120321082a992a6317672a5a7658765716563727691a96185413120a265716521659164615461527691))).map Grid.toRows)
private def box36647_11_gram681_run0 : Option (Grid 11) := box36647_11_gram681_run0Rows.map Grid.ofRows
private theorem box36647_11_gram681_run0_eq : (box36647_11_gram680_left.bind (run row36647Orientation.signs 8 0x873232713120321082a992a6317672a5a7658765716563727691a96185413120a265716521659164615461527691)) = box36647_11_gram681_run0 := by decide +kernel

private def box36647_11_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram681_run0.bind (run row36647Orientation.signs 8 0x873232713120321082a992a6317672a5a7658765716563727691a9618541))).map Grid.toRows)
private def box36647_11_gram681_run8 : Option (Grid 11) := box36647_11_gram681_run8Rows.map Grid.ofRows
private theorem box36647_11_gram681_run8_eq : (box36647_11_gram681_run0.bind (run row36647Orientation.signs 8 0x873232713120321082a992a6317672a5a7658765716563727691a9618541)) = box36647_11_gram681_run8 := by decide +kernel

private def box36647_11_gram681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram681_run8.bind (run row36647Orientation.signs 7 0x873232713120321082a992a63176))).map Grid.toRows)
private def box36647_11_gram681_run16 : Option (Grid 11) := box36647_11_gram681_run16Rows.map Grid.ofRows
private theorem box36647_11_gram681_run16_eq : (box36647_11_gram681_run8.bind (run row36647Orientation.signs 7 0x873232713120321082a992a63176)) = box36647_11_gram681_run16 := by decide +kernel

private theorem box36647_11_gram681_run : box36647_11_gram680_left.bind (run row36647Orientation.signs 23 0x873232713120321082a992a6317672a5a7658765716563727691a96185413120a265716521659164615461527691) = box36647_11_gram681_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x873232713120321082a992a6317672a5a7658765716563727691a96185413120a265716521659164615461527691 box36647_11_gram681_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x873232713120321082a992a6317672a5a7658765716563727691a9618541 box36647_11_gram681_run8_eq (box36647_11_gram681_run16_eq))

def box36647_11_gram681 : Tree 11 := .close 23 0x873232713120321082a992a6317672a5a7658765716563727691a96185413120a265716521659164615461527691
private theorem box36647_11_gram681_checked : box36647_11_gram681.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram680_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram681_run (by decide +kernel)

private def box36647_11_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram680_right.bind (run row36647Orientation.signs 8 0x70434382407270423240431040a87083807374928742a042804270424251312092a682a642a672a5a765a465a26521658654))).map Grid.toRows)
private def box36647_11_gram682_run0 : Option (Grid 11) := box36647_11_gram682_run0Rows.map Grid.ofRows
private theorem box36647_11_gram682_run0_eq : (box36647_11_gram680_right.bind (run row36647Orientation.signs 8 0x70434382407270423240431040a87083807374928742a042804270424251312092a682a642a672a5a765a465a26521658654)) = box36647_11_gram682_run0 := by decide +kernel

private def box36647_11_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram682_run0.bind (run row36647Orientation.signs 8 0x70434382407270423240431040a87083807374928742a042804270424251312092a6))).map Grid.toRows)
private def box36647_11_gram682_run8 : Option (Grid 11) := box36647_11_gram682_run8Rows.map Grid.ofRows
private theorem box36647_11_gram682_run8_eq : (box36647_11_gram682_run0.bind (run row36647Orientation.signs 8 0x70434382407270423240431040a87083807374928742a042804270424251312092a6)) = box36647_11_gram682_run8 := by decide +kernel

private def box36647_11_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram682_run8.bind (run row36647Orientation.signs 8 0x70434382407270423240431040a870838073))).map Grid.toRows)
private def box36647_11_gram682_run16 : Option (Grid 11) := box36647_11_gram682_run16Rows.map Grid.ofRows
private theorem box36647_11_gram682_run16_eq : (box36647_11_gram682_run8.bind (run row36647Orientation.signs 8 0x70434382407270423240431040a870838073)) = box36647_11_gram682_run16 := by decide +kernel

private def box36647_11_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram682_run16.bind (run row36647Orientation.signs 1 0x7043))).map Grid.toRows)
private def box36647_11_gram682_run24 : Option (Grid 11) := box36647_11_gram682_run24Rows.map Grid.ofRows
private theorem box36647_11_gram682_run24_eq : (box36647_11_gram682_run16.bind (run row36647Orientation.signs 1 0x7043)) = box36647_11_gram682_run24 := by decide +kernel

private theorem box36647_11_gram682_run : box36647_11_gram680_right.bind (run row36647Orientation.signs 25 0x70434382407270423240431040a87083807374928742a042804270424251312092a682a642a672a5a765a465a26521658654) = box36647_11_gram682_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x70434382407270423240431040a87083807374928742a042804270424251312092a682a642a672a5a765a465a26521658654 box36647_11_gram682_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x70434382407270423240431040a87083807374928742a042804270424251312092a6 box36647_11_gram682_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x70434382407270423240431040a870838073 box36647_11_gram682_run16_eq (box36647_11_gram682_run24_eq)))

def box36647_11_gram682 : Tree 11 := .close 25 0x70434382407270423240431040a87083807374928742a042804270424251312092a682a642a672a5a765a465a26521658654
private theorem box36647_11_gram682_checked : box36647_11_gram682.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram680_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram682_run (by decide +kernel)

def box36647_11_gram680 : Tree 11 := .split 17 0x71547492405192a6825491545042a791a961425142a6749621656184986495647691 5 6 (62136645636465) box36647_11_gram681 box36647_11_gram682
private theorem box36647_11_gram680_checked : box36647_11_gram680.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram678_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram680_run box36647_11_gram680_left_eq box36647_11_gram680_right_eq box36647_11_gram681_checked box36647_11_gram682_checked

def box36647_11_gram678 : Tree 11 := .split 52 0x81a974969154715495a1769174969154715495a1769174969154715495a1769195a67496915495a17691a9619154715495a1915495a1915495a19154a05295a661846152a96181a921a661849154615295a181a995a621a691a476946184a96498648654a4517451 4 6 (-186899799350857) box36647_11_gram679 box36647_11_gram680
private theorem box36647_11_gram678_checked : box36647_11_gram678.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram668_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram678_run box36647_11_gram678_left_eq box36647_11_gram678_right_eq box36647_11_gram679_checked box36647_11_gram680_checked

def box36647_11_gram668 : Tree 11 := .split 5 0x81a9a964a49698648654 4 5 (136994537865100) box36647_11_gram669 box36647_11_gram678
private theorem box36647_11_gram668_checked : box36647_11_gram668.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram667_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram668_run box36647_11_gram668_left_eq box36647_11_gram668_right_eq box36647_11_gram669_checked box36647_11_gram678_checked

private theorem box36647_11_gram683_run : box36647_11_gram667_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram667_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram667_right

private def box36647_11_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram667_right 0 0 4 5 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram683_left : Option (Grid 11) := box36647_11_gram683_leftRows.map Grid.ofRows
private theorem box36647_11_gram683_left_eq : splitChild? row36647Orientation.signs box36647_11_gram667_right 0 0 4 5 (136994537865100) false = box36647_11_gram683_left := by decide +kernel

private def box36647_11_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram667_right 0 0 4 5 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram683_right : Option (Grid 11) := box36647_11_gram683_rightRows.map Grid.ofRows
private theorem box36647_11_gram683_right_eq : splitChild? row36647Orientation.signs box36647_11_gram667_right 0 0 4 5 (136994537865100) true = box36647_11_gram683_right := by decide +kernel

private def box36647_11_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram683_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_11_gram684_run0 : Option (Grid 11) := box36647_11_gram684_run0Rows.map Grid.ofRows
private theorem box36647_11_gram684_run0_eq : (box36647_11_gram683_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a4659564)) = box36647_11_gram684_run0 := by decide +kernel

private def box36647_11_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram684_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_11_gram684_run8 : Option (Grid 11) := box36647_11_gram684_run8Rows.map Grid.ofRows
private theorem box36647_11_gram684_run8_eq : (box36647_11_gram684_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_11_gram684_run8 := by decide +kernel

private theorem box36647_11_gram684_run : box36647_11_gram683_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a4659564) = box36647_11_gram684_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a4659564 box36647_11_gram684_run0_eq (box36647_11_gram684_run8_eq)

def box36647_11_gram684 : Tree 11 := .close 9 0x6542425121a642656194915442a6a4659564
private theorem box36647_11_gram684_checked : box36647_11_gram684.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram683_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram684_run (by decide +kernel)

private def box36647_11_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram683_right.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a66184a964615281a921a992a642a6a4657694a9649864865491547154a4517451))).map Grid.toRows)
private def box36647_11_gram685_run0 : Option (Grid 11) := box36647_11_gram685_run0Rows.map Grid.ofRows
private theorem box36647_11_gram685_run0_eq : (box36647_11_gram683_right.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a66184a964615281a921a992a642a6a4657694a9649864865491547154a4517451)) = box36647_11_gram685_run0 := by decide +kernel

private def box36647_11_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram685_run0.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a66184a964615281a921a992a642a6a465))).map Grid.toRows)
private def box36647_11_gram685_run8 : Option (Grid 11) := box36647_11_gram685_run8Rows.map Grid.ofRows
private theorem box36647_11_gram685_run8_eq : (box36647_11_gram685_run0.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a66184a964615281a921a992a642a6a465)) = box36647_11_gram685_run8 := by decide +kernel

private def box36647_11_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram685_run8.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a6))).map Grid.toRows)
private def box36647_11_gram685_run16 : Option (Grid 11) := box36647_11_gram685_run16Rows.map Grid.ofRows
private theorem box36647_11_gram685_run16_eq : (box36647_11_gram685_run8.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a6)) = box36647_11_gram685_run16 := by decide +kernel

private def box36647_11_gram685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram685_run16.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184))).map Grid.toRows)
private def box36647_11_gram685_run24 : Option (Grid 11) := box36647_11_gram685_run24Rows.map Grid.ofRows
private theorem box36647_11_gram685_run24_eq : (box36647_11_gram685_run16.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184)) = box36647_11_gram685_run24 := by decide +kernel

private def box36647_11_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram685_run24.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a96164513120))).map Grid.toRows)
private def box36647_11_gram685_run32 : Option (Grid 11) := box36647_11_gram685_run32Rows.map Grid.ofRows
private theorem box36647_11_gram685_run32_eq : (box36647_11_gram685_run24.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a96164513120)) = box36647_11_gram685_run32 := by decide +kernel

private def box36647_11_gram685_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram685_run32.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475))).map Grid.toRows)
private def box36647_11_gram685_run40 : Option (Grid 11) := box36647_11_gram685_run40Rows.map Grid.ofRows
private theorem box36647_11_gram685_run40_eq : (box36647_11_gram685_run32.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475)) = box36647_11_gram685_run40 := by decide +kernel

private def box36647_11_gram685_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram685_run40.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a4))).map Grid.toRows)
private def box36647_11_gram685_run48 : Option (Grid 11) := box36647_11_gram685_run48Rows.map Grid.ofRows
private theorem box36647_11_gram685_run48_eq : (box36647_11_gram685_run40.bind (run row36647Orientation.signs 8 0x87428732327172313120321082a64276317621767465716586a4)) = box36647_11_gram685_run48 := by decide +kernel

private def box36647_11_gram685_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram685_run48.bind (run row36647Orientation.signs 5 0x87428732327172313120))).map Grid.toRows)
private def box36647_11_gram685_run56 : Option (Grid 11) := box36647_11_gram685_run56Rows.map Grid.ofRows
private theorem box36647_11_gram685_run56_eq : (box36647_11_gram685_run48.bind (run row36647Orientation.signs 5 0x87428732327172313120)) = box36647_11_gram685_run56 := by decide +kernel

private theorem box36647_11_gram685_run : box36647_11_gram683_right.bind (run row36647Orientation.signs 61 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a66184a964615281a921a992a642a6a4657694a9649864865491547154a4517451) = box36647_11_gram685_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a66184a964615281a921a992a642a6a4657694a9649864865491547154a4517451 box36647_11_gram685_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a66184a964615281a921a992a642a6a465 box36647_11_gram685_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a6 box36647_11_gram685_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184 box36647_11_gram685_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a96164513120 box36647_11_gram685_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475 box36647_11_gram685_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x87428732327172313120321082a64276317621767465716586a4 box36647_11_gram685_run48_eq (box36647_11_gram685_run56_eq)))))))

def box36647_11_gram685 : Tree 11 := .close 61 0x87428732327172313120321082a64276317621767465716586a46372a4627691a461645142517496a475716591646154a7917691a9616451312071652165916482546154615276916184916491542154615295a1425181a921a66184a964615281a921a992a642a6a4657694a9649864865491547154a4517451
private theorem box36647_11_gram685_checked : box36647_11_gram685.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram683_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram685_run (by decide +kernel)

def box36647_11_gram683 : Tree 11 := .split 0 0x0 4 5 (136994537865100) box36647_11_gram684 box36647_11_gram685
private theorem box36647_11_gram683_checked : box36647_11_gram683.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram667_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram683_run box36647_11_gram683_left_eq box36647_11_gram683_right_eq box36647_11_gram684_checked box36647_11_gram685_checked

def box36647_11_gram667 : Tree 11 := .split 2 0x9154a451 4 6 (-174423483979418) box36647_11_gram668 box36647_11_gram683
theorem box36647_11_gram667_checked : box36647_11_gram667.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram649_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram667_run box36647_11_gram667_left_eq box36647_11_gram667_right_eq box36647_11_gram668_checked box36647_11_gram683_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
