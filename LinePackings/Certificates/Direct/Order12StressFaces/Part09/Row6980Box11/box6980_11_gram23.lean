module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds

/-! # Gram checks for row 6980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box6980_11_gram23_run : box6980_11_gram22_left.bind (run row6980Orientation.signs 0 0x0) = box6980_11_gram22_left :=
  run_from_zero row6980Orientation.signs 0 box6980_11_gram22_left

private def box6980_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram22_left 0 0 3 5 (-101625905701521) false).map Grid.toRows)
private def box6980_11_gram23_left : Option (Grid 12) := box6980_11_gram23_leftRows.map Grid.ofRows
private theorem box6980_11_gram23_left_eq : splitChild? row6980Orientation.signs box6980_11_gram22_left 0 0 3 5 (-101625905701521) false = box6980_11_gram23_left := by decide +kernel

private def box6980_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram22_left 0 0 3 5 (-101625905701521) true).map Grid.toRows)
private def box6980_11_gram23_right : Option (Grid 12) := box6980_11_gram23_rightRows.map Grid.ofRows
private theorem box6980_11_gram23_right_eq : splitChild? row6980Orientation.signs box6980_11_gram22_left 0 0 3 5 (-101625905701521) true = box6980_11_gram23_right := by decide +kernel

private def box6980_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram23_left.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b3766583748386738763716387538153615353617651653184316031816571838673516387536153))).map Grid.toRows)
private def box6980_11_gram24_run0 : Option (Grid 12) := box6980_11_gram24_run0Rows.map Grid.ofRows
private theorem box6980_11_gram24_run0_eq : (box6980_11_gram23_left.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b3766583748386738763716387538153615353617651653184316031816571838673516387536153)) = box6980_11_gram24_run0 := by decide +kernel

private def box6980_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram24_run0.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b37665837483867387637163875381536153536176516531))).map Grid.toRows)
private def box6980_11_gram24_run8 : Option (Grid 12) := box6980_11_gram24_run8Rows.map Grid.ofRows
private theorem box6980_11_gram24_run8_eq : (box6980_11_gram24_run0.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b37665837483867387637163875381536153536176516531)) = box6980_11_gram24_run8 := by decide +kernel

private def box6980_11_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram24_run8.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b376658374838673))).map Grid.toRows)
private def box6980_11_gram24_run16 : Option (Grid 12) := box6980_11_gram24_run16Rows.map Grid.ofRows
private theorem box6980_11_gram24_run16_eq : (box6980_11_gram24_run8.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b376658374838673)) = box6980_11_gram24_run16 := by decide +kernel

private def box6980_11_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram24_run16.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b586))).map Grid.toRows)
private def box6980_11_gram24_run24 : Option (Grid 12) := box6980_11_gram24_run24Rows.map Grid.ofRows
private theorem box6980_11_gram24_run24_eq : (box6980_11_gram24_run16.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b586)) = box6980_11_gram24_run24 := by decide +kernel

private def box6980_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram24_run24.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a1747683718386738753))).map Grid.toRows)
private def box6980_11_gram24_run32 : Option (Grid 12) := box6980_11_gram24_run32Rows.map Grid.ofRows
private theorem box6980_11_gram24_run32_eq : (box6980_11_gram24_run24.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a1747683718386738753)) = box6980_11_gram24_run32 := by decide +kernel

private def box6980_11_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram24_run32.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b165))).map Grid.toRows)
private def box6980_11_gram24_run40 : Option (Grid 12) := box6980_11_gram24_run40Rows.map Grid.ofRows
private theorem box6980_11_gram24_run40_eq : (box6980_11_gram24_run32.bind (run row6980Orientation.signs 8 0xb1a4a17471637651b4515431b43054865186a1767685b365b165)) = box6980_11_gram24_run40 := by decide +kernel

private def box6980_11_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram24_run40.bind (run row6980Orientation.signs 5 0xb1a4a17471637651b451))).map Grid.toRows)
private def box6980_11_gram24_run48 : Option (Grid 12) := box6980_11_gram24_run48Rows.map Grid.ofRows
private theorem box6980_11_gram24_run48_eq : (box6980_11_gram24_run40.bind (run row6980Orientation.signs 5 0xb1a4a17471637651b451)) = box6980_11_gram24_run48 := by decide +kernel

private theorem box6980_11_gram24_run : box6980_11_gram23_left.bind (run row6980Orientation.signs 53 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b3766583748386738763716387538153615353617651653184316031816571838673516387536153) = box6980_11_gram24_run48 :=
  run_from_eq row6980Orientation.signs 8 45 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b3766583748386738763716387538153615353617651653184316031816571838673516387536153 box6980_11_gram24_run0_eq (run_from_eq row6980Orientation.signs 8 37 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b37665837483867387637163875381536153536176516531 box6980_11_gram24_run8_eq (run_from_eq row6980Orientation.signs 8 29 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b376658374838673 box6980_11_gram24_run16_eq (run_from_eq row6980Orientation.signs 8 21 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b586 box6980_11_gram24_run24_eq (run_from_eq row6980Orientation.signs 8 13 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a1747683718386738753 box6980_11_gram24_run32_eq (run_from_eq row6980Orientation.signs 8 5 0xb1a4a17471637651b4515431b43054865186a1767685b365b165 box6980_11_gram24_run40_eq (box6980_11_gram24_run48_eq))))))

def box6980_11_gram24 : Tree 12 := .close 53 0xb1a4a17471637651b4515431b43054865186a1767685b365b1658165b065b1a4a17476837183867387536153b562b0626481843160315031b5865386b18651865086b3766583748386738763716387538153615353617651653184316031816571838673516387536153
private theorem box6980_11_gram24_checked : box6980_11_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram24_run (by decide +kernel)

private def box6980_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram23_right.bind (run row6980Orientation.signs 8 0xb062b286827072512170725121707251867370637651875381536153))).map Grid.toRows)
private def box6980_11_gram25_run0 : Option (Grid 12) := box6980_11_gram25_run0Rows.map Grid.ofRows
private theorem box6980_11_gram25_run0_eq : (box6980_11_gram23_right.bind (run row6980Orientation.signs 8 0xb062b286827072512170725121707251867370637651875381536153)) = box6980_11_gram25_run0 := by decide +kernel

private def box6980_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram25_run0.bind (run row6980Orientation.signs 6 0xb062b2868270725121707251))).map Grid.toRows)
private def box6980_11_gram25_run8 : Option (Grid 12) := box6980_11_gram25_run8Rows.map Grid.ofRows
private theorem box6980_11_gram25_run8_eq : (box6980_11_gram25_run0.bind (run row6980Orientation.signs 6 0xb062b2868270725121707251)) = box6980_11_gram25_run8 := by decide +kernel

private theorem box6980_11_gram25_run : box6980_11_gram23_right.bind (run row6980Orientation.signs 14 0xb062b286827072512170725121707251867370637651875381536153) = box6980_11_gram25_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0xb062b286827072512170725121707251867370637651875381536153 box6980_11_gram25_run0_eq (box6980_11_gram25_run8_eq)

private def box6980_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram25_run8 0 0 3 4 (47566001092153) false).map Grid.toRows)
private def box6980_11_gram25_left : Option (Grid 12) := box6980_11_gram25_leftRows.map Grid.ofRows
private theorem box6980_11_gram25_left_eq : splitChild? row6980Orientation.signs box6980_11_gram25_run8 0 0 3 4 (47566001092153) false = box6980_11_gram25_left := by decide +kernel

private def box6980_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram25_run8 0 0 3 4 (47566001092153) true).map Grid.toRows)
private def box6980_11_gram25_right : Option (Grid 12) := box6980_11_gram25_rightRows.map Grid.ofRows
private theorem box6980_11_gram25_right_eq : splitChild? row6980Orientation.signs box6980_11_gram25_run8 0 0 3 4 (47566001092153) true = box6980_11_gram25_right := by decide +kernel

private def box6980_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram25_left.bind (run row6980Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box6980_11_gram26_run0 : Option (Grid 12) := box6980_11_gram26_run0Rows.map Grid.ofRows
private theorem box6980_11_gram26_run0_eq : (box6980_11_gram25_left.bind (run row6980Orientation.signs 2 0x42104031)) = box6980_11_gram26_run0 := by decide +kernel

private theorem box6980_11_gram26_run : box6980_11_gram25_left.bind (run row6980Orientation.signs 2 0x42104031) = box6980_11_gram26_run0 :=
  box6980_11_gram26_run0_eq

private def box6980_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram26_run0 0 0 1 5 (-21993913365700) false).map Grid.toRows)
private def box6980_11_gram26_left : Option (Grid 12) := box6980_11_gram26_leftRows.map Grid.ofRows
private theorem box6980_11_gram26_left_eq : splitChild? row6980Orientation.signs box6980_11_gram26_run0 0 0 1 5 (-21993913365700) false = box6980_11_gram26_left := by decide +kernel

private def box6980_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram26_run0 0 0 1 5 (-21993913365700) true).map Grid.toRows)
private def box6980_11_gram26_right : Option (Grid 12) := box6980_11_gram26_rightRows.map Grid.ofRows
private theorem box6980_11_gram26_right_eq : splitChild? row6980Orientation.signs box6980_11_gram26_run0 0 0 1 5 (-21993913365700) true = box6980_11_gram26_right := by decide +kernel

private theorem box6980_11_gram27_run : box6980_11_gram26_left.bind (run row6980Orientation.signs 0 0x0) = box6980_11_gram26_left :=
  run_from_zero row6980Orientation.signs 0 box6980_11_gram26_left

private def box6980_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram26_left 0 0 3 5 (-89780622273327) false).map Grid.toRows)
private def box6980_11_gram27_left : Option (Grid 12) := box6980_11_gram27_leftRows.map Grid.ofRows
private theorem box6980_11_gram27_left_eq : splitChild? row6980Orientation.signs box6980_11_gram26_left 0 0 3 5 (-89780622273327) false = box6980_11_gram27_left := by decide +kernel

private def box6980_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram26_left 0 0 3 5 (-89780622273327) true).map Grid.toRows)
private def box6980_11_gram27_right : Option (Grid 12) := box6980_11_gram27_rightRows.map Grid.ofRows
private theorem box6980_11_gram27_right_eq : splitChild? row6980Orientation.signs box6980_11_gram26_left 0 0 3 5 (-89780622273327) true = box6980_11_gram27_right := by decide +kernel

private def box6980_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram27_left.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483a571a0718431743180316031a174748371838673706387537653815361535431))).map Grid.toRows)
private def box6980_11_gram28_run0 : Option (Grid 12) := box6980_11_gram28_run0Rows.map Grid.ofRows
private theorem box6980_11_gram28_run0_eq : (box6980_11_gram27_left.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483a571a0718431743180316031a174748371838673706387537653815361535431)) = box6980_11_gram28_run0 := by decide +kernel

private def box6980_11_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run0.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483a571a0718431743180316031a1747483))).map Grid.toRows)
private def box6980_11_gram28_run8 : Option (Grid 12) := box6980_11_gram28_run8Rows.map Grid.ofRows
private theorem box6980_11_gram28_run8_eq : (box6980_11_gram28_run0.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483a571a0718431743180316031a1747483)) = box6980_11_gram28_run8 := by decide +kernel

private def box6980_11_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run8.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483))).map Grid.toRows)
private def box6980_11_gram28_run16 : Option (Grid 12) := box6980_11_gram28_run16Rows.map Grid.ofRows
private theorem box6980_11_gram28_run16_eq : (box6980_11_gram28_run8.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483)) = box6980_11_gram28_run16 := by decide +kernel

private def box6980_11_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run16.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571))).map Grid.toRows)
private def box6980_11_gram28_run24 : Option (Grid 12) := box6980_11_gram28_run24Rows.map Grid.ofRows
private theorem box6980_11_gram28_run24_eq : (box6980_11_gram28_run16.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571)) = box6980_11_gram28_run24 := by decide +kernel

private def box6980_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run24.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286))).map Grid.toRows)
private def box6980_11_gram28_run32 : Option (Grid 12) := box6980_11_gram28_run32Rows.map Grid.ofRows
private theorem box6980_11_gram28_run32_eq : (box6980_11_gram28_run24.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286)) = box6980_11_gram28_run32 := by decide +kernel

private def box6980_11_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run32.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086))).map Grid.toRows)
private def box6980_11_gram28_run40 : Option (Grid 12) := box6980_11_gram28_run40Rows.map Grid.ofRows
private theorem box6980_11_gram28_run40_eq : (box6980_11_gram28_run32.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086)) = box6980_11_gram28_run40 := by decide +kernel

private def box6980_11_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run40.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0))).map Grid.toRows)
private def box6980_11_gram28_run48 : Option (Grid 12) := box6980_11_gram28_run48Rows.map Grid.ofRows
private theorem box6980_11_gram28_run48_eq : (box6980_11_gram28_run40.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0)) = box6980_11_gram28_run48 := by decide +kernel

private def box6980_11_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run48.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170))).map Grid.toRows)
private def box6980_11_gram28_run56 : Option (Grid 12) := box6980_11_gram28_run56Rows.map Grid.ofRows
private theorem box6980_11_gram28_run56_eq : (box6980_11_gram28_run48.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170)) = box6980_11_gram28_run56 := by decide +kernel

private def box6980_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run56.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172))).map Grid.toRows)
private def box6980_11_gram28_run64 : Option (Grid 12) := box6980_11_gram28_run64Rows.map Grid.ofRows
private theorem box6980_11_gram28_run64_eq : (box6980_11_gram28_run56.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172)) = box6980_11_gram28_run64 := by decide +kernel

private def box6980_11_gram28_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run64.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0))).map Grid.toRows)
private def box6980_11_gram28_run72 : Option (Grid 12) := box6980_11_gram28_run72Rows.map Grid.ofRows
private theorem box6980_11_gram28_run72_eq : (box6980_11_gram28_run64.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0)) = box6980_11_gram28_run72 := by decide +kernel

private def box6980_11_gram28_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run72.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172))).map Grid.toRows)
private def box6980_11_gram28_run80 : Option (Grid 12) := box6980_11_gram28_run80Rows.map Grid.ofRows
private theorem box6980_11_gram28_run80_eq : (box6980_11_gram28_run72.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172)) = box6980_11_gram28_run80 := by decide +kernel

private def box6980_11_gram28_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run80.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0))).map Grid.toRows)
private def box6980_11_gram28_run88 : Option (Grid 12) := box6980_11_gram28_run88Rows.map Grid.ofRows
private theorem box6980_11_gram28_run88_eq : (box6980_11_gram28_run80.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0)) = box6980_11_gram28_run88 := by decide +kernel

private def box6980_11_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run88.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4))).map Grid.toRows)
private def box6980_11_gram28_run96 : Option (Grid 12) := box6980_11_gram28_run96Rows.map Grid.ofRows
private theorem box6980_11_gram28_run96_eq : (box6980_11_gram28_run88.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4)) = box6980_11_gram28_run96 := by decide +kernel

private def box6980_11_gram28_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run96.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461))).map Grid.toRows)
private def box6980_11_gram28_run104 : Option (Grid 12) := box6980_11_gram28_run104Rows.map Grid.ofRows
private theorem box6980_11_gram28_run104_eq : (box6980_11_gram28_run96.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461)) = box6980_11_gram28_run104 := by decide +kernel

private def box6980_11_gram28_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run104.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165))).map Grid.toRows)
private def box6980_11_gram28_run112 : Option (Grid 12) := box6980_11_gram28_run112Rows.map Grid.ofRows
private theorem box6980_11_gram28_run112_eq : (box6980_11_gram28_run104.bind (run row6980Orientation.signs 8 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165)) = box6980_11_gram28_run112 := by decide +kernel

private def box6980_11_gram28_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_run112.bind (run row6980Orientation.signs 5 0x64baa1b6b1a4a174a172))).map Grid.toRows)
private def box6980_11_gram28_run120 : Option (Grid 12) := box6980_11_gram28_run120Rows.map Grid.ofRows
private theorem box6980_11_gram28_run120_eq : (box6980_11_gram28_run112.bind (run row6980Orientation.signs 5 0x64baa1b6b1a4a174a172)) = box6980_11_gram28_run120 := by decide +kernel

private theorem box6980_11_gram28_run : box6980_11_gram27_left.bind (run row6980Orientation.signs 125 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483a571a0718431743180316031a174748371838673706387537653815361535431) = box6980_11_gram28_run120 :=
  run_from_eq row6980Orientation.signs 8 117 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483a571a0718431743180316031a174748371838673706387537653815361535431 box6980_11_gram28_run0_eq (run_from_eq row6980Orientation.signs 8 109 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483a571a0718431743180316031a1747483 box6980_11_gram28_run8_eq (run_from_eq row6980Orientation.signs 8 101 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483 box6980_11_gram28_run16_eq (run_from_eq row6980Orientation.signs 8 93 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571 box6980_11_gram28_run24_eq (run_from_eq row6980Orientation.signs 8 85 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286 box6980_11_gram28_run32_eq (run_from_eq row6980Orientation.signs 8 77 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086 box6980_11_gram28_run40_eq (run_from_eq row6980Orientation.signs 8 69 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0 box6980_11_gram28_run48_eq (run_from_eq row6980Orientation.signs 8 61 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170 box6980_11_gram28_run56_eq (run_from_eq row6980Orientation.signs 8 53 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172 box6980_11_gram28_run64_eq (run_from_eq row6980Orientation.signs 8 45 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0 box6980_11_gram28_run72_eq (run_from_eq row6980Orientation.signs 8 37 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172 box6980_11_gram28_run80_eq (run_from_eq row6980Orientation.signs 8 29 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0 box6980_11_gram28_run88_eq (run_from_eq row6980Orientation.signs 8 21 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4 box6980_11_gram28_run96_eq (run_from_eq row6980Orientation.signs 8 13 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461 box6980_11_gram28_run104_eq (run_from_eq row6980Orientation.signs 8 5 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165 box6980_11_gram28_run112_eq (box6980_11_gram28_run120_eq)))))))))))))))

private def box6980_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram28_run120 0 0 3 4 (36530985748625) false).map Grid.toRows)
private def box6980_11_gram28_left : Option (Grid 12) := box6980_11_gram28_leftRows.map Grid.ofRows
private theorem box6980_11_gram28_left_eq : splitChild? row6980Orientation.signs box6980_11_gram28_run120 0 0 3 4 (36530985748625) false = box6980_11_gram28_left := by decide +kernel

private def box6980_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram28_run120 0 0 3 4 (36530985748625) true).map Grid.toRows)
private def box6980_11_gram28_right : Option (Grid 12) := box6980_11_gram28_rightRows.map Grid.ofRows
private theorem box6980_11_gram28_right_eq : splitChild? row6980Orientation.signs box6980_11_gram28_run120 0 0 3 4 (36530985748625) true = box6980_11_gram28_right := by decide +kernel

private def box6980_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_left.bind (run row6980Orientation.signs 2 0xb2a1b261))).map Grid.toRows)
private def box6980_11_gram29_run0 : Option (Grid 12) := box6980_11_gram29_run0Rows.map Grid.ofRows
private theorem box6980_11_gram29_run0_eq : (box6980_11_gram28_left.bind (run row6980Orientation.signs 2 0xb2a1b261)) = box6980_11_gram29_run0 := by decide +kernel

private theorem box6980_11_gram29_run : box6980_11_gram28_left.bind (run row6980Orientation.signs 2 0xb2a1b261) = box6980_11_gram29_run0 :=
  box6980_11_gram29_run0_eq

def box6980_11_gram29 : Tree 12 := .close 2 0xb2a1b261
private theorem box6980_11_gram29_checked : box6980_11_gram29.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram29_run (by decide +kernel)

private def box6980_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram28_right.bind (run row6980Orientation.signs 2 0x65415431))).map Grid.toRows)
private def box6980_11_gram30_run0 : Option (Grid 12) := box6980_11_gram30_run0Rows.map Grid.ofRows
private theorem box6980_11_gram30_run0_eq : (box6980_11_gram28_right.bind (run row6980Orientation.signs 2 0x65415431)) = box6980_11_gram30_run0 := by decide +kernel

private theorem box6980_11_gram30_run : box6980_11_gram28_right.bind (run row6980Orientation.signs 2 0x65415431) = box6980_11_gram30_run0 :=
  box6980_11_gram30_run0_eq

def box6980_11_gram30 : Tree 12 := .close 2 0x65415431
private theorem box6980_11_gram30_checked : box6980_11_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram30_run (by decide +kernel)

def box6980_11_gram28 : Tree 12 := .split 125 0x64baa1b6b1a4a174a172b162b2a1a271b45174a0a2b6a086b165b1a4a174a172b5a1a5715471a071b461a651645174a0a870a2b6a086b165b1a4a174a172b5a1a5715471a071a65174a0a870a2b6b286a086b165b1a4a174a172b562b5a1a571a071a6517251652174a0a87082702170a2b6b286a086a174a172a571a071a651725174a0a87082702170a2b6a086a174a571a071a651725174a0a870a174b162a571a07174a0b1a8a086b1a4a174a17274a0a8702170a2b6b286a086a65172516521a87082702170a571a0717251a2702170b586a875a1747483a571a0718431743180316031a174748371838673706387537653815361535431 3 4 (36530985748625) box6980_11_gram29 box6980_11_gram30
private theorem box6980_11_gram28_checked : box6980_11_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram28_run box6980_11_gram28_left_eq box6980_11_gram28_right_eq box6980_11_gram29_checked box6980_11_gram30_checked

private def box6980_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram27_right.bind (run row6980Orientation.signs 8 0x72513251827021703210b2868265765391439381725165218270217091437251b586718386737063875376538153715361535031))).map Grid.toRows)
private def box6980_11_gram31_run0 : Option (Grid 12) := box6980_11_gram31_run0Rows.map Grid.ofRows
private theorem box6980_11_gram31_run0_eq : (box6980_11_gram27_right.bind (run row6980Orientation.signs 8 0x72513251827021703210b2868265765391439381725165218270217091437251b586718386737063875376538153715361535031)) = box6980_11_gram31_run0 := by decide +kernel

private def box6980_11_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram31_run0.bind (run row6980Orientation.signs 8 0x72513251827021703210b2868265765391439381725165218270217091437251b5867183))).map Grid.toRows)
private def box6980_11_gram31_run8 : Option (Grid 12) := box6980_11_gram31_run8Rows.map Grid.ofRows
private theorem box6980_11_gram31_run8_eq : (box6980_11_gram31_run0.bind (run row6980Orientation.signs 8 0x72513251827021703210b2868265765391439381725165218270217091437251b5867183)) = box6980_11_gram31_run8 := by decide +kernel

private def box6980_11_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram31_run8.bind (run row6980Orientation.signs 8 0x72513251827021703210b2868265765391439381))).map Grid.toRows)
private def box6980_11_gram31_run16 : Option (Grid 12) := box6980_11_gram31_run16Rows.map Grid.ofRows
private theorem box6980_11_gram31_run16_eq : (box6980_11_gram31_run8.bind (run row6980Orientation.signs 8 0x72513251827021703210b2868265765391439381)) = box6980_11_gram31_run16 := by decide +kernel

private def box6980_11_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram31_run16.bind (run row6980Orientation.signs 2 0x72513251))).map Grid.toRows)
private def box6980_11_gram31_run24 : Option (Grid 12) := box6980_11_gram31_run24Rows.map Grid.ofRows
private theorem box6980_11_gram31_run24_eq : (box6980_11_gram31_run16.bind (run row6980Orientation.signs 2 0x72513251)) = box6980_11_gram31_run24 := by decide +kernel

private theorem box6980_11_gram31_run : box6980_11_gram27_right.bind (run row6980Orientation.signs 26 0x72513251827021703210b2868265765391439381725165218270217091437251b586718386737063875376538153715361535031) = box6980_11_gram31_run24 :=
  run_from_eq row6980Orientation.signs 8 18 0x72513251827021703210b2868265765391439381725165218270217091437251b586718386737063875376538153715361535031 box6980_11_gram31_run0_eq (run_from_eq row6980Orientation.signs 8 10 0x72513251827021703210b2868265765391439381725165218270217091437251b5867183 box6980_11_gram31_run8_eq (run_from_eq row6980Orientation.signs 8 2 0x72513251827021703210b2868265765391439381 box6980_11_gram31_run16_eq (box6980_11_gram31_run24_eq)))

private def box6980_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram31_run24 0 0 3 4 (36530985748625) false).map Grid.toRows)
private def box6980_11_gram31_left : Option (Grid 12) := box6980_11_gram31_leftRows.map Grid.ofRows
private theorem box6980_11_gram31_left_eq : splitChild? row6980Orientation.signs box6980_11_gram31_run24 0 0 3 4 (36530985748625) false = box6980_11_gram31_left := by decide +kernel

private def box6980_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram31_run24 0 0 3 4 (36530985748625) true).map Grid.toRows)
private def box6980_11_gram31_right : Option (Grid 12) := box6980_11_gram31_rightRows.map Grid.ofRows
private theorem box6980_11_gram31_right_eq : splitChild? row6980Orientation.signs box6980_11_gram31_run24 0 0 3 4 (36530985748625) true = box6980_11_gram31_right := by decide +kernel

private def box6980_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram31_left.bind (run row6980Orientation.signs 8 0xa2b6a376a651a270a571a071a17474838431743154314031))).map Grid.toRows)
private def box6980_11_gram32_run0 : Option (Grid 12) := box6980_11_gram32_run0Rows.map Grid.ofRows
private theorem box6980_11_gram32_run0_eq : (box6980_11_gram31_left.bind (run row6980Orientation.signs 8 0xa2b6a376a651a270a571a071a17474838431743154314031)) = box6980_11_gram32_run0 := by decide +kernel

private def box6980_11_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram32_run0.bind (run row6980Orientation.signs 4 0xa2b6a376a651a270))).map Grid.toRows)
private def box6980_11_gram32_run8 : Option (Grid 12) := box6980_11_gram32_run8Rows.map Grid.ofRows
private theorem box6980_11_gram32_run8_eq : (box6980_11_gram32_run0.bind (run row6980Orientation.signs 4 0xa2b6a376a651a270)) = box6980_11_gram32_run8 := by decide +kernel

private theorem box6980_11_gram32_run : box6980_11_gram31_left.bind (run row6980Orientation.signs 12 0xa2b6a376a651a270a571a071a17474838431743154314031) = box6980_11_gram32_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0xa2b6a376a651a270a571a071a17474838431743154314031 box6980_11_gram32_run0_eq (box6980_11_gram32_run8_eq)

private def box6980_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram32_run8 0 0 1 5 (-28367132047268) false).map Grid.toRows)
private def box6980_11_gram32_left : Option (Grid 12) := box6980_11_gram32_leftRows.map Grid.ofRows
private theorem box6980_11_gram32_left_eq : splitChild? row6980Orientation.signs box6980_11_gram32_run8 0 0 1 5 (-28367132047268) false = box6980_11_gram32_left := by decide +kernel

private def box6980_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram32_run8 0 0 1 5 (-28367132047268) true).map Grid.toRows)
private def box6980_11_gram32_right : Option (Grid 12) := box6980_11_gram32_rightRows.map Grid.ofRows
private theorem box6980_11_gram32_right_eq : splitChild? row6980Orientation.signs box6980_11_gram32_run8 0 0 1 5 (-28367132047268) true = box6980_11_gram32_right := by decide +kernel

private def box6980_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram32_left.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a174765361537251425180316521742121704230a873706381537153a372a0726052a271725132515031))).map Grid.toRows)
private def box6980_11_gram33_run0 : Option (Grid 12) := box6980_11_gram33_run0Rows.map Grid.ofRows
private theorem box6980_11_gram33_run0_eq : (box6980_11_gram32_left.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a174765361537251425180316521742121704230a873706381537153a372a0726052a271725132515031)) = box6980_11_gram33_run0 := by decide +kernel

private def box6980_11_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram33_run0.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a174765361537251425180316521742121704230a87370638153))).map Grid.toRows)
private def box6980_11_gram33_run8 : Option (Grid 12) := box6980_11_gram33_run8Rows.map Grid.ofRows
private theorem box6980_11_gram33_run8_eq : (box6980_11_gram33_run0.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a174765361537251425180316521742121704230a87370638153)) = box6980_11_gram33_run8 := by decide +kernel

private def box6980_11_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram33_run8.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a1747653615372514251))).map Grid.toRows)
private def box6980_11_gram33_run16 : Option (Grid 12) := box6980_11_gram33_run16Rows.map Grid.ofRows
private theorem box6980_11_gram33_run16_eq : (box6980_11_gram33_run8.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a1747653615372514251)) = box6980_11_gram33_run16 := by decide +kernel

private def box6980_11_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram33_run16.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b432325160516521742154212170))).map Grid.toRows)
private def box6980_11_gram33_run24 : Option (Grid 12) := box6980_11_gram33_run24Rows.map Grid.ofRows
private theorem box6980_11_gram33_run24_eq : (box6980_11_gram33_run16.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b432325160516521742154212170)) = box6980_11_gram33_run24 := by decide +kernel

private def box6980_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram33_run24.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451))).map Grid.toRows)
private def box6980_11_gram33_run32 : Option (Grid 12) := box6980_11_gram33_run32Rows.map Grid.ofRows
private theorem box6980_11_gram33_run32_eq : (box6980_11_gram33_run24.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451)) = box6980_11_gram33_run32 := by decide +kernel

private def box6980_11_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram33_run32.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4))).map Grid.toRows)
private def box6980_11_gram33_run40 : Option (Grid 12) := box6980_11_gram33_run40Rows.map Grid.ofRows
private theorem box6980_11_gram33_run40_eq : (box6980_11_gram33_run32.bind (run row6980Orientation.signs 8 0x70a474634063765364baa086b465a651b451a87064bab1a4)) = box6980_11_gram33_run40 := by decide +kernel

private def box6980_11_gram33_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram33_run40.bind (run row6980Orientation.signs 4 0x70a4746340637653))).map Grid.toRows)
private def box6980_11_gram33_run48 : Option (Grid 12) := box6980_11_gram33_run48Rows.map Grid.ofRows
private theorem box6980_11_gram33_run48_eq : (box6980_11_gram33_run40.bind (run row6980Orientation.signs 4 0x70a4746340637653)) = box6980_11_gram33_run48 := by decide +kernel

private theorem box6980_11_gram33_run : box6980_11_gram32_left.bind (run row6980Orientation.signs 52 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a174765361537251425180316521742121704230a873706381537153a372a0726052a271725132515031) = box6980_11_gram33_run48 :=
  run_from_eq row6980Orientation.signs 8 44 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a174765361537251425180316521742121704230a873706381537153a372a0726052a271725132515031 box6980_11_gram33_run0_eq (run_from_eq row6980Orientation.signs 8 36 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a174765361537251425180316521742121704230a87370638153 box6980_11_gram33_run8_eq (run_from_eq row6980Orientation.signs 8 28 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a1747653615372514251 box6980_11_gram33_run16_eq (run_from_eq row6980Orientation.signs 8 20 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b432325160516521742154212170 box6980_11_gram33_run24_eq (run_from_eq row6980Orientation.signs 8 12 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451 box6980_11_gram33_run32_eq (run_from_eq row6980Orientation.signs 8 4 0x70a474634063765364baa086b465a651b451a87064bab1a4 box6980_11_gram33_run40_eq (box6980_11_gram33_run48_eq))))))

def box6980_11_gram33 : Tree 12 := .close 52 0x70a474634063765364baa086b465a651b451a87064bab1a4a1746153b562b162a571a071a6516451b143b4323251605165217421542121703210b286b376a174765361537251425180316521742121704230a873706381537153a372a0726052a271725132515031
private theorem box6980_11_gram33_checked : box6980_11_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram33_run (by decide +kernel)

private def box6980_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram32_right.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410b376a873706376536153a372a072b5626052a271725142513251543150316521))).map Grid.toRows)
private def box6980_11_gram34_run0 : Option (Grid 12) := box6980_11_gram34_run0Rows.map Grid.ofRows
private theorem box6980_11_gram34_run0_eq : (box6980_11_gram32_right.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410b376a873706376536153a372a072b5626052a271725142513251543150316521)) = box6980_11_gram34_run0 := by decide +kernel

private def box6980_11_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram34_run0.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410b376a873706376536153a372a072b562))).map Grid.toRows)
private def box6980_11_gram34_run8 : Option (Grid 12) := box6980_11_gram34_run8Rows.map Grid.ofRows
private theorem box6980_11_gram34_run8_eq : (box6980_11_gram34_run0.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410b376a873706376536153a372a072b562)) = box6980_11_gram34_run8 := by decide +kernel

private def box6980_11_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram34_run8.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410))).map Grid.toRows)
private def box6980_11_gram34_run16 : Option (Grid 12) := box6980_11_gram34_run16Rows.map Grid.ofRows
private theorem box6980_11_gram34_run16_eq : (box6980_11_gram34_run8.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410)) = box6980_11_gram34_run16 := by decide +kernel

private def box6980_11_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram34_run16.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162))).map Grid.toRows)
private def box6980_11_gram34_run24 : Option (Grid 12) := box6980_11_gram34_run24Rows.map Grid.ofRows
private theorem box6980_11_gram34_run24_eq : (box6980_11_gram34_run16.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162)) = box6980_11_gram34_run24 := by decide +kernel

private def box6980_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram34_run24.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562))).map Grid.toRows)
private def box6980_11_gram34_run32 : Option (Grid 12) := box6980_11_gram34_run32Rows.map Grid.ofRows
private theorem box6980_11_gram34_run32_eq : (box6980_11_gram34_run24.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b4657653b562)) = box6980_11_gram34_run32 := by decide +kernel

private theorem box6980_11_gram34_run : box6980_11_gram32_right.bind (run row6980Orientation.signs 40 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410b376a873706376536153a372a072b5626052a271725142513251543150316521) = box6980_11_gram34_run32 :=
  run_from_eq row6980Orientation.signs 8 32 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410b376a873706376536153a372a072b5626052a271725142513251543150316521 box6980_11_gram34_run0_eq (run_from_eq row6980Orientation.signs 8 24 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410b376a873706376536153a372a072b562 box6980_11_gram34_run8_eq (run_from_eq row6980Orientation.signs 8 16 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410 box6980_11_gram34_run16_eq (run_from_eq row6980Orientation.signs 8 8 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162 box6980_11_gram34_run24_eq (box6980_11_gram34_run32_eq))))

def box6980_11_gram34 : Tree 12 := .close 40 0x70a47463406364baa086b4657653b562a651b4516451a87064baa086b1a4b162b152b43260316521a870217042305410b376a873706376536153a372a072b5626052a271725142513251543150316521
private theorem box6980_11_gram34_checked : box6980_11_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram34_run (by decide +kernel)

def box6980_11_gram32 : Tree 12 := .split 12 0xa2b6a376a651a270a571a071a17474838431743154314031 1 5 (-28367132047268) box6980_11_gram33 box6980_11_gram34
private theorem box6980_11_gram32_checked : box6980_11_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram32_run box6980_11_gram32_left_eq box6980_11_gram32_right_eq box6980_11_gram33_checked box6980_11_gram34_checked

private def box6980_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram31_right.bind (run row6980Orientation.signs 8 0x8094907290524052974242304298978592857453954184315431403154214230))).map Grid.toRows)
private def box6980_11_gram35_run0 : Option (Grid 12) := box6980_11_gram35_run0Rows.map Grid.ofRows
private theorem box6980_11_gram35_run0_eq : (box6980_11_gram31_right.bind (run row6980Orientation.signs 8 0x8094907290524052974242304298978592857453954184315431403154214230)) = box6980_11_gram35_run0 := by decide +kernel

private def box6980_11_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram35_run0.bind (run row6980Orientation.signs 8 0x80949072905240529742423042989785))).map Grid.toRows)
private def box6980_11_gram35_run8 : Option (Grid 12) := box6980_11_gram35_run8Rows.map Grid.ofRows
private theorem box6980_11_gram35_run8_eq : (box6980_11_gram35_run0.bind (run row6980Orientation.signs 8 0x80949072905240529742423042989785)) = box6980_11_gram35_run8 := by decide +kernel

private theorem box6980_11_gram35_run : box6980_11_gram31_right.bind (run row6980Orientation.signs 16 0x8094907290524052974242304298978592857453954184315431403154214230) = box6980_11_gram35_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x8094907290524052974242304298978592857453954184315431403154214230 box6980_11_gram35_run0_eq (box6980_11_gram35_run8_eq)

def box6980_11_gram35 : Tree 12 := .close 16 0x8094907290524052974242304298978592857453954184315431403154214230
private theorem box6980_11_gram35_checked : box6980_11_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram35_run (by decide +kernel)

def box6980_11_gram31 : Tree 12 := .split 26 0x72513251827021703210b2868265765391439381725165218270217091437251b586718386737063875376538153715361535031 3 4 (36530985748625) box6980_11_gram32 box6980_11_gram35
private theorem box6980_11_gram31_checked : box6980_11_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram31_run box6980_11_gram31_left_eq box6980_11_gram31_right_eq box6980_11_gram32_checked box6980_11_gram35_checked

def box6980_11_gram27 : Tree 12 := .split 0 0x0 3 5 (-89780622273327) box6980_11_gram28 box6980_11_gram31
private theorem box6980_11_gram27_checked : box6980_11_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram27_run box6980_11_gram27_left_eq box6980_11_gram27_right_eq box6980_11_gram28_checked box6980_11_gram31_checked

private def box6980_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram26_right.bind (run row6980Orientation.signs 8 0x72515421827042303261217061537251))).map Grid.toRows)
private def box6980_11_gram36_run0 : Option (Grid 12) := box6980_11_gram36_run0Rows.map Grid.ofRows
private theorem box6980_11_gram36_run0_eq : (box6980_11_gram26_right.bind (run row6980Orientation.signs 8 0x72515421827042303261217061537251)) = box6980_11_gram36_run0 := by decide +kernel

private theorem box6980_11_gram36_run : box6980_11_gram26_right.bind (run row6980Orientation.signs 8 0x72515421827042303261217061537251) = box6980_11_gram36_run0 :=
  box6980_11_gram36_run0_eq

private def box6980_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram36_run0 0 0 3 5 (-89780622273327) false).map Grid.toRows)
private def box6980_11_gram36_left : Option (Grid 12) := box6980_11_gram36_leftRows.map Grid.ofRows
private theorem box6980_11_gram36_left_eq : splitChild? row6980Orientation.signs box6980_11_gram36_run0 0 0 3 5 (-89780622273327) false = box6980_11_gram36_left := by decide +kernel

private def box6980_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram36_run0 0 0 3 5 (-89780622273327) true).map Grid.toRows)
private def box6980_11_gram36_right : Option (Grid 12) := box6980_11_gram36_rightRows.map Grid.ofRows
private theorem box6980_11_gram36_right_eq : splitChild? row6980Orientation.signs box6980_11_gram36_run0 0 0 3 5 (-89780622273327) true = box6980_11_gram36_right := by decide +kernel

private def box6980_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram36_left.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a07176517251843174318031603165212170b586a1747483718371637063875376537453815361535431))).map Grid.toRows)
private def box6980_11_gram37_run0 : Option (Grid 12) := box6980_11_gram37_run0Rows.map Grid.ofRows
private theorem box6980_11_gram37_run0_eq : (box6980_11_gram36_left.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a07176517251843174318031603165212170b586a1747483718371637063875376537453815361535431)) = box6980_11_gram37_run0 := by decide +kernel

private def box6980_11_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run0.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a07176517251843174318031603165212170b586a17474837183))).map Grid.toRows)
private def box6980_11_gram37_run8 : Option (Grid 12) := box6980_11_gram37_run8Rows.map Grid.ofRows
private theorem box6980_11_gram37_run8_eq : (box6980_11_gram37_run0.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a07176517251843174318031603165212170b586a17474837183)) = box6980_11_gram37_run8 := by decide +kernel

private def box6980_11_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run8.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a0717651725184317431))).map Grid.toRows)
private def box6980_11_gram37_run16 : Option (Grid 12) := box6980_11_gram37_run16Rows.map Grid.ofRows
private theorem box6980_11_gram37_run16_eq : (box6980_11_gram37_run8.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a0717651725184317431)) = box6980_11_gram37_run16 := by decide +kernel

private def box6980_11_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run16.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063))).map Grid.toRows)
private def box6980_11_gram37_run24 : Option (Grid 12) := box6980_11_gram37_run24Rows.map Grid.ofRows
private theorem box6980_11_gram37_run24_eq : (box6980_11_gram37_run16.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063)) = box6980_11_gram37_run24 := by decide +kernel

private def box6980_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run24.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a2708270))).map Grid.toRows)
private def box6980_11_gram37_run32 : Option (Grid 12) := box6980_11_gram37_run32Rows.map Grid.ofRows
private theorem box6980_11_gram37_run32_eq : (box6980_11_gram37_run24.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a2708270)) = box6980_11_gram37_run32 := by decide +kernel

private def box6980_11_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run32.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571))).map Grid.toRows)
private def box6980_11_gram37_run40 : Option (Grid 12) := box6980_11_gram37_run40Rows.map Grid.ofRows
private theorem box6980_11_gram37_run40_eq : (box6980_11_gram37_run32.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571)) = box6980_11_gram37_run40 := by decide +kernel

private def box6980_11_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run40.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165))).map Grid.toRows)
private def box6980_11_gram37_run48 : Option (Grid 12) := box6980_11_gram37_run48Rows.map Grid.ofRows
private theorem box6980_11_gram37_run48_eq : (box6980_11_gram37_run40.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165)) = box6980_11_gram37_run48 := by decide +kernel

private def box6980_11_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run48.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a65176517251))).map Grid.toRows)
private def box6980_11_gram37_run56 : Option (Grid 12) := box6980_11_gram37_run56Rows.map Grid.ofRows
private theorem box6980_11_gram37_run56_eq : (box6980_11_gram37_run48.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a65176517251)) = box6980_11_gram37_run56 := by decide +kernel

private def box6980_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run56.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172))).map Grid.toRows)
private def box6980_11_gram37_run64 : Option (Grid 12) := box6980_11_gram37_run64Rows.map Grid.ofRows
private theorem box6980_11_gram37_run64_eq : (box6980_11_gram37_run56.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172)) = box6980_11_gram37_run64 := by decide +kernel

private def box6980_11_gram37_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run64.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6))).map Grid.toRows)
private def box6980_11_gram37_run72 : Option (Grid 12) := box6980_11_gram37_run72Rows.map Grid.ofRows
private theorem box6980_11_gram37_run72_eq : (box6980_11_gram37_run64.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6)) = box6980_11_gram37_run72 := by decide +kernel

private def box6980_11_gram37_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run72.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b461))).map Grid.toRows)
private def box6980_11_gram37_run80 : Option (Grid 12) := box6980_11_gram37_run80Rows.map Grid.ofRows
private theorem box6980_11_gram37_run80_eq : (box6980_11_gram37_run72.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b461)) = box6980_11_gram37_run80 := by decide +kernel

private def box6980_11_gram37_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run80.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286))).map Grid.toRows)
private def box6980_11_gram37_run88 : Option (Grid 12) := box6980_11_gram37_run88Rows.map Grid.ofRows
private theorem box6980_11_gram37_run88_eq : (box6980_11_gram37_run80.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286)) = box6980_11_gram37_run88 := by decide +kernel

private def box6980_11_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run88.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b461))).map Grid.toRows)
private def box6980_11_gram37_run96 : Option (Grid 12) := box6980_11_gram37_run96Rows.map Grid.ofRows
private theorem box6980_11_gram37_run96_eq : (box6980_11_gram37_run88.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b461)) = box6980_11_gram37_run96 := by decide +kernel

private def box6980_11_gram37_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run96.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6))).map Grid.toRows)
private def box6980_11_gram37_run104 : Option (Grid 12) := box6980_11_gram37_run104Rows.map Grid.ofRows
private theorem box6980_11_gram37_run104_eq : (box6980_11_gram37_run96.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6)) = box6980_11_gram37_run104 := by decide +kernel

private def box6980_11_gram37_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run104.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165))).map Grid.toRows)
private def box6980_11_gram37_run112 : Option (Grid 12) := box6980_11_gram37_run112Rows.map Grid.ofRows
private theorem box6980_11_gram37_run112_eq : (box6980_11_gram37_run104.bind (run row6980Orientation.signs 8 0xb152b2a1b571a271b561b721a2b6a1b6b165)) = box6980_11_gram37_run112 := by decide +kernel

private def box6980_11_gram37_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram37_run112.bind (run row6980Orientation.signs 1 0xb152))).map Grid.toRows)
private def box6980_11_gram37_run120 : Option (Grid 12) := box6980_11_gram37_run120Rows.map Grid.ofRows
private theorem box6980_11_gram37_run120_eq : (box6980_11_gram37_run112.bind (run row6980Orientation.signs 1 0xb152)) = box6980_11_gram37_run120 := by decide +kernel

private theorem box6980_11_gram37_run : box6980_11_gram36_left.bind (run row6980Orientation.signs 121 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a07176517251843174318031603165212170b586a1747483718371637063875376537453815361535431) = box6980_11_gram37_run120 :=
  run_from_eq row6980Orientation.signs 8 113 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a07176517251843174318031603165212170b586a1747483718371637063875376537453815361535431 box6980_11_gram37_run0_eq (run_from_eq row6980Orientation.signs 8 105 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a07176517251843174318031603165212170b586a17474837183 box6980_11_gram37_run8_eq (run_from_eq row6980Orientation.signs 8 97 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a0717651725184317431 box6980_11_gram37_run16_eq (run_from_eq row6980Orientation.signs 8 89 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063 box6980_11_gram37_run24_eq (run_from_eq row6980Orientation.signs 8 81 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a2708270 box6980_11_gram37_run32_eq (run_from_eq row6980Orientation.signs 8 73 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571 box6980_11_gram37_run40_eq (run_from_eq row6980Orientation.signs 8 65 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165 box6980_11_gram37_run48_eq (run_from_eq row6980Orientation.signs 8 57 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a65176517251 box6980_11_gram37_run56_eq (run_from_eq row6980Orientation.signs 8 49 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172 box6980_11_gram37_run64_eq (run_from_eq row6980Orientation.signs 8 41 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6 box6980_11_gram37_run72_eq (run_from_eq row6980Orientation.signs 8 33 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b461 box6980_11_gram37_run80_eq (run_from_eq row6980Orientation.signs 8 25 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286 box6980_11_gram37_run88_eq (run_from_eq row6980Orientation.signs 8 17 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b461 box6980_11_gram37_run96_eq (run_from_eq row6980Orientation.signs 8 9 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6 box6980_11_gram37_run104_eq (run_from_eq row6980Orientation.signs 8 1 0xb152b2a1b571a271b561b721a2b6a1b6b165 box6980_11_gram37_run112_eq (box6980_11_gram37_run120_eq)))))))))))))))

def box6980_11_gram37 : Tree 12 := .close 121 0xb152b2a1b571a271b561b721a2b6a1b6b165b1a4a174a172b5a1b451b25174a0a2b6a086b165b1a4b432b5a1a571a071b4613261a651b35142513251a8702170b286b165b1a4a174a172b562b5a1a571b46172516521542174a0827021704230a2b6b286a086b165b1a4a17471637063a172b562b5a1a571b4613261a651765172516521a87082702170a2b6b286a176b165a873867371637063a372b562b5a1a571a271a071a651765172516521a270827021706430b165b1a4a174748371637063b562b152a571a07176517251843174318031603165212170b586a1747483718371637063875376537453815361535431
private theorem box6980_11_gram37_checked : box6980_11_gram37.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram37_run (by decide +kernel)

private def box6980_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram36_right.bind (run row6980Orientation.signs 8 0xb1655072b562b0623251605165212170b286b3767653b162b1527251652182702170b586b286867370638753765381537153615360525031))).map Grid.toRows)
private def box6980_11_gram38_run0 : Option (Grid 12) := box6980_11_gram38_run0Rows.map Grid.ofRows
private theorem box6980_11_gram38_run0_eq : (box6980_11_gram36_right.bind (run row6980Orientation.signs 8 0xb1655072b562b0623251605165212170b286b3767653b162b1527251652182702170b586b286867370638753765381537153615360525031)) = box6980_11_gram38_run0 := by decide +kernel

private def box6980_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram38_run0.bind (run row6980Orientation.signs 8 0xb1655072b562b0623251605165212170b286b3767653b162b1527251652182702170b586b2868673))).map Grid.toRows)
private def box6980_11_gram38_run8 : Option (Grid 12) := box6980_11_gram38_run8Rows.map Grid.ofRows
private theorem box6980_11_gram38_run8_eq : (box6980_11_gram38_run0.bind (run row6980Orientation.signs 8 0xb1655072b562b0623251605165212170b286b3767653b162b1527251652182702170b586b2868673)) = box6980_11_gram38_run8 := by decide +kernel

private def box6980_11_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram38_run8.bind (run row6980Orientation.signs 8 0xb1655072b562b0623251605165212170b286b3767653b162))).map Grid.toRows)
private def box6980_11_gram38_run16 : Option (Grid 12) := box6980_11_gram38_run16Rows.map Grid.ofRows
private theorem box6980_11_gram38_run16_eq : (box6980_11_gram38_run8.bind (run row6980Orientation.signs 8 0xb1655072b562b0623251605165212170b286b3767653b162)) = box6980_11_gram38_run16 := by decide +kernel

private def box6980_11_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram38_run16.bind (run row6980Orientation.signs 4 0xb1655072b562b062))).map Grid.toRows)
private def box6980_11_gram38_run24 : Option (Grid 12) := box6980_11_gram38_run24Rows.map Grid.ofRows
private theorem box6980_11_gram38_run24_eq : (box6980_11_gram38_run16.bind (run row6980Orientation.signs 4 0xb1655072b562b062)) = box6980_11_gram38_run24 := by decide +kernel

private theorem box6980_11_gram38_run : box6980_11_gram36_right.bind (run row6980Orientation.signs 28 0xb1655072b562b0623251605165212170b286b3767653b162b1527251652182702170b586b286867370638753765381537153615360525031) = box6980_11_gram38_run24 :=
  run_from_eq row6980Orientation.signs 8 20 0xb1655072b562b0623251605165212170b286b3767653b162b1527251652182702170b586b286867370638753765381537153615360525031 box6980_11_gram38_run0_eq (run_from_eq row6980Orientation.signs 8 12 0xb1655072b562b0623251605165212170b286b3767653b162b1527251652182702170b586b2868673 box6980_11_gram38_run8_eq (run_from_eq row6980Orientation.signs 8 4 0xb1655072b562b0623251605165212170b286b3767653b162 box6980_11_gram38_run16_eq (box6980_11_gram38_run24_eq)))

private def box6980_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram38_run24 0 0 3 4 (36530985748625) false).map Grid.toRows)
private def box6980_11_gram38_left : Option (Grid 12) := box6980_11_gram38_leftRows.map Grid.ofRows
private theorem box6980_11_gram38_left_eq : splitChild? row6980Orientation.signs box6980_11_gram38_run24 0 0 3 4 (36530985748625) false = box6980_11_gram38_left := by decide +kernel

private def box6980_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram38_run24 0 0 3 4 (36530985748625) true).map Grid.toRows)
private def box6980_11_gram38_right : Option (Grid 12) := box6980_11_gram38_rightRows.map Grid.ofRows
private theorem box6980_11_gram38_right_eq : splitChild? row6980Orientation.signs box6980_11_gram38_run24 0 0 3 4 (36530985748625) true = box6980_11_gram38_right := by decide +kernel

private def box6980_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram38_left.bind (run row6980Orientation.signs 8 0xb432a571b46164304230b1a4a174748342518431743154314031))).map Grid.toRows)
private def box6980_11_gram39_run0 : Option (Grid 12) := box6980_11_gram39_run0Rows.map Grid.ofRows
private theorem box6980_11_gram39_run0_eq : (box6980_11_gram38_left.bind (run row6980Orientation.signs 8 0xb432a571b46164304230b1a4a174748342518431743154314031)) = box6980_11_gram39_run0 := by decide +kernel

private def box6980_11_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram39_run0.bind (run row6980Orientation.signs 5 0xb432a571b46164304230))).map Grid.toRows)
private def box6980_11_gram39_run8 : Option (Grid 12) := box6980_11_gram39_run8Rows.map Grid.ofRows
private theorem box6980_11_gram39_run8_eq : (box6980_11_gram39_run0.bind (run row6980Orientation.signs 5 0xb432a571b46164304230)) = box6980_11_gram39_run8 := by decide +kernel

private theorem box6980_11_gram39_run : box6980_11_gram38_left.bind (run row6980Orientation.signs 13 0xb432a571b46164304230b1a4a174748342518431743154314031) = box6980_11_gram39_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0xb432a571b46164304230b1a4a174748342518431743154314031 box6980_11_gram39_run0_eq (box6980_11_gram39_run8_eq)

private def box6980_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram39_run8 0 0 1 5 (-15620694684132) false).map Grid.toRows)
private def box6980_11_gram39_left : Option (Grid 12) := box6980_11_gram39_leftRows.map Grid.ofRows
private theorem box6980_11_gram39_left_eq : splitChild? row6980Orientation.signs box6980_11_gram39_run8 0 0 1 5 (-15620694684132) false = box6980_11_gram39_left := by decide +kernel

private def box6980_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram39_run8 0 0 1 5 (-15620694684132) true).map Grid.toRows)
private def box6980_11_gram39_right : Option (Grid 12) := box6980_11_gram39_rightRows.map Grid.ofRows
private theorem box6980_11_gram39_right_eq : splitChild? row6980Orientation.signs box6980_11_gram39_run8 0 0 1 5 (-15620694684132) true = box6980_11_gram39_right := by decide +kernel

private def box6980_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram39_left.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430541064baa2b6b465a17470637153b5626052a651b45164517251503165215410))).map Grid.toRows)
private def box6980_11_gram40_run0 : Option (Grid 12) := box6980_11_gram40_run0Rows.map Grid.ofRows
private theorem box6980_11_gram40_run0_eq : (box6980_11_gram39_left.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430541064baa2b6b465a17470637153b5626052a651b45164517251503165215410)) = box6980_11_gram40_run0 := by decide +kernel

private def box6980_11_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram40_run0.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430541064baa2b6b465a17470637153b562))).map Grid.toRows)
private def box6980_11_gram40_run8 : Option (Grid 12) := box6980_11_gram40_run8Rows.map Grid.ofRows
private theorem box6980_11_gram40_run8_eq : (box6980_11_gram40_run0.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430541064baa2b6b465a17470637153b562)) = box6980_11_gram40_run8 := by decide +kernel

private def box6980_11_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram40_run8.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430))).map Grid.toRows)
private def box6980_11_gram40_run16 : Option (Grid 12) := box6980_11_gram40_run16Rows.map Grid.ofRows
private theorem box6980_11_gram40_run16_eq : (box6980_11_gram40_run8.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430)) = box6980_11_gram40_run16 := by decide +kernel

private def box6980_11_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram40_run16.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654))).map Grid.toRows)
private def box6980_11_gram40_run24 : Option (Grid 12) := box6980_11_gram40_run24Rows.map Grid.ofRows
private theorem box6980_11_gram40_run24_eq : (box6980_11_gram40_run16.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654)) = box6980_11_gram40_run24 := by decide +kernel

private def box6980_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram40_run24.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a271))).map Grid.toRows)
private def box6980_11_gram40_run32 : Option (Grid 12) := box6980_11_gram40_run32Rows.map Grid.ofRows
private theorem box6980_11_gram40_run32_eq : (box6980_11_gram40_run24.bind (run row6980Orientation.signs 8 0xa764a654a5736473547374637653764374a2a372a342a271)) = box6980_11_gram40_run32 := by decide +kernel

private def box6980_11_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram40_run32.bind (run row6980Orientation.signs 4 0xa764a654a5736473))).map Grid.toRows)
private def box6980_11_gram40_run40 : Option (Grid 12) := box6980_11_gram40_run40Rows.map Grid.ofRows
private theorem box6980_11_gram40_run40_eq : (box6980_11_gram40_run32.bind (run row6980Orientation.signs 4 0xa764a654a5736473)) = box6980_11_gram40_run40 := by decide +kernel

private theorem box6980_11_gram40_run : box6980_11_gram39_left.bind (run row6980Orientation.signs 44 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430541064baa2b6b465a17470637153b5626052a651b45164517251503165215410) = box6980_11_gram40_run40 :=
  run_from_eq row6980Orientation.signs 8 36 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430541064baa2b6b465a17470637153b5626052a651b45164517251503165215410 box6980_11_gram40_run0_eq (run_from_eq row6980Orientation.signs 8 28 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430541064baa2b6b465a17470637153b562 box6980_11_gram40_run8_eq (run_from_eq row6980Orientation.signs 8 20 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430 box6980_11_gram40_run16_eq (run_from_eq row6980Orientation.signs 8 12 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654 box6980_11_gram40_run24_eq (run_from_eq row6980Orientation.signs 8 4 0xa764a654a5736473547374637653764374a2a372a342a271 box6980_11_gram40_run32_eq (box6980_11_gram40_run40_eq)))))

def box6980_11_gram40 : Tree 12 := .close 44 0xa764a654a5736473547374637653764374a2a372a342a2715461a26142617251423064bab465a654a1544253a57154613251652121706430541064baa2b6b465a17470637153b5626052a651b45164517251503165215410
private theorem box6980_11_gram40_checked : box6980_11_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram40_run (by decide +kernel)

private def box6980_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram39_right.bind (run row6980Orientation.signs 8 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430541064baa174706371536153b5626052b432a651725142513251543150316521))).map Grid.toRows)
private def box6980_11_gram41_run0 : Option (Grid 12) := box6980_11_gram41_run0Rows.map Grid.ofRows
private theorem box6980_11_gram41_run0_eq : (box6980_11_gram39_right.bind (run row6980Orientation.signs 8 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430541064baa174706371536153b5626052b432a651725142513251543150316521)) = box6980_11_gram41_run0 := by decide +kernel

private def box6980_11_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram41_run0.bind (run row6980Orientation.signs 8 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430541064baa174706371536153b5626052))).map Grid.toRows)
private def box6980_11_gram41_run8 : Option (Grid 12) := box6980_11_gram41_run8Rows.map Grid.ofRows
private theorem box6980_11_gram41_run8_eq : (box6980_11_gram41_run0.bind (run row6980Orientation.signs 8 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430541064baa174706371536153b5626052)) = box6980_11_gram41_run8 := by decide +kernel

private def box6980_11_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram41_run8.bind (run row6980Orientation.signs 8 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430))).map Grid.toRows)
private def box6980_11_gram41_run16 : Option (Grid 12) := box6980_11_gram41_run16Rows.map Grid.ofRows
private theorem box6980_11_gram41_run16_eq : (box6980_11_gram41_run8.bind (run row6980Orientation.signs 8 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430)) = box6980_11_gram41_run16 := by decide +kernel

private def box6980_11_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram41_run16.bind (run row6980Orientation.signs 8 0x71a474637653a1727251217064baa2b6b286))).map Grid.toRows)
private def box6980_11_gram41_run24 : Option (Grid 12) := box6980_11_gram41_run24Rows.map Grid.ofRows
private theorem box6980_11_gram41_run24_eq : (box6980_11_gram41_run16.bind (run row6980Orientation.signs 8 0x71a474637653a1727251217064baa2b6b286)) = box6980_11_gram41_run24 := by decide +kernel

private def box6980_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram41_run24.bind (run row6980Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box6980_11_gram41_run32 : Option (Grid 12) := box6980_11_gram41_run32Rows.map Grid.ofRows
private theorem box6980_11_gram41_run32_eq : (box6980_11_gram41_run24.bind (run row6980Orientation.signs 1 0x71a4)) = box6980_11_gram41_run32 := by decide +kernel

private theorem box6980_11_gram41_run : box6980_11_gram39_right.bind (run row6980Orientation.signs 33 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430541064baa174706371536153b5626052b432a651725142513251543150316521) = box6980_11_gram41_run32 :=
  run_from_eq row6980Orientation.signs 8 25 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430541064baa174706371536153b5626052b432a651725142513251543150316521 box6980_11_gram41_run0_eq (run_from_eq row6980Orientation.signs 8 17 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430541064baa174706371536153b5626052 box6980_11_gram41_run8_eq (run_from_eq row6980Orientation.signs 8 9 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430 box6980_11_gram41_run16_eq (run_from_eq row6980Orientation.signs 8 1 0x71a474637653a1727251217064baa2b6b286 box6980_11_gram41_run24_eq (box6980_11_gram41_run32_eq))))

def box6980_11_gram41 : Tree 12 := .close 33 0x71a474637653a1727251217064baa2b6b286b465a651b45172516521827021706430541064baa174706371536153b5626052b432a651725142513251543150316521
private theorem box6980_11_gram41_checked : box6980_11_gram41.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram41_run (by decide +kernel)

def box6980_11_gram39 : Tree 12 := .split 13 0xb432a571b46164304230b1a4a174748342518431743154314031 1 5 (-15620694684132) box6980_11_gram40 box6980_11_gram41
private theorem box6980_11_gram39_checked : box6980_11_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram39_run box6980_11_gram39_left_eq box6980_11_gram39_right_eq box6980_11_gram40_checked box6980_11_gram41_checked

private def box6980_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram38_right.bind (run row6980Orientation.signs 8 0x64b99685954364515431b47054109384748384314031))).map Grid.toRows)
private def box6980_11_gram42_run0 : Option (Grid 12) := box6980_11_gram42_run0Rows.map Grid.ofRows
private theorem box6980_11_gram42_run0_eq : (box6980_11_gram38_right.bind (run row6980Orientation.signs 8 0x64b99685954364515431b47054109384748384314031)) = box6980_11_gram42_run0 := by decide +kernel

private def box6980_11_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram42_run0.bind (run row6980Orientation.signs 3 0x64b996859543))).map Grid.toRows)
private def box6980_11_gram42_run8 : Option (Grid 12) := box6980_11_gram42_run8Rows.map Grid.ofRows
private theorem box6980_11_gram42_run8_eq : (box6980_11_gram42_run0.bind (run row6980Orientation.signs 3 0x64b996859543)) = box6980_11_gram42_run8 := by decide +kernel

private theorem box6980_11_gram42_run : box6980_11_gram38_right.bind (run row6980Orientation.signs 11 0x64b99685954364515431b47054109384748384314031) = box6980_11_gram42_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x64b99685954364515431b47054109384748384314031 box6980_11_gram42_run0_eq (box6980_11_gram42_run8_eq)

def box6980_11_gram42 : Tree 12 := .close 11 0x64b99685954364515431b47054109384748384314031
private theorem box6980_11_gram42_checked : box6980_11_gram42.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram42_run (by decide +kernel)

def box6980_11_gram38 : Tree 12 := .split 28 0xb1655072b562b0623251605165212170b286b3767653b162b1527251652182702170b586b286867370638753765381537153615360525031 3 4 (36530985748625) box6980_11_gram39 box6980_11_gram42
private theorem box6980_11_gram38_checked : box6980_11_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram38_run box6980_11_gram38_left_eq box6980_11_gram38_right_eq box6980_11_gram39_checked box6980_11_gram42_checked

def box6980_11_gram36 : Tree 12 := .split 8 0x72515421827042303261217061537251 3 5 (-89780622273327) box6980_11_gram37 box6980_11_gram38
private theorem box6980_11_gram36_checked : box6980_11_gram36.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram36_run box6980_11_gram36_left_eq box6980_11_gram36_right_eq box6980_11_gram37_checked box6980_11_gram38_checked

def box6980_11_gram26 : Tree 12 := .split 2 0x42104031 1 5 (-21993913365700) box6980_11_gram27 box6980_11_gram36
private theorem box6980_11_gram26_checked : box6980_11_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram26_run box6980_11_gram26_left_eq box6980_11_gram26_right_eq box6980_11_gram27_checked box6980_11_gram36_checked

private def box6980_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram25_right.bind (run row6980Orientation.signs 5 0x91435410938484314031))).map Grid.toRows)
private def box6980_11_gram43_run0 : Option (Grid 12) := box6980_11_gram43_run0Rows.map Grid.ofRows
private theorem box6980_11_gram43_run0_eq : (box6980_11_gram25_right.bind (run row6980Orientation.signs 5 0x91435410938484314031)) = box6980_11_gram43_run0 := by decide +kernel

private theorem box6980_11_gram43_run : box6980_11_gram25_right.bind (run row6980Orientation.signs 5 0x91435410938484314031) = box6980_11_gram43_run0 :=
  box6980_11_gram43_run0_eq

private def box6980_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram43_run0 0 0 1 5 (-21993913365700) false).map Grid.toRows)
private def box6980_11_gram43_left : Option (Grid 12) := box6980_11_gram43_leftRows.map Grid.ofRows
private theorem box6980_11_gram43_left_eq : splitChild? row6980Orientation.signs box6980_11_gram43_run0 0 0 1 5 (-21993913365700) false = box6980_11_gram43_left := by decide +kernel

private def box6980_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram43_run0 0 0 1 5 (-21993913365700) true).map Grid.toRows)
private def box6980_11_gram43_right : Option (Grid 12) := box6980_11_gram43_rightRows.map Grid.ofRows
private theorem box6980_11_gram43_right_eq : splitChild? row6980Orientation.signs box6980_11_gram43_run0 0 0 1 5 (-21993913365700) true = box6980_11_gram43_right := by decide +kernel

private def box6980_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram43_left.bind (run row6980Orientation.signs 8 0x21b6b265b194b5646154549395439143917264bab5989785938592859543a65164516521b470217054989385a574a1747453954395415431))).map Grid.toRows)
private def box6980_11_gram44_run0 : Option (Grid 12) := box6980_11_gram44_run0Rows.map Grid.ofRows
private theorem box6980_11_gram44_run0_eq : (box6980_11_gram43_left.bind (run row6980Orientation.signs 8 0x21b6b265b194b5646154549395439143917264bab5989785938592859543a65164516521b470217054989385a574a1747453954395415431)) = box6980_11_gram44_run0 := by decide +kernel

private def box6980_11_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram44_run0.bind (run row6980Orientation.signs 8 0x21b6b265b194b5646154549395439143917264bab5989785938592859543a65164516521b4702170))).map Grid.toRows)
private def box6980_11_gram44_run8 : Option (Grid 12) := box6980_11_gram44_run8Rows.map Grid.ofRows
private theorem box6980_11_gram44_run8_eq : (box6980_11_gram44_run0.bind (run row6980Orientation.signs 8 0x21b6b265b194b5646154549395439143917264bab5989785938592859543a65164516521b4702170)) = box6980_11_gram44_run8 := by decide +kernel

private def box6980_11_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram44_run8.bind (run row6980Orientation.signs 8 0x21b6b265b194b5646154549395439143917264bab5989785))).map Grid.toRows)
private def box6980_11_gram44_run16 : Option (Grid 12) := box6980_11_gram44_run16Rows.map Grid.ofRows
private theorem box6980_11_gram44_run16_eq : (box6980_11_gram44_run8.bind (run row6980Orientation.signs 8 0x21b6b265b194b5646154549395439143917264bab5989785)) = box6980_11_gram44_run16 := by decide +kernel

private def box6980_11_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram44_run16.bind (run row6980Orientation.signs 4 0x21b6b265b194b564))).map Grid.toRows)
private def box6980_11_gram44_run24 : Option (Grid 12) := box6980_11_gram44_run24Rows.map Grid.ofRows
private theorem box6980_11_gram44_run24_eq : (box6980_11_gram44_run16.bind (run row6980Orientation.signs 4 0x21b6b265b194b564)) = box6980_11_gram44_run24 := by decide +kernel

private theorem box6980_11_gram44_run : box6980_11_gram43_left.bind (run row6980Orientation.signs 28 0x21b6b265b194b5646154549395439143917264bab5989785938592859543a65164516521b470217054989385a574a1747453954395415431) = box6980_11_gram44_run24 :=
  run_from_eq row6980Orientation.signs 8 20 0x21b6b265b194b5646154549395439143917264bab5989785938592859543a65164516521b470217054989385a574a1747453954395415431 box6980_11_gram44_run0_eq (run_from_eq row6980Orientation.signs 8 12 0x21b6b265b194b5646154549395439143917264bab5989785938592859543a65164516521b4702170 box6980_11_gram44_run8_eq (run_from_eq row6980Orientation.signs 8 4 0x21b6b265b194b5646154549395439143917264bab5989785 box6980_11_gram44_run16_eq (box6980_11_gram44_run24_eq)))

def box6980_11_gram44 : Tree 12 := .close 28 0x21b6b265b194b5646154549395439143917264bab5989785938592859543a65164516521b470217054989385a574a1747453954395415431
private theorem box6980_11_gram44_checked : box6980_11_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram44_run (by decide +kernel)

private def box6980_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram43_right.bind (run row6980Orientation.signs 8 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b0627651645172516521b47021705498b28693858673706361539543547176517451725195415431))).map Grid.toRows)
private def box6980_11_gram45_run0 : Option (Grid 12) := box6980_11_gram45_run0Rows.map Grid.ofRows
private theorem box6980_11_gram45_run0_eq : (box6980_11_gram43_right.bind (run row6980Orientation.signs 8 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b0627651645172516521b47021705498b28693858673706361539543547176517451725195415431)) = box6980_11_gram45_run0 := by decide +kernel

private def box6980_11_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram45_run0.bind (run row6980Orientation.signs 8 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b0627651645172516521b47021705498b286938586737063))).map Grid.toRows)
private def box6980_11_gram45_run8 : Option (Grid 12) := box6980_11_gram45_run8Rows.map Grid.ofRows
private theorem box6980_11_gram45_run8_eq : (box6980_11_gram45_run0.bind (run row6980Orientation.signs 8 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b0627651645172516521b47021705498b286938586737063)) = box6980_11_gram45_run8 := by decide +kernel

private def box6980_11_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram45_run8.bind (run row6980Orientation.signs 8 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b062765164517251))).map Grid.toRows)
private def box6980_11_gram45_run16 : Option (Grid 12) := box6980_11_gram45_run16Rows.map Grid.ofRows
private theorem box6980_11_gram45_run16_eq : (box6980_11_gram45_run8.bind (run row6980Orientation.signs 8 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b062765164517251)) = box6980_11_gram45_run16 := by decide +kernel

private def box6980_11_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram45_run16.bind (run row6980Orientation.signs 8 0x654164b9b4769685954376516521b470217064b954989685))).map Grid.toRows)
private def box6980_11_gram45_run24 : Option (Grid 12) := box6980_11_gram45_run24Rows.map Grid.ofRows
private theorem box6980_11_gram45_run24_eq : (box6980_11_gram45_run16.bind (run row6980Orientation.signs 8 0x654164b9b4769685954376516521b470217064b954989685)) = box6980_11_gram45_run24 := by decide +kernel

private def box6980_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram45_run24.bind (run row6980Orientation.signs 4 0x654164b9b4769685))).map Grid.toRows)
private def box6980_11_gram45_run32 : Option (Grid 12) := box6980_11_gram45_run32Rows.map Grid.ofRows
private theorem box6980_11_gram45_run32_eq : (box6980_11_gram45_run24.bind (run row6980Orientation.signs 4 0x654164b9b4769685)) = box6980_11_gram45_run32 := by decide +kernel

private theorem box6980_11_gram45_run : box6980_11_gram43_right.bind (run row6980Orientation.signs 36 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b0627651645172516521b47021705498b28693858673706361539543547176517451725195415431) = box6980_11_gram45_run32 :=
  run_from_eq row6980Orientation.signs 8 28 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b0627651645172516521b47021705498b28693858673706361539543547176517451725195415431 box6980_11_gram45_run0_eq (run_from_eq row6980Orientation.signs 8 20 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b0627651645172516521b47021705498b286938586737063 box6980_11_gram45_run8_eq (run_from_eq row6980Orientation.signs 8 12 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b062765164517251 box6980_11_gram45_run16_eq (run_from_eq row6980Orientation.signs 8 4 0x654164b9b4769685954376516521b470217064b954989685 box6980_11_gram45_run24_eq (box6980_11_gram45_run32_eq))))

def box6980_11_gram45 : Tree 12 := .close 36 0x654164b9b4769685954376516521b470217064b9549896859385867370639543b0627651645172516521b47021705498b28693858673706361539543547176517451725195415431
private theorem box6980_11_gram45_checked : box6980_11_gram45.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram45_run (by decide +kernel)

def box6980_11_gram43 : Tree 12 := .split 5 0x91435410938484314031 1 5 (-21993913365700) box6980_11_gram44 box6980_11_gram45
private theorem box6980_11_gram43_checked : box6980_11_gram43.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram43_run box6980_11_gram43_left_eq box6980_11_gram43_right_eq box6980_11_gram44_checked box6980_11_gram45_checked

def box6980_11_gram25 : Tree 12 := .split 14 0xb062b286827072512170725121707251867370637651875381536153 3 4 (47566001092153) box6980_11_gram26 box6980_11_gram43
private theorem box6980_11_gram25_checked : box6980_11_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram25_run box6980_11_gram25_left_eq box6980_11_gram25_right_eq box6980_11_gram26_checked box6980_11_gram43_checked

def box6980_11_gram23 : Tree 12 := .split 0 0x0 3 5 (-101625905701521) box6980_11_gram24 box6980_11_gram25
theorem box6980_11_gram23_checked : box6980_11_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram23_run box6980_11_gram23_left_eq box6980_11_gram23_right_eq box6980_11_gram24_checked box6980_11_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
