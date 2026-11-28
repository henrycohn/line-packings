module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.Bounds

/-! # Gram checks for row 12184 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_0_gram18_run : box12184_0_gram6_right.bind (run row12184Orientation.signs 0 0x0) = box12184_0_gram6_right :=
  run_from_zero row12184Orientation.signs 0 box12184_0_gram6_right

private def box12184_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram6_right 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box12184_0_gram18_left : Option (Grid 12) := box12184_0_gram18_leftRows.map Grid.ofRows
private theorem box12184_0_gram18_left_eq : splitChild? row12184Orientation.signs box12184_0_gram6_right 0 0 0 5 (156520458802562) false = box12184_0_gram18_left := by decide +kernel

private def box12184_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram6_right 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box12184_0_gram18_right : Option (Grid 12) := box12184_0_gram18_rightRows.map Grid.ofRows
private theorem box12184_0_gram18_right_eq : splitChild? row12184Orientation.signs box12184_0_gram6_right 0 0 0 5 (156520458802562) true = box12184_0_gram18_right := by decide +kernel

private theorem box12184_0_gram19_run : box12184_0_gram18_left.bind (run row12184Orientation.signs 0 0x0) = box12184_0_gram18_left :=
  run_from_zero row12184Orientation.signs 0 box12184_0_gram18_left

private def box12184_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram18_left 0 0 0 7 (157739010438956) false).map Grid.toRows)
private def box12184_0_gram19_left : Option (Grid 12) := box12184_0_gram19_leftRows.map Grid.ofRows
private theorem box12184_0_gram19_left_eq : splitChild? row12184Orientation.signs box12184_0_gram18_left 0 0 0 7 (157739010438956) false = box12184_0_gram19_left := by decide +kernel

private def box12184_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram18_left 0 0 0 7 (157739010438956) true).map Grid.toRows)
private def box12184_0_gram19_right : Option (Grid 12) := box12184_0_gram19_rightRows.map Grid.ofRows
private theorem box12184_0_gram19_right_eq : splitChild? row12184Orientation.signs box12184_0_gram18_left 0 0 0 7 (157739010438956) true = box12184_0_gram19_right := by decide +kernel

private theorem box12184_0_gram20_run : box12184_0_gram19_left.bind (run row12184Orientation.signs 0 0x0) = box12184_0_gram19_left :=
  run_from_zero row12184Orientation.signs 0 box12184_0_gram19_left

private def box12184_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram19_left 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box12184_0_gram20_left : Option (Grid 12) := box12184_0_gram20_leftRows.map Grid.ofRows
private theorem box12184_0_gram20_left_eq : splitChild? row12184Orientation.signs box12184_0_gram19_left 0 0 0 5 (132702028681120) false = box12184_0_gram20_left := by decide +kernel

private def box12184_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram19_left 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box12184_0_gram20_right : Option (Grid 12) := box12184_0_gram20_rightRows.map Grid.ofRows
private theorem box12184_0_gram20_right_eq : splitChild? row12184Orientation.signs box12184_0_gram19_left 0 0 0 5 (132702028681120) true = box12184_0_gram20_right := by decide +kernel

private def box12184_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310))).map Grid.toRows)
private def box12184_0_gram21_run0 : Option (Grid 12) := box12184_0_gram21_run0Rows.map Grid.ofRows
private theorem box12184_0_gram21_run0_eq : (box12184_0_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310)) = box12184_0_gram21_run0 := by decide +kernel

private theorem box12184_0_gram21_run : box12184_0_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310) = box12184_0_gram21_run0 :=
  box12184_0_gram21_run0_eq

def box12184_0_gram21 : Tree 12 := .close 3 0x705353705310
private theorem box12184_0_gram21_checked : box12184_0_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram21_run (by decide +kernel)

private def box12184_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram20_right.bind (run row12184Orientation.signs 5 0x70535370705353105120))).map Grid.toRows)
private def box12184_0_gram22_run0 : Option (Grid 12) := box12184_0_gram22_run0Rows.map Grid.ofRows
private theorem box12184_0_gram22_run0_eq : (box12184_0_gram20_right.bind (run row12184Orientation.signs 5 0x70535370705353105120)) = box12184_0_gram22_run0 := by decide +kernel

private theorem box12184_0_gram22_run : box12184_0_gram20_right.bind (run row12184Orientation.signs 5 0x70535370705353105120) = box12184_0_gram22_run0 :=
  box12184_0_gram22_run0_eq

def box12184_0_gram22 : Tree 12 := .close 5 0x70535370705353105120
private theorem box12184_0_gram22_checked : box12184_0_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram22_run (by decide +kernel)

def box12184_0_gram20 : Tree 12 := .split 0 0x0 0 5 (132702028681120) box12184_0_gram21 box12184_0_gram22
private theorem box12184_0_gram20_checked : box12184_0_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box12184_0_gram20_run box12184_0_gram20_left_eq box12184_0_gram20_right_eq box12184_0_gram21_checked box12184_0_gram22_checked

private def box12184_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram19_right.bind (run row12184Orientation.signs 1 0x6073))).map Grid.toRows)
private def box12184_0_gram23_run0 : Option (Grid 12) := box12184_0_gram23_run0Rows.map Grid.ofRows
private theorem box12184_0_gram23_run0_eq : (box12184_0_gram19_right.bind (run row12184Orientation.signs 1 0x6073)) = box12184_0_gram23_run0 := by decide +kernel

private theorem box12184_0_gram23_run : box12184_0_gram19_right.bind (run row12184Orientation.signs 1 0x6073) = box12184_0_gram23_run0 :=
  box12184_0_gram23_run0_eq

private def box12184_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram23_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box12184_0_gram23_left : Option (Grid 12) := box12184_0_gram23_leftRows.map Grid.ofRows
private theorem box12184_0_gram23_left_eq : splitChild? row12184Orientation.signs box12184_0_gram23_run0 0 0 0 5 (132702028681120) false = box12184_0_gram23_left := by decide +kernel

private def box12184_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram23_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box12184_0_gram23_right : Option (Grid 12) := box12184_0_gram23_rightRows.map Grid.ofRows
private theorem box12184_0_gram23_right_eq : splitChild? row12184Orientation.signs box12184_0_gram23_run0 0 0 0 5 (132702028681120) true = box12184_0_gram23_right := by decide +kernel

private def box12184_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram23_left.bind (run row12184Orientation.signs 25 0x735053205073705332a053705320a3b7b375a253a053705332a05310a3b7b375a25332a051a0a053a250a130b3a5a0755310))).map Grid.toRows)
private def box12184_0_gram24_run0 : Option (Grid 12) := box12184_0_gram24_run0Rows.map Grid.ofRows
private theorem box12184_0_gram24_run0_eq : (box12184_0_gram23_left.bind (run row12184Orientation.signs 25 0x735053205073705332a053705320a3b7b375a253a053705332a05310a3b7b375a25332a051a0a053a250a130b3a5a0755310)) = box12184_0_gram24_run0 := by decide +kernel

private theorem box12184_0_gram24_run : box12184_0_gram23_left.bind (run row12184Orientation.signs 25 0x735053205073705332a053705320a3b7b375a253a053705332a05310a3b7b375a25332a051a0a053a250a130b3a5a0755310) = box12184_0_gram24_run0 :=
  box12184_0_gram24_run0_eq

def box12184_0_gram24 : Tree 12 := .close 25 0x735053205073705332a053705320a3b7b375a253a053705332a05310a3b7b375a25332a051a0a053a250a130b3a5a0755310
private theorem box12184_0_gram24_checked : box12184_0_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram24_run (by decide +kernel)

private def box12184_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram23_right.bind (run row12184Orientation.signs 32 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a1904186b032a051a092b8a3b7b6a7b986b2a5a675b375637582a380a36073a253a6326532a13240a186b053a032a0213086b9a3b7b986b375637580a3b073a253653286b053a032a086b9a3b753b7b986b3756375b073a253b3a2653286b032a06370531080a36073a25332a051a06370a250a1305310b0a5b075a075a05260525120))).map Grid.toRows)
private def box12184_0_gram25_run0 : Option (Grid 12) := box12184_0_gram25_run0Rows.map Grid.ofRows
private theorem box12184_0_gram25_run0_eq : (box12184_0_gram23_right.bind (run row12184Orientation.signs 32 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a1904186b032a051a092b8a3b7b6a7b986b2a5a675b375637582a380a36073a253a6326532a13240a186b053a032a0213086b9a3b7b986b375637580a3b073a253653286b053a032a086b9a3b753b7b986b3756375b073a253b3a2653286b032a06370531080a36073a25332a051a06370a250a1305310b0a5b075a075a05260525120)) = box12184_0_gram25_run0 := by decide +kernel

private def box12184_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram25_run0.bind (run row12184Orientation.signs 32 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a1904186b032a051a092b8a3b7b6a7b986b2a5a675b375637582a380a36073a253a6326532a13240a186b053a032a0213086b9a3b7b986b375637580a3b073a2536532))).map Grid.toRows)
private def box12184_0_gram25_run32 : Option (Grid 12) := box12184_0_gram25_run32Rows.map Grid.ofRows
private theorem box12184_0_gram25_run32_eq : (box12184_0_gram25_run0.bind (run row12184Orientation.signs 32 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a1904186b032a051a092b8a3b7b6a7b986b2a5a675b375637582a380a36073a253a6326532a13240a186b053a032a0213086b9a3b7b986b375637580a3b073a2536532)) = box12184_0_gram25_run32 := by decide +kernel

private def box12184_0_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram25_run32.bind (run row12184Orientation.signs 32 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a19041))).map Grid.toRows)
private def box12184_0_gram25_run64 : Option (Grid 12) := box12184_0_gram25_run64Rows.map Grid.ofRows
private theorem box12184_0_gram25_run64_eq : (box12184_0_gram25_run32.bind (run row12184Orientation.signs 32 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a19041)) = box12184_0_gram25_run64 := by decide +kernel

private def box12184_0_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram25_run64.bind (run row12184Orientation.signs 32 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130))).map Grid.toRows)
private def box12184_0_gram25_run96 : Option (Grid 12) := box12184_0_gram25_run96Rows.map Grid.ofRows
private theorem box12184_0_gram25_run96_eq : (box12184_0_gram25_run64.bind (run row12184Orientation.signs 32 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130)) = box12184_0_gram25_run96 := by decide +kernel

private def box12184_0_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram25_run96.bind (run row12184Orientation.signs 22 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532))).map Grid.toRows)
private def box12184_0_gram25_run128 : Option (Grid 12) := box12184_0_gram25_run128Rows.map Grid.ofRows
private theorem box12184_0_gram25_run128_eq : (box12184_0_gram25_run96.bind (run row12184Orientation.signs 22 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532)) = box12184_0_gram25_run128 := by decide +kernel

private theorem box12184_0_gram25_run : box12184_0_gram23_right.bind (run row12184Orientation.signs 150 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a1904186b032a051a092b8a3b7b6a7b986b2a5a675b375637582a380a36073a253a6326532a13240a186b053a032a0213086b9a3b7b986b375637580a3b073a253653286b053a032a086b9a3b753b7b986b3756375b073a253b3a2653286b032a06370531080a36073a25332a051a06370a250a1305310b0a5b075a075a05260525120) = box12184_0_gram25_run128 :=
  run_from_eq row12184Orientation.signs 32 118 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a1904186b032a051a092b8a3b7b6a7b986b2a5a675b375637582a380a36073a253a6326532a13240a186b053a032a0213086b9a3b7b986b375637580a3b073a253653286b053a032a086b9a3b753b7b986b3756375b073a253b3a2653286b032a06370531080a36073a25332a051a06370a250a1305310b0a5b075a075a05260525120 box12184_0_gram25_run0_eq (run_from_eq row12184Orientation.signs 32 86 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a1904186b032a051a092b8a3b7b6a7b986b2a5a675b375637582a380a36073a253a6326532a13240a186b053a032a0213086b9a3b7b986b375637580a3b073a2536532 box12184_0_gram25_run32_eq (run_from_eq row12184Orientation.signs 32 54 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a19041 box12184_0_gram25_run64_eq (run_from_eq row12184Orientation.signs 32 22 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130 box12184_0_gram25_run96_eq (box12184_0_gram25_run128_eq))))

def box12184_0_gram25 : Tree 12 := .close 150 0xb09690a4b094906292b140b1b190b980a98092b691b690b6b165b06561b491a461a480a3b173b07360536532a13264b1903164b032a0b980a9806130213093b8a3b7b6a7a675b3756375b175b06591a480a3b173b073a253605390626532a132904132a0b980a98021505130531092b8a3b7b6a7b986b2a5a675b375637591a451a482a3a253605390626532a13240a19041a9802130531086b992b854b6b986605390626532a13240a1904186b032a051a092b8a3b7b6a7b986b2a5a675b375637582a380a36073a253a6326532a13240a186b053a032a0213086b9a3b7b986b375637580a3b073a253653286b053a032a086b9a3b753b7b986b3756375b073a253b3a2653286b032a06370531080a36073a25332a051a06370a250a1305310b0a5b075a075a05260525120
private theorem box12184_0_gram25_checked : box12184_0_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram25_run (by decide +kernel)

def box12184_0_gram23 : Tree 12 := .split 1 0x6073 0 5 (132702028681120) box12184_0_gram24 box12184_0_gram25
private theorem box12184_0_gram23_checked : box12184_0_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram23_run box12184_0_gram23_left_eq box12184_0_gram23_right_eq box12184_0_gram24_checked box12184_0_gram25_checked

def box12184_0_gram19 : Tree 12 := .split 0 0x0 0 7 (157739010438956) box12184_0_gram20 box12184_0_gram23
private theorem box12184_0_gram19_checked : box12184_0_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box12184_0_gram19_run box12184_0_gram19_left_eq box12184_0_gram19_right_eq box12184_0_gram20_checked box12184_0_gram23_checked

private def box12184_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram18_right.bind (run row12184Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12184_0_gram26_run0 : Option (Grid 12) := box12184_0_gram26_run0Rows.map Grid.ofRows
private theorem box12184_0_gram26_run0_eq : (box12184_0_gram18_right.bind (run row12184Orientation.signs 1 0x5120)) = box12184_0_gram26_run0 := by decide +kernel

private theorem box12184_0_gram26_run : box12184_0_gram18_right.bind (run row12184Orientation.signs 1 0x5120) = box12184_0_gram26_run0 :=
  box12184_0_gram26_run0_eq

private def box12184_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram26_run0 0 0 0 7 (157739010438956) false).map Grid.toRows)
private def box12184_0_gram26_left : Option (Grid 12) := box12184_0_gram26_leftRows.map Grid.ofRows
private theorem box12184_0_gram26_left_eq : splitChild? row12184Orientation.signs box12184_0_gram26_run0 0 0 0 7 (157739010438956) false = box12184_0_gram26_left := by decide +kernel

private def box12184_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram26_run0 0 0 0 7 (157739010438956) true).map Grid.toRows)
private def box12184_0_gram26_right : Option (Grid 12) := box12184_0_gram26_rightRows.map Grid.ofRows
private theorem box12184_0_gram26_right_eq : splitChild? row12184Orientation.signs box12184_0_gram26_run0 0 0 0 7 (157739010438956) true = box12184_0_gram26_right := by decide +kernel

private theorem box12184_0_gram27_run : box12184_0_gram26_left.bind (run row12184Orientation.signs 0 0x0) = box12184_0_gram26_left :=
  run_from_zero row12184Orientation.signs 0 box12184_0_gram26_left

private def box12184_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram26_left 0 0 0 5 (180338888924004) false).map Grid.toRows)
private def box12184_0_gram27_left : Option (Grid 12) := box12184_0_gram27_leftRows.map Grid.ofRows
private theorem box12184_0_gram27_left_eq : splitChild? row12184Orientation.signs box12184_0_gram26_left 0 0 0 5 (180338888924004) false = box12184_0_gram27_left := by decide +kernel

private def box12184_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram26_left 0 0 0 5 (180338888924004) true).map Grid.toRows)
private def box12184_0_gram27_right : Option (Grid 12) := box12184_0_gram27_rightRows.map Grid.ofRows
private theorem box12184_0_gram27_right_eq : splitChild? row12184Orientation.signs box12184_0_gram26_left 0 0 0 5 (180338888924004) true = box12184_0_gram27_right := by decide +kernel

private def box12184_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram27_left.bind (run row12184Orientation.signs 20 0x60b44031431040b6403164b0431040316120431040b660524031b0a5a075b073a052b3a521505310))).map Grid.toRows)
private def box12184_0_gram28_run0 : Option (Grid 12) := box12184_0_gram28_run0Rows.map Grid.ofRows
private theorem box12184_0_gram28_run0_eq : (box12184_0_gram27_left.bind (run row12184Orientation.signs 20 0x60b44031431040b6403164b0431040316120431040b660524031b0a5a075b073a052b3a521505310)) = box12184_0_gram28_run0 := by decide +kernel

private theorem box12184_0_gram28_run : box12184_0_gram27_left.bind (run row12184Orientation.signs 20 0x60b44031431040b6403164b0431040316120431040b660524031b0a5a075b073a052b3a521505310) = box12184_0_gram28_run0 :=
  box12184_0_gram28_run0_eq

private def box12184_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram28_run0 0 0 0 7 (134529856135711) false).map Grid.toRows)
private def box12184_0_gram28_left : Option (Grid 12) := box12184_0_gram28_leftRows.map Grid.ofRows
private theorem box12184_0_gram28_left_eq : splitChild? row12184Orientation.signs box12184_0_gram28_run0 0 0 0 7 (134529856135711) false = box12184_0_gram28_left := by decide +kernel

private def box12184_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram28_run0 0 0 0 7 (134529856135711) true).map Grid.toRows)
private def box12184_0_gram28_right : Option (Grid 12) := box12184_0_gram28_rightRows.map Grid.ofRows
private theorem box12184_0_gram28_right_eq : splitChild? row12184Orientation.signs box12184_0_gram28_run0 0 0 0 7 (134529856135711) true = box12184_0_gram28_right := by decide +kernel

private def box12184_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram28_left.bind (run row12184Orientation.signs 21 0x217661b461a4b183a183817387b0a6b064b02170b3a5a675a375b075b073725153705170217072507130))).map Grid.toRows)
private def box12184_0_gram29_run0 : Option (Grid 12) := box12184_0_gram29_run0Rows.map Grid.ofRows
private theorem box12184_0_gram29_run0_eq : (box12184_0_gram28_left.bind (run row12184Orientation.signs 21 0x217661b461a4b183a183817387b0a6b064b02170b3a5a675a375b075b073725153705170217072507130)) = box12184_0_gram29_run0 := by decide +kernel

private theorem box12184_0_gram29_run : box12184_0_gram28_left.bind (run row12184Orientation.signs 21 0x217661b461a4b183a183817387b0a6b064b02170b3a5a675a375b075b073725153705170217072507130) = box12184_0_gram29_run0 :=
  box12184_0_gram29_run0_eq

def box12184_0_gram29 : Tree 12 := .close 21 0x217661b461a4b183a183817387b0a6b064b02170b3a5a675a375b075b073725153705170217072507130
private theorem box12184_0_gram29_checked : box12184_0_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram29_run (by decide +kernel)

private def box12184_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram28_right.bind (run row12184Orientation.signs 32 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a260526532403186b084b064b054a032a0637053705310431086b940b6b986b2a5637560b4b073a253b3a2605265325132403186b064b032a0637021707250431072ba86b940b6b986b2a5a253725360526532403186b064b032a06370a2505310431040b6b0a5a0756075b07360526532403164b0637032705170725071304310))).map Grid.toRows)
private def box12184_0_gram30_run0 : Option (Grid 12) := box12184_0_gram30_run0Rows.map Grid.ofRows
private theorem box12184_0_gram30_run0_eq : (box12184_0_gram28_right.bind (run row12184Orientation.signs 32 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a260526532403186b084b064b054a032a0637053705310431086b940b6b986b2a5637560b4b073a253b3a2605265325132403186b064b032a0637021707250431072ba86b940b6b986b2a5a253725360526532403186b064b032a06370a2505310431040b6b0a5a0756075b07360526532403164b0637032705170725071304310)) = box12184_0_gram30_run0 := by decide +kernel

private def box12184_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram30_run0.bind (run row12184Orientation.signs 32 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a260526532403186b084b064b054a032a0637053705310431086b940b6b986b2a5637560b4b073a253b3a2605265325132403186b064b032a06370217072504310))).map Grid.toRows)
private def box12184_0_gram30_run32 : Option (Grid 12) := box12184_0_gram30_run32Rows.map Grid.ofRows
private theorem box12184_0_gram30_run32_eq : (box12184_0_gram30_run0.bind (run row12184Orientation.signs 32 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a260526532403186b084b064b054a032a0637053705310431086b940b6b986b2a5637560b4b073a253b3a2605265325132403186b064b032a06370217072504310)) = box12184_0_gram30_run32 := by decide +kernel

private def box12184_0_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram30_run32.bind (run row12184Orientation.signs 32 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a2))).map Grid.toRows)
private def box12184_0_gram30_run64 : Option (Grid 12) := box12184_0_gram30_run64Rows.map Grid.ofRows
private theorem box12184_0_gram30_run64_eq : (box12184_0_gram30_run32.bind (run row12184Orientation.signs 32 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a2)) = box12184_0_gram30_run64 := by decide +kernel

private def box12184_0_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram30_run64.bind (run row12184Orientation.signs 9 0x42a3a2634263a64364b0431042106498a3b7))).map Grid.toRows)
private def box12184_0_gram30_run96 : Option (Grid 12) := box12184_0_gram30_run96Rows.map Grid.ofRows
private theorem box12184_0_gram30_run96_eq : (box12184_0_gram30_run64.bind (run row12184Orientation.signs 9 0x42a3a2634263a64364b0431042106498a3b7)) = box12184_0_gram30_run96 := by decide +kernel

private theorem box12184_0_gram30_run : box12184_0_gram28_right.bind (run row12184Orientation.signs 105 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a260526532403186b084b064b054a032a0637053705310431086b940b6b986b2a5637560b4b073a253b3a2605265325132403186b064b032a0637021707250431072ba86b940b6b986b2a5a253725360526532403186b064b032a06370a2505310431040b6b0a5a0756075b07360526532403164b0637032705170725071304310) = box12184_0_gram30_run96 :=
  run_from_eq row12184Orientation.signs 32 73 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a260526532403186b084b064b054a032a0637053705310431086b940b6b986b2a5637560b4b073a253b3a2605265325132403186b064b032a0637021707250431072ba86b940b6b986b2a5a253725360526532403186b064b032a06370a2505310431040b6b0a5a0756075b07360526532403164b0637032705170725071304310 box12184_0_gram30_run0_eq (run_from_eq row12184Orientation.signs 32 41 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a260526532403186b084b064b054a032a0637053705310431086b940b6b986b2a5637560b4b073a253b3a2605265325132403186b064b032a06370217072504310 box12184_0_gram30_run32_eq (run_from_eq row12184Orientation.signs 32 9 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a2 box12184_0_gram30_run64_eq (box12184_0_gram30_run96_eq)))

def box12184_0_gram30 : Tree 12 := .close 105 0x42a3a2634263a64364b0431042106498a3b7b6a743b640b68496a675b375637560b4b073645360526532403186b084b032a0431086b9649853b7b6a740b68496b986a675b375637554a3b073a653a253b3a260526532403186b084b064b054a032a0637053705310431086b940b6b986b2a5637560b4b073a253b3a2605265325132403186b064b032a0637021707250431072ba86b940b6b986b2a5a253725360526532403186b064b032a06370a2505310431040b6b0a5a0756075b07360526532403164b0637032705170725071304310
private theorem box12184_0_gram30_checked : box12184_0_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram30_run (by decide +kernel)

def box12184_0_gram28 : Tree 12 := .split 20 0x60b44031431040b6403164b0431040316120431040b660524031b0a5a075b073a052b3a521505310 0 7 (134529856135711) box12184_0_gram29 box12184_0_gram30
private theorem box12184_0_gram28_checked : box12184_0_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box12184_0_gram28_run box12184_0_gram28_left_eq box12184_0_gram28_right_eq box12184_0_gram29_checked box12184_0_gram30_checked

private def box12184_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram27_right.bind (run row12184Orientation.signs 7 0xa052a2505310a075a05260525120))).map Grid.toRows)
private def box12184_0_gram31_run0 : Option (Grid 12) := box12184_0_gram31_run0Rows.map Grid.ofRows
private theorem box12184_0_gram31_run0_eq : (box12184_0_gram27_right.bind (run row12184Orientation.signs 7 0xa052a2505310a075a05260525120)) = box12184_0_gram31_run0 := by decide +kernel

private theorem box12184_0_gram31_run : box12184_0_gram27_right.bind (run row12184Orientation.signs 7 0xa052a2505310a075a05260525120) = box12184_0_gram31_run0 :=
  box12184_0_gram31_run0_eq

private def box12184_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram31_run0 0 0 0 7 (134529856135711) false).map Grid.toRows)
private def box12184_0_gram31_left : Option (Grid 12) := box12184_0_gram31_leftRows.map Grid.ofRows
private theorem box12184_0_gram31_left_eq : splitChild? row12184Orientation.signs box12184_0_gram31_run0 0 0 0 7 (134529856135711) false = box12184_0_gram31_left := by decide +kernel

private def box12184_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram31_run0 0 0 0 7 (134529856135711) true).map Grid.toRows)
private def box12184_0_gram31_right : Option (Grid 12) := box12184_0_gram31_rightRows.map Grid.ofRows
private theorem box12184_0_gram31_right_eq : splitChild? row12184Orientation.signs box12184_0_gram31_run0 0 0 0 7 (134529856135711) true = box12184_0_gram31_right := by decide +kernel

private def box12184_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram31_left.bind (run row12184Orientation.signs 32 0x40b660b460526532403164b06370431040b660b460526532403164b0637043104031431040b660526532403161204310321040b6b0a5b075a075a05263702170a25072507130))).map Grid.toRows)
private def box12184_0_gram32_run0 : Option (Grid 12) := box12184_0_gram32_run0Rows.map Grid.ofRows
private theorem box12184_0_gram32_run0_eq : (box12184_0_gram31_left.bind (run row12184Orientation.signs 32 0x40b660b460526532403164b06370431040b660b460526532403164b0637043104031431040b660526532403161204310321040b6b0a5b075a075a05263702170a25072507130)) = box12184_0_gram32_run0 := by decide +kernel

private def box12184_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram32_run0.bind (run row12184Orientation.signs 3 0x40b660b46052))).map Grid.toRows)
private def box12184_0_gram32_run32 : Option (Grid 12) := box12184_0_gram32_run32Rows.map Grid.ofRows
private theorem box12184_0_gram32_run32_eq : (box12184_0_gram32_run0.bind (run row12184Orientation.signs 3 0x40b660b46052)) = box12184_0_gram32_run32 := by decide +kernel

private theorem box12184_0_gram32_run : box12184_0_gram31_left.bind (run row12184Orientation.signs 35 0x40b660b460526532403164b06370431040b660b460526532403164b0637043104031431040b660526532403161204310321040b6b0a5b075a075a05263702170a25072507130) = box12184_0_gram32_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0x40b660b460526532403164b06370431040b660b460526532403164b0637043104031431040b660526532403161204310321040b6b0a5b075a075a05263702170a25072507130 box12184_0_gram32_run0_eq (box12184_0_gram32_run32_eq)

private def box12184_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram32_run32 0 0 0 5 (192248103984725) false).map Grid.toRows)
private def box12184_0_gram32_left : Option (Grid 12) := box12184_0_gram32_leftRows.map Grid.ofRows
private theorem box12184_0_gram32_left_eq : splitChild? row12184Orientation.signs box12184_0_gram32_run32 0 0 0 5 (192248103984725) false = box12184_0_gram32_left := by decide +kernel

private def box12184_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram32_run32 0 0 0 5 (192248103984725) true).map Grid.toRows)
private def box12184_0_gram32_right : Option (Grid 12) := box12184_0_gram32_rightRows.map Grid.ofRows
private theorem box12184_0_gram32_right_eq : splitChild? row12184Orientation.signs box12184_0_gram32_run32 0 0 0 5 (192248103984725) true = box12184_0_gram32_right := by decide +kernel

private def box12184_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram32_left.bind (run row12184Orientation.signs 18 0x7210217661b461a4b183a183817387b0a6b064b0b3a5b0a5a675a375b075a07553707250))).map Grid.toRows)
private def box12184_0_gram33_run0 : Option (Grid 12) := box12184_0_gram33_run0Rows.map Grid.ofRows
private theorem box12184_0_gram33_run0_eq : (box12184_0_gram32_left.bind (run row12184Orientation.signs 18 0x7210217661b461a4b183a183817387b0a6b064b0b3a5b0a5a675a375b075a07553707250)) = box12184_0_gram33_run0 := by decide +kernel

private theorem box12184_0_gram33_run : box12184_0_gram32_left.bind (run row12184Orientation.signs 18 0x7210217661b461a4b183a183817387b0a6b064b0b3a5b0a5a675a375b075a07553707250) = box12184_0_gram33_run0 :=
  box12184_0_gram33_run0_eq

def box12184_0_gram33 : Tree 12 := .close 18 0x7210217661b461a4b183a183817387b0a6b064b0b3a5b0a5a675a375b075a07553707250
private theorem box12184_0_gram33_checked : box12184_0_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram33_run (by decide +kernel)

private def box12184_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram32_right.bind (run row12184Orientation.signs 32 0x64a3a6436371a641a6b064b063706170a1404310649840b6849661b460b461a4b183a1838173a05260526532403187b0a6b086b084b064b032a0b3706370a250431086b953b740b6b986b3a5a6756375b07560b4a05260526532403186b064b032a063705370a2505310431040b6b0a5b075a0756075a05260526532403164b063703270a2507250512053104310))).map Grid.toRows)
private def box12184_0_gram34_run0 : Option (Grid 12) := box12184_0_gram34_run0Rows.map Grid.ofRows
private theorem box12184_0_gram34_run0_eq : (box12184_0_gram32_right.bind (run row12184Orientation.signs 32 0x64a3a6436371a641a6b064b063706170a1404310649840b6849661b460b461a4b183a1838173a05260526532403187b0a6b086b084b064b032a0b3706370a250431086b953b740b6b986b3a5a6756375b07560b4a05260526532403186b064b032a063705370a2505310431040b6b0a5b075a0756075a05260526532403164b063703270a2507250512053104310)) = box12184_0_gram34_run0 := by decide +kernel

private def box12184_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram34_run0.bind (run row12184Orientation.signs 32 0x64a3a6436371a641a6b064b063706170a1404310649840b6849661b460b461a4b183a1838173a05260526532403187b0a6b086b084b064b032a0b3706370a250431086b953b740b6b986b3a5a675))).map Grid.toRows)
private def box12184_0_gram34_run32 : Option (Grid 12) := box12184_0_gram34_run32Rows.map Grid.ofRows
private theorem box12184_0_gram34_run32_eq : (box12184_0_gram34_run0.bind (run row12184Orientation.signs 32 0x64a3a6436371a641a6b064b063706170a1404310649840b6849661b460b461a4b183a1838173a05260526532403187b0a6b086b084b064b032a0b3706370a250431086b953b740b6b986b3a5a675)) = box12184_0_gram34_run32 := by decide +kernel

private def box12184_0_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram34_run32.bind (run row12184Orientation.signs 7 0x64a3a6436371a641a6b064b06370))).map Grid.toRows)
private def box12184_0_gram34_run64 : Option (Grid 12) := box12184_0_gram34_run64Rows.map Grid.ofRows
private theorem box12184_0_gram34_run64_eq : (box12184_0_gram34_run32.bind (run row12184Orientation.signs 7 0x64a3a6436371a641a6b064b06370)) = box12184_0_gram34_run64 := by decide +kernel

private theorem box12184_0_gram34_run : box12184_0_gram32_right.bind (run row12184Orientation.signs 71 0x64a3a6436371a641a6b064b063706170a1404310649840b6849661b460b461a4b183a1838173a05260526532403187b0a6b086b084b064b032a0b3706370a250431086b953b740b6b986b3a5a6756375b07560b4a05260526532403186b064b032a063705370a2505310431040b6b0a5b075a0756075a05260526532403164b063703270a2507250512053104310) = box12184_0_gram34_run64 :=
  run_from_eq row12184Orientation.signs 32 39 0x64a3a6436371a641a6b064b063706170a1404310649840b6849661b460b461a4b183a1838173a05260526532403187b0a6b086b084b064b032a0b3706370a250431086b953b740b6b986b3a5a6756375b07560b4a05260526532403186b064b032a063705370a2505310431040b6b0a5b075a0756075a05260526532403164b063703270a2507250512053104310 box12184_0_gram34_run0_eq (run_from_eq row12184Orientation.signs 32 7 0x64a3a6436371a641a6b064b063706170a1404310649840b6849661b460b461a4b183a1838173a05260526532403187b0a6b086b084b064b032a0b3706370a250431086b953b740b6b986b3a5a675 box12184_0_gram34_run32_eq (box12184_0_gram34_run64_eq))

def box12184_0_gram34 : Tree 12 := .close 71 0x64a3a6436371a641a6b064b063706170a1404310649840b6849661b460b461a4b183a1838173a05260526532403187b0a6b086b084b064b032a0b3706370a250431086b953b740b6b986b3a5a6756375b07560b4a05260526532403186b064b032a063705370a2505310431040b6b0a5b075a0756075a05260526532403164b063703270a2507250512053104310
private theorem box12184_0_gram34_checked : box12184_0_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram34_run (by decide +kernel)

def box12184_0_gram32 : Tree 12 := .split 35 0x40b660b460526532403164b06370431040b660b460526532403164b0637043104031431040b660526532403161204310321040b6b0a5b075a075a05263702170a25072507130 0 5 (192248103984725) box12184_0_gram33 box12184_0_gram34
private theorem box12184_0_gram32_checked : box12184_0_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box12184_0_gram32_run box12184_0_gram32_left_eq box12184_0_gram32_right_eq box12184_0_gram33_checked box12184_0_gram34_checked

private def box12184_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram31_right.bind (run row12184Orientation.signs 32 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310b6a740b6a2b5b2a5b0a5a67561b461a4a05260526532403164b0b2a032a06370a1304310b6a740b6b176a2b5b2a5b0a5a675a253a05260526532403164b0b2a032a063706170431040b6a6b5b0a5a253a05260526532403132a06370a25061305310431040b6b0a5b175b075a0756075a05260524031657063705170a2507130))).map Grid.toRows)
private def box12184_0_gram35_run0 : Option (Grid 12) := box12184_0_gram35_run0Rows.map Grid.ofRows
private theorem box12184_0_gram35_run0_eq : (box12184_0_gram31_right.bind (run row12184Orientation.signs 32 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310b6a740b6a2b5b2a5b0a5a67561b461a4a05260526532403164b0b2a032a06370a1304310b6a740b6b176a2b5b2a5b0a5a675a253a05260526532403164b0b2a032a063706170431040b6a6b5b0a5a253a05260526532403132a06370a25061305310431040b6b0a5b175b075a0756075a05260524031657063705170a2507130)) = box12184_0_gram35_run0 := by decide +kernel

private def box12184_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram35_run0.bind (run row12184Orientation.signs 32 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310b6a740b6a2b5b2a5b0a5a67561b461a4a05260526532403164b0b2a032a06370a1304310b6a740b6b176a2b5b2a5b0a5a675a253a05260526532403164b0b2a0))).map Grid.toRows)
private def box12184_0_gram35_run32 : Option (Grid 12) := box12184_0_gram35_run32Rows.map Grid.ofRows
private theorem box12184_0_gram35_run32_eq : (box12184_0_gram35_run0.bind (run row12184Orientation.signs 32 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310b6a740b6a2b5b2a5b0a5a67561b461a4a05260526532403164b0b2a032a06370a1304310b6a740b6b176a2b5b2a5b0a5a675a253a05260526532403164b0b2a0)) = box12184_0_gram35_run32 := by decide +kernel

private def box12184_0_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram35_run32.bind (run row12184Orientation.signs 32 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310))).map Grid.toRows)
private def box12184_0_gram35_run64 : Option (Grid 12) := box12184_0_gram35_run64Rows.map Grid.ofRows
private theorem box12184_0_gram35_run64_eq : (box12184_0_gram35_run32.bind (run row12184Orientation.signs 32 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310)) = box12184_0_gram35_run64 := by decide +kernel

private theorem box12184_0_gram35_run : box12184_0_gram31_right.bind (run row12184Orientation.signs 96 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310b6a740b6a2b5b2a5b0a5a67561b461a4a05260526532403164b0b2a032a06370a1304310b6a740b6b176a2b5b2a5b0a5a675a253a05260526532403164b0b2a032a063706170431040b6a6b5b0a5a253a05260526532403132a06370a25061305310431040b6b0a5b175b075a0756075a05260524031657063705170a2507130) = box12184_0_gram35_run64 :=
  run_from_eq row12184Orientation.signs 32 64 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310b6a740b6a2b5b2a5b0a5a67561b461a4a05260526532403164b0b2a032a06370a1304310b6a740b6b176a2b5b2a5b0a5a675a253a05260526532403164b0b2a032a063706170431040b6a6b5b0a5a253a05260526532403132a06370a25061305310431040b6b0a5b175b075a0756075a05260524031657063705170a2507130 box12184_0_gram35_run0_eq (run_from_eq row12184Orientation.signs 32 32 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310b6a740b6a2b5b2a5b0a5a67561b461a4a05260526532403164b0b2a032a06370a1304310b6a740b6b176a2b5b2a5b0a5a675a253a05260526532403164b0b2a0 box12184_0_gram35_run32_eq (box12184_0_gram35_run64_eq))

def box12184_0_gram35 : Tree 12 := .close 96 0x304143a040b6b0a564a360526532a041403143a032a06370a140a1304310b6a740b6a2b5b2a5b0a5a67564a3605265326071a0414031b2a032a0a140a1304310b6a740b6a2b5b2a5b0a5a67561b461a4a05260526532403164b0b2a032a06370a1304310b6a740b6b176a2b5b2a5b0a5a675a253a05260526532403164b0b2a032a063706170431040b6a6b5b0a5a253a05260526532403132a06370a25061305310431040b6b0a5b175b075a0756075a05260524031657063705170a2507130
private theorem box12184_0_gram35_checked : box12184_0_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram35_run (by decide +kernel)

def box12184_0_gram31 : Tree 12 := .split 7 0xa052a2505310a075a05260525120 0 7 (134529856135711) box12184_0_gram32 box12184_0_gram35
private theorem box12184_0_gram31_checked : box12184_0_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram31_run box12184_0_gram31_left_eq box12184_0_gram31_right_eq box12184_0_gram32_checked box12184_0_gram35_checked

def box12184_0_gram27 : Tree 12 := .split 0 0x0 0 5 (180338888924004) box12184_0_gram28 box12184_0_gram31
private theorem box12184_0_gram27_checked : box12184_0_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box12184_0_gram27_run box12184_0_gram27_left_eq box12184_0_gram27_right_eq box12184_0_gram28_checked box12184_0_gram31_checked

private def box12184_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram26_right.bind (run row12184Orientation.signs 32 0x40b6a052403164b0431040b6a253403164b032a0431040b6a253403164b032a0431040b6a253403143105360403164b032a0431040b6b076a052605240316370652053206052b0756075a073))).map Grid.toRows)
private def box12184_0_gram36_run0 : Option (Grid 12) := box12184_0_gram36_run0Rows.map Grid.ofRows
private theorem box12184_0_gram36_run0_eq : (box12184_0_gram26_right.bind (run row12184Orientation.signs 32 0x40b6a052403164b0431040b6a253403164b032a0431040b6a253403164b032a0431040b6a253403143105360403164b032a0431040b6b076a052605240316370652053206052b0756075a073)) = box12184_0_gram36_run0 := by decide +kernel

private def box12184_0_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram36_run0.bind (run row12184Orientation.signs 6 0x40b6a052403164b0431040b6))).map Grid.toRows)
private def box12184_0_gram36_run32 : Option (Grid 12) := box12184_0_gram36_run32Rows.map Grid.ofRows
private theorem box12184_0_gram36_run32_eq : (box12184_0_gram36_run0.bind (run row12184Orientation.signs 6 0x40b6a052403164b0431040b6)) = box12184_0_gram36_run32 := by decide +kernel

private theorem box12184_0_gram36_run : box12184_0_gram26_right.bind (run row12184Orientation.signs 38 0x40b6a052403164b0431040b6a253403164b032a0431040b6a253403164b032a0431040b6a253403143105360403164b032a0431040b6b076a052605240316370652053206052b0756075a073) = box12184_0_gram36_run32 :=
  run_from_eq row12184Orientation.signs 32 6 0x40b6a052403164b0431040b6a253403164b032a0431040b6a253403164b032a0431040b6a253403143105360403164b032a0431040b6b076a052605240316370652053206052b0756075a073 box12184_0_gram36_run0_eq (box12184_0_gram36_run32_eq)

private def box12184_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram36_run32 0 0 0 5 (180338888924004) false).map Grid.toRows)
private def box12184_0_gram36_left : Option (Grid 12) := box12184_0_gram36_leftRows.map Grid.ofRows
private theorem box12184_0_gram36_left_eq : splitChild? row12184Orientation.signs box12184_0_gram36_run32 0 0 0 5 (180338888924004) false = box12184_0_gram36_left := by decide +kernel

private def box12184_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram36_run32 0 0 0 5 (180338888924004) true).map Grid.toRows)
private def box12184_0_gram36_right : Option (Grid 12) := box12184_0_gram36_rightRows.map Grid.ofRows
private theorem box12184_0_gram36_right_eq : splitChild? row12184Orientation.signs box12184_0_gram36_run32 0 0 0 5 (180338888924004) true = box12184_0_gram36_right := by decide +kernel

private def box12184_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram36_left.bind (run row12184Orientation.signs 32 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360a1304310a3b7b6a740b6b986b0a5a675b375637580a3a2539062a0526052a63265329041403186b064b043a032a05310431086b992b8a3b753b740b6b986b2a5b0a5b375637591a482a3a253b3a2a05260526532513240a186b064b032a051a05360a1302130b2a5b0a56375a075a253a0526052403132a05360a25065204310))).map Grid.toRows)
private def box12184_0_gram37_run0 : Option (Grid 12) := box12184_0_gram37_run0Rows.map Grid.ofRows
private theorem box12184_0_gram37_run0_eq : (box12184_0_gram36_left.bind (run row12184Orientation.signs 32 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360a1304310a3b7b6a740b6b986b0a5a675b375637580a3a2539062a0526052a63265329041403186b064b043a032a05310431086b992b8a3b753b740b6b986b2a5b0a5b375637591a482a3a253b3a2a05260526532513240a186b064b032a051a05360a1302130b2a5b0a56375a075a253a0526052403132a05360a25065204310)) = box12184_0_gram37_run0 := by decide +kernel

private def box12184_0_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram37_run0.bind (run row12184Orientation.signs 32 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360a1304310a3b7b6a740b6b986b0a5a675b375637580a3a2539062a0526052a63265329041403186b064b043a032a05310431086b992b8a3b753b740b6b986b2a5))).map Grid.toRows)
private def box12184_0_gram37_run32 : Option (Grid 12) := box12184_0_gram37_run32Rows.map Grid.ofRows
private theorem box12184_0_gram37_run32_eq : (box12184_0_gram37_run0.bind (run row12184Orientation.signs 32 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360a1304310a3b7b6a740b6b986b0a5a675b375637580a3a2539062a0526052a63265329041403186b064b043a032a05310431086b992b8a3b753b740b6b986b2a5)) = box12184_0_gram37_run32 := by decide +kernel

private def box12184_0_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram37_run32.bind (run row12184Orientation.signs 22 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360))).map Grid.toRows)
private def box12184_0_gram37_run64 : Option (Grid 12) := box12184_0_gram37_run64Rows.map Grid.ofRows
private theorem box12184_0_gram37_run64_eq : (box12184_0_gram37_run32.bind (run row12184Orientation.signs 22 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360)) = box12184_0_gram37_run64 := by decide +kernel

private theorem box12184_0_gram37_run : box12184_0_gram36_left.bind (run row12184Orientation.signs 86 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360a1304310a3b7b6a740b6b986b0a5a675b375637580a3a2539062a0526052a63265329041403186b064b043a032a05310431086b992b8a3b753b740b6b986b2a5b0a5b375637591a482a3a253b3a2a05260526532513240a186b064b032a051a05360a1302130b2a5b0a56375a075a253a0526052403132a05360a25065204310) = box12184_0_gram37_run64 :=
  run_from_eq row12184Orientation.signs 32 54 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360a1304310a3b7b6a740b6b986b0a5a675b375637580a3a2539062a0526052a63265329041403186b064b043a032a05310431086b992b8a3b753b740b6b986b2a5b0a5b375637591a482a3a253b3a2a05260526532513240a186b064b032a051a05360a1302130b2a5b0a56375a075a253a0526052403132a05360a25065204310 box12184_0_gram37_run0_eq (run_from_eq row12184Orientation.signs 32 22 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360a1304310a3b7b6a740b6b986b0a5a675b375637580a3a2539062a0526052a63265329041403186b064b043a032a05310431086b992b8a3b753b740b6b986b2a5 box12184_0_gram37_run32_eq (box12184_0_gram37_run64_eq))

def box12184_0_gram37 : Tree 12 := .close 86 0xa190a9809150a940a140409895b690b6b0a591a490a480a3a05260526532403184a043a032a0b980a9805360a1304310a3b7b6a740b6b986b0a5a675b375637580a3a2539062a0526052a63265329041403186b064b043a032a05310431086b992b8a3b753b740b6b986b2a5b0a5b375637591a482a3a253b3a2a05260526532513240a186b064b032a051a05360a1302130b2a5b0a56375a075a253a0526052403132a05360a25065204310
private theorem box12184_0_gram37_checked : box12184_0_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram37_run (by decide +kernel)

private def box12184_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram36_right.bind (run row12184Orientation.signs 9 0xa041a13040b6b076b075a075a05260526570))).map Grid.toRows)
private def box12184_0_gram38_run0 : Option (Grid 12) := box12184_0_gram38_run0Rows.map Grid.ofRows
private theorem box12184_0_gram38_run0_eq : (box12184_0_gram36_right.bind (run row12184Orientation.signs 9 0xa041a13040b6b076b075a075a05260526570)) = box12184_0_gram38_run0 := by decide +kernel

private theorem box12184_0_gram38_run : box12184_0_gram36_right.bind (run row12184Orientation.signs 9 0xa041a13040b6b076b075a075a05260526570) = box12184_0_gram38_run0 :=
  box12184_0_gram38_run0_eq

def box12184_0_gram38 : Tree 12 := .close 9 0xa041a13040b6b076b075a075a05260526570
private theorem box12184_0_gram38_checked : box12184_0_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram38_run (by decide +kernel)

def box12184_0_gram36 : Tree 12 := .split 38 0x40b6a052403164b0431040b6a253403164b032a0431040b6a253403164b032a0431040b6a253403143105360403164b032a0431040b6b076a052605240316370652053206052b0756075a073 0 5 (180338888924004) box12184_0_gram37 box12184_0_gram38
private theorem box12184_0_gram36_checked : box12184_0_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram36_run box12184_0_gram36_left_eq box12184_0_gram36_right_eq box12184_0_gram37_checked box12184_0_gram38_checked

def box12184_0_gram26 : Tree 12 := .split 1 0x5120 0 7 (157739010438956) box12184_0_gram27 box12184_0_gram36
private theorem box12184_0_gram26_checked : box12184_0_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram26_run box12184_0_gram26_left_eq box12184_0_gram26_right_eq box12184_0_gram27_checked box12184_0_gram36_checked

def box12184_0_gram18 : Tree 12 := .split 0 0x0 0 5 (156520458802562) box12184_0_gram19 box12184_0_gram26
theorem box12184_0_gram18_checked : box12184_0_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram18_run box12184_0_gram18_left_eq box12184_0_gram18_right_eq box12184_0_gram19_checked box12184_0_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
