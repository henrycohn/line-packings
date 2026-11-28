module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box13.Bounds

/-! # Gram checks for row 8291 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8291_13_gram18_run : box8291_13_gram0_right.bind (run row8291Orientation.signs 0 0x0) = box8291_13_gram0_right :=
  run_from_zero row8291Orientation.signs 0 box8291_13_gram0_right

private def box8291_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram0_right 0 0 0 4 (77934034012523) false).map Grid.toRows)
private def box8291_13_gram18_left : Option (Grid 12) := box8291_13_gram18_leftRows.map Grid.ofRows
private theorem box8291_13_gram18_left_eq : splitChild? row8291Orientation.signs box8291_13_gram0_right 0 0 0 4 (77934034012523) false = box8291_13_gram18_left := by decide +kernel

private def box8291_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram0_right 0 0 0 4 (77934034012523) true).map Grid.toRows)
private def box8291_13_gram18_right : Option (Grid 12) := box8291_13_gram18_rightRows.map Grid.ofRows
private theorem box8291_13_gram18_right_eq : splitChild? row8291Orientation.signs box8291_13_gram0_right 0 0 0 4 (77934034012523) true = box8291_13_gram18_right := by decide +kernel

private theorem box8291_13_gram19_run : box8291_13_gram18_left.bind (run row8291Orientation.signs 0 0x0) = box8291_13_gram18_left :=
  run_from_zero row8291Orientation.signs 0 box8291_13_gram18_left

private def box8291_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram18_left 0 0 0 6 (158974129434860) false).map Grid.toRows)
private def box8291_13_gram19_left : Option (Grid 12) := box8291_13_gram19_leftRows.map Grid.ofRows
private theorem box8291_13_gram19_left_eq : splitChild? row8291Orientation.signs box8291_13_gram18_left 0 0 0 6 (158974129434860) false = box8291_13_gram19_left := by decide +kernel

private def box8291_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram18_left 0 0 0 6 (158974129434860) true).map Grid.toRows)
private def box8291_13_gram19_right : Option (Grid 12) := box8291_13_gram19_rightRows.map Grid.ofRows
private theorem box8291_13_gram19_right_eq : splitChild? row8291Orientation.signs box8291_13_gram18_left 0 0 0 6 (158974129434860) true = box8291_13_gram19_right := by decide +kernel

private theorem box8291_13_gram20_run : box8291_13_gram19_left.bind (run row8291Orientation.signs 0 0x0) = box8291_13_gram19_left :=
  run_from_zero row8291Orientation.signs 0 box8291_13_gram19_left

private def box8291_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram19_left 0 0 0 4 (52808163057425) false).map Grid.toRows)
private def box8291_13_gram20_left : Option (Grid 12) := box8291_13_gram20_leftRows.map Grid.ofRows
private theorem box8291_13_gram20_left_eq : splitChild? row8291Orientation.signs box8291_13_gram19_left 0 0 0 4 (52808163057425) false = box8291_13_gram20_left := by decide +kernel

private def box8291_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram19_left 0 0 0 4 (52808163057425) true).map Grid.toRows)
private def box8291_13_gram20_right : Option (Grid 12) := box8291_13_gram20_rightRows.map Grid.ofRows
private theorem box8291_13_gram20_right_eq : splitChild? row8291Orientation.signs box8291_13_gram19_left 0 0 0 4 (52808163057425) true = box8291_13_gram20_right := by decide +kernel

private def box8291_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram20_left.bind (run row8291Orientation.signs 4 0x7031714390414310))).map Grid.toRows)
private def box8291_13_gram21_run0 : Option (Grid 12) := box8291_13_gram21_run0Rows.map Grid.ofRows
private theorem box8291_13_gram21_run0_eq : (box8291_13_gram20_left.bind (run row8291Orientation.signs 4 0x7031714390414310)) = box8291_13_gram21_run0 := by decide +kernel

private theorem box8291_13_gram21_run : box8291_13_gram20_left.bind (run row8291Orientation.signs 4 0x7031714390414310) = box8291_13_gram21_run0 :=
  box8291_13_gram21_run0_eq

private def box8291_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram21_run0 0 0 0 6 (137092156546104) false).map Grid.toRows)
private def box8291_13_gram21_left : Option (Grid 12) := box8291_13_gram21_leftRows.map Grid.ofRows
private theorem box8291_13_gram21_left_eq : splitChild? row8291Orientation.signs box8291_13_gram21_run0 0 0 0 6 (137092156546104) false = box8291_13_gram21_left := by decide +kernel

private def box8291_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram21_run0 0 0 0 6 (137092156546104) true).map Grid.toRows)
private def box8291_13_gram21_right : Option (Grid 12) := box8291_13_gram21_rightRows.map Grid.ofRows
private theorem box8291_13_gram21_right_eq : splitChild? row8291Orientation.signs box8291_13_gram21_run0 0 0 0 6 (137092156546104) true = box8291_13_gram21_right := by decide +kernel

private def box8291_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram21_left.bind (run row8291Orientation.signs 7 0x769887a9a74080a6a064a0969064))).map Grid.toRows)
private def box8291_13_gram22_run0 : Option (Grid 12) := box8291_13_gram22_run0Rows.map Grid.ofRows
private theorem box8291_13_gram22_run0_eq : (box8291_13_gram21_left.bind (run row8291Orientation.signs 7 0x769887a9a74080a6a064a0969064)) = box8291_13_gram22_run0 := by decide +kernel

private theorem box8291_13_gram22_run : box8291_13_gram21_left.bind (run row8291Orientation.signs 7 0x769887a9a74080a6a064a0969064) = box8291_13_gram22_run0 :=
  box8291_13_gram22_run0_eq

private def box8291_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram22_run0 0 0 0 4 (40245227579876) false).map Grid.toRows)
private def box8291_13_gram22_left : Option (Grid 12) := box8291_13_gram22_leftRows.map Grid.ofRows
private theorem box8291_13_gram22_left_eq : splitChild? row8291Orientation.signs box8291_13_gram22_run0 0 0 0 4 (40245227579876) false = box8291_13_gram22_left := by decide +kernel

private def box8291_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram22_run0 0 0 0 4 (40245227579876) true).map Grid.toRows)
private def box8291_13_gram22_right : Option (Grid 12) := box8291_13_gram22_rightRows.map Grid.ofRows
private theorem box8291_13_gram22_right_eq : splitChild? row8291Orientation.signs box8291_13_gram22_run0 0 0 0 4 (40245227579876) true = box8291_13_gram22_right := by decide +kernel

private def box8291_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram22_left.bind (run row8291Orientation.signs 32 0x32a6a376a2b5b2a56374a764ba8063704370a76074607640a340b24074b8b487b08780a6a07663746074a76470647043b042b480a7407640b24087a974b8b487b0877064b073a740764087a976a970647690a7403240a320b09880a67096a28690a4a0647043426082404310))).map Grid.toRows)
private def box8291_13_gram23_run0 : Option (Grid 12) := box8291_13_gram23_run0Rows.map Grid.ofRows
private theorem box8291_13_gram23_run0_eq : (box8291_13_gram22_left.bind (run row8291Orientation.signs 32 0x32a6a376a2b5b2a56374a764ba8063704370a76074607640a340b24074b8b487b08780a6a07663746074a76470647043b042b480a7407640b24087a974b8b487b0877064b073a740764087a976a970647690a7403240a320b09880a67096a28690a4a0647043426082404310)) = box8291_13_gram23_run0 := by decide +kernel

private def box8291_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram23_run0.bind (run row8291Orientation.signs 22 0x32a6a376a2b5b2a56374a764ba8063704370a76074607640a340b24074b8b487b08780a6a07663746074a764))).map Grid.toRows)
private def box8291_13_gram23_run32 : Option (Grid 12) := box8291_13_gram23_run32Rows.map Grid.ofRows
private theorem box8291_13_gram23_run32_eq : (box8291_13_gram23_run0.bind (run row8291Orientation.signs 22 0x32a6a376a2b5b2a56374a764ba8063704370a76074607640a340b24074b8b487b08780a6a07663746074a764)) = box8291_13_gram23_run32 := by decide +kernel

private theorem box8291_13_gram23_run : box8291_13_gram22_left.bind (run row8291Orientation.signs 54 0x32a6a376a2b5b2a56374a764ba8063704370a76074607640a340b24074b8b487b08780a6a07663746074a76470647043b042b480a7407640b24087a974b8b487b0877064b073a740764087a976a970647690a7403240a320b09880a67096a28690a4a0647043426082404310) = box8291_13_gram23_run32 :=
  run_from_eq row8291Orientation.signs 32 22 0x32a6a376a2b5b2a56374a764ba8063704370a76074607640a340b24074b8b487b08780a6a07663746074a76470647043b042b480a7407640b24087a974b8b487b0877064b073a740764087a976a970647690a7403240a320b09880a67096a28690a4a0647043426082404310 box8291_13_gram23_run0_eq (box8291_13_gram23_run32_eq)

def box8291_13_gram23 : Tree 12 := .close 54 0x32a6a376a2b5b2a56374a764ba8063704370a76074607640a340b24074b8b487b08780a6a07663746074a76470647043b042b480a7407640b24087a974b8b487b0877064b073a740764087a976a970647690a7403240a320b09880a67096a28690a4a0647043426082404310
private theorem box8291_13_gram23_checked : box8291_13_gram23.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram23_run (by decide +kernel)

private def box8291_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram22_right.bind (run row8291Orientation.signs 32 0x207672b5b2a56074b2437043b342ba607640754074a974b876a8b487b387b08783a6a286a3766374507454a250a2a0417690a780748063708740b098b0978296a28682949084704392618041a32163218240324021404310))).map Grid.toRows)
private def box8291_13_gram24_run0 : Option (Grid 12) := box8291_13_gram24_run0Rows.map Grid.ofRows
private theorem box8291_13_gram24_run0_eq : (box8291_13_gram22_right.bind (run row8291Orientation.signs 32 0x207672b5b2a56074b2437043b342ba607640754074a974b876a8b487b387b08783a6a286a3766374507454a250a2a0417690a780748063708740b098b0978296a28682949084704392618041a32163218240324021404310)) = box8291_13_gram24_run0 := by decide +kernel

private def box8291_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram24_run0.bind (run row8291Orientation.signs 12 0x207672b5b2a56074b2437043b342ba607640754074a974b8))).map Grid.toRows)
private def box8291_13_gram24_run32 : Option (Grid 12) := box8291_13_gram24_run32Rows.map Grid.ofRows
private theorem box8291_13_gram24_run32_eq : (box8291_13_gram24_run0.bind (run row8291Orientation.signs 12 0x207672b5b2a56074b2437043b342ba607640754074a974b8)) = box8291_13_gram24_run32 := by decide +kernel

private theorem box8291_13_gram24_run : box8291_13_gram22_right.bind (run row8291Orientation.signs 44 0x207672b5b2a56074b2437043b342ba607640754074a974b876a8b487b387b08783a6a286a3766374507454a250a2a0417690a780748063708740b098b0978296a28682949084704392618041a32163218240324021404310) = box8291_13_gram24_run32 :=
  run_from_eq row8291Orientation.signs 32 12 0x207672b5b2a56074b2437043b342ba607640754074a974b876a8b487b387b08783a6a286a3766374507454a250a2a0417690a780748063708740b098b0978296a28682949084704392618041a32163218240324021404310 box8291_13_gram24_run0_eq (box8291_13_gram24_run32_eq)

def box8291_13_gram24 : Tree 12 := .close 44 0x207672b5b2a56074b2437043b342ba607640754074a974b876a8b487b387b08783a6a286a3766374507454a250a2a0417690a780748063708740b098b0978296a28682949084704392618041a32163218240324021404310
private theorem box8291_13_gram24_checked : box8291_13_gram24.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram24_run (by decide +kernel)

def box8291_13_gram22 : Tree 12 := .split 7 0x769887a9a74080a6a064a0969064 0 4 (40245227579876) box8291_13_gram23 box8291_13_gram24
private theorem box8291_13_gram22_checked : box8291_13_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram22_run box8291_13_gram22_left_eq box8291_13_gram22_right_eq box8291_13_gram23_checked box8291_13_gram24_checked

private def box8291_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram21_right.bind (run row8291Orientation.signs 2 0x80a6a064))).map Grid.toRows)
private def box8291_13_gram25_run0 : Option (Grid 12) := box8291_13_gram25_run0Rows.map Grid.ofRows
private theorem box8291_13_gram25_run0_eq : (box8291_13_gram21_right.bind (run row8291Orientation.signs 2 0x80a6a064)) = box8291_13_gram25_run0 := by decide +kernel

private theorem box8291_13_gram25_run : box8291_13_gram21_right.bind (run row8291Orientation.signs 2 0x80a6a064) = box8291_13_gram25_run0 :=
  box8291_13_gram25_run0_eq

private def box8291_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram25_run0 0 0 0 4 (40245227579876) false).map Grid.toRows)
private def box8291_13_gram25_left : Option (Grid 12) := box8291_13_gram25_leftRows.map Grid.ofRows
private theorem box8291_13_gram25_left_eq : splitChild? row8291Orientation.signs box8291_13_gram25_run0 0 0 0 4 (40245227579876) false = box8291_13_gram25_left := by decide +kernel

private def box8291_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram25_run0 0 0 0 4 (40245227579876) true).map Grid.toRows)
private def box8291_13_gram25_right : Option (Grid 12) := box8291_13_gram25_rightRows.map Grid.ofRows
private theorem box8291_13_gram25_right_eq : splitChild? row8291Orientation.signs box8291_13_gram25_run0 0 0 0 4 (40245227579876) true = box8291_13_gram25_right := by decide +kernel

private def box8291_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram25_left.bind (run row8291Orientation.signs 13 0x50a28240a286806282408062824072307043a041804132404310))).map Grid.toRows)
private def box8291_13_gram26_run0 : Option (Grid 12) := box8291_13_gram26_run0Rows.map Grid.ofRows
private theorem box8291_13_gram26_run0_eq : (box8291_13_gram25_left.bind (run row8291Orientation.signs 13 0x50a28240a286806282408062824072307043a041804132404310)) = box8291_13_gram26_run0 := by decide +kernel

private theorem box8291_13_gram26_run : box8291_13_gram25_left.bind (run row8291Orientation.signs 13 0x50a28240a286806282408062824072307043a041804132404310) = box8291_13_gram26_run0 :=
  box8291_13_gram26_run0_eq

private def box8291_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram26_run0 0 0 0 6 (148033142990482) false).map Grid.toRows)
private def box8291_13_gram26_left : Option (Grid 12) := box8291_13_gram26_leftRows.map Grid.ofRows
private theorem box8291_13_gram26_left_eq : splitChild? row8291Orientation.signs box8291_13_gram26_run0 0 0 0 6 (148033142990482) false = box8291_13_gram26_left := by decide +kernel

private def box8291_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram26_run0 0 0 0 6 (148033142990482) true).map Grid.toRows)
private def box8291_13_gram26_right : Option (Grid 12) := box8291_13_gram26_rightRows.map Grid.ofRows
private theorem box8291_13_gram26_right_eq : splitChild? row8291Orientation.signs box8291_13_gram26_run0 0 0 0 6 (148033142990482) true = box8291_13_gram26_right := by decide +kernel

private def box8291_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram26_left.bind (run row8291Orientation.signs 17 0x652065a850a885b750a285a0754087a9a28650a254a0a780824080a6a286a0645042))).map Grid.toRows)
private def box8291_13_gram27_run0 : Option (Grid 12) := box8291_13_gram27_run0Rows.map Grid.ofRows
private theorem box8291_13_gram27_run0_eq : (box8291_13_gram26_left.bind (run row8291Orientation.signs 17 0x652065a850a885b750a285a0754087a9a28650a254a0a780824080a6a286a0645042)) = box8291_13_gram27_run0 := by decide +kernel

private theorem box8291_13_gram27_run : box8291_13_gram26_left.bind (run row8291Orientation.signs 17 0x652065a850a885b750a285a0754087a9a28650a254a0a780824080a6a286a0645042) = box8291_13_gram27_run0 :=
  box8291_13_gram27_run0_eq

def box8291_13_gram27 : Tree 12 := .close 17 0x652065a850a885b750a285a0754087a9a28650a254a0a780824080a6a286a0645042
private theorem box8291_13_gram27_checked : box8291_13_gram27.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram27_run (by decide +kernel)

private def box8291_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram26_right.bind (run row8291Orientation.signs 32 0x50a885b787b5504285a0754087a975b885b7705454a250a2a7928062a04285a07540824087a9a286928642a58264705454a250a2a7928062a042504282407240a286928642a58294a28642a582948240a28642a582948062a28642a582948240a28642a58240a2868062824080a6a064))).map Grid.toRows)
private def box8291_13_gram28_run0 : Option (Grid 12) := box8291_13_gram28_run0Rows.map Grid.ofRows
private theorem box8291_13_gram28_run0_eq : (box8291_13_gram26_right.bind (run row8291Orientation.signs 32 0x50a885b787b5504285a0754087a975b885b7705454a250a2a7928062a04285a07540824087a9a286928642a58264705454a250a2a7928062a042504282407240a286928642a58294a28642a582948240a28642a582948062a28642a582948240a28642a58240a2868062824080a6a064)) = box8291_13_gram28_run0 := by decide +kernel

private def box8291_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram28_run0.bind (run row8291Orientation.signs 24 0x50a885b787b5504285a0754087a975b885b7705454a250a2a7928062a04285a07540824087a9a286928642a582647054))).map Grid.toRows)
private def box8291_13_gram28_run32 : Option (Grid 12) := box8291_13_gram28_run32Rows.map Grid.ofRows
private theorem box8291_13_gram28_run32_eq : (box8291_13_gram28_run0.bind (run row8291Orientation.signs 24 0x50a885b787b5504285a0754087a975b885b7705454a250a2a7928062a04285a07540824087a9a286928642a582647054)) = box8291_13_gram28_run32 := by decide +kernel

private theorem box8291_13_gram28_run : box8291_13_gram26_right.bind (run row8291Orientation.signs 56 0x50a885b787b5504285a0754087a975b885b7705454a250a2a7928062a04285a07540824087a9a286928642a58264705454a250a2a7928062a042504282407240a286928642a58294a28642a582948240a28642a582948062a28642a582948240a28642a58240a2868062824080a6a064) = box8291_13_gram28_run32 :=
  run_from_eq row8291Orientation.signs 32 24 0x50a885b787b5504285a0754087a975b885b7705454a250a2a7928062a04285a07540824087a9a286928642a58264705454a250a2a7928062a042504282407240a286928642a58294a28642a582948240a28642a582948062a28642a582948240a28642a58240a2868062824080a6a064 box8291_13_gram28_run0_eq (box8291_13_gram28_run32_eq)

def box8291_13_gram28 : Tree 12 := .close 56 0x50a885b787b5504285a0754087a975b885b7705454a250a2a7928062a04285a07540824087a9a286928642a58264705454a250a2a7928062a042504282407240a286928642a58294a28642a582948240a28642a582948062a28642a582948240a28642a58240a2868062824080a6a064
private theorem box8291_13_gram28_checked : box8291_13_gram28.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram28_run (by decide +kernel)

def box8291_13_gram26 : Tree 12 := .split 13 0x50a28240a286806282408062824072307043a041804132404310 0 6 (148033142990482) box8291_13_gram27 box8291_13_gram28
private theorem box8291_13_gram26_checked : box8291_13_gram26.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram26_run box8291_13_gram26_left_eq box8291_13_gram26_right_eq box8291_13_gram27_checked box8291_13_gram28_checked

private def box8291_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram25_right.bind (run row8291Orientation.signs 32 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a885b795a482945074b243b04354a250a2a7928062b052b342754082407240324087a9b097b487b387a28642a5a0945074b24354a250a2a79290427540834082407240324087a9a286928642a5a094908454a250a2a79280628240a286a094908480628240806282407240723080a68296a0647043806282919261324021404310))).map Grid.toRows)
private def box8291_13_gram29_run0 : Option (Grid 12) := box8291_13_gram29_run0Rows.map Grid.ofRows
private theorem box8291_13_gram29_run0_eq : (box8291_13_gram25_right.bind (run row8291Orientation.signs 32 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a885b795a482945074b243b04354a250a2a7928062b052b342754082407240324087a9b097b487b387a28642a5a0945074b24354a250a2a79290427540834082407240324087a9a286928642a5a094908454a250a2a79280628240a286a094908480628240806282407240723080a68296a0647043806282919261324021404310)) = box8291_13_gram29_run0 := by decide +kernel

private def box8291_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram29_run0.bind (run row8291Orientation.signs 32 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a885b795a482945074b243b04354a250a2a7928062b052b342754082407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7929042754083408240))).map Grid.toRows)
private def box8291_13_gram29_run32 : Option (Grid 12) := box8291_13_gram29_run32Rows.map Grid.ofRows
private theorem box8291_13_gram29_run32_eq : (box8291_13_gram29_run0.bind (run row8291Orientation.signs 32 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a885b795a482945074b243b04354a250a2a7928062b052b342754082407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7929042754083408240)) = box8291_13_gram29_run32 := by decide +kernel

private def box8291_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram29_run32.bind (run row8291Orientation.signs 22 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a8))).map Grid.toRows)
private def box8291_13_gram29_run64 : Option (Grid 12) := box8291_13_gram29_run64Rows.map Grid.ofRows
private theorem box8291_13_gram29_run64_eq : (box8291_13_gram29_run32.bind (run row8291Orientation.signs 22 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a8)) = box8291_13_gram29_run64 := by decide +kernel

private theorem box8291_13_gram29_run : box8291_13_gram25_right.bind (run row8291Orientation.signs 86 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a885b795a482945074b243b04354a250a2a7928062b052b342754082407240324087a9b097b487b387a28642a5a0945074b24354a250a2a79290427540834082407240324087a9a286928642a5a094908454a250a2a79280628240a286a094908480628240806282407240723080a68296a0647043806282919261324021404310) = box8291_13_gram29_run64 :=
  run_from_eq row8291Orientation.signs 32 54 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a885b795a482945074b243b04354a250a2a7928062b052b342754082407240324087a9b097b487b387a28642a5a0945074b24354a250a2a79290427540834082407240324087a9a286928642a5a094908454a250a2a79280628240a286a094908480628240806282407240723080a68296a0647043806282919261324021404310 box8291_13_gram29_run0_eq (run_from_eq row8291Orientation.signs 32 22 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a885b795a482945074b243b04354a250a2a7928062b052b342754082407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7929042754083408240 box8291_13_gram29_run32_eq (box8291_13_gram29_run64_eq))

def box8291_13_gram29 : Tree 12 := .close 86 0xb095b985b975b0747043506285909580b480754074b895a865a885b7b04380625062b052b480754087a965a885b795a482945074b243b04354a250a2a7928062b052b342754082407240324087a9b097b487b387a28642a5a0945074b24354a250a2a79290427540834082407240324087a9a286928642a5a094908454a250a2a79280628240a286a094908480628240806282407240723080a68296a0647043806282919261324021404310
private theorem box8291_13_gram29_checked : box8291_13_gram29.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram29_run (by decide +kernel)

def box8291_13_gram25 : Tree 12 := .split 2 0x80a6a064 0 4 (40245227579876) box8291_13_gram26 box8291_13_gram29
private theorem box8291_13_gram25_checked : box8291_13_gram25.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram25_run box8291_13_gram25_left_eq box8291_13_gram25_right_eq box8291_13_gram26_checked box8291_13_gram29_checked

def box8291_13_gram21 : Tree 12 := .split 4 0x7031714390414310 0 6 (137092156546104) box8291_13_gram22 box8291_13_gram25
private theorem box8291_13_gram21_checked : box8291_13_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram21_run box8291_13_gram21_left_eq box8291_13_gram21_right_eq box8291_13_gram22_checked box8291_13_gram25_checked

private def box8291_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram20_right.bind (run row8291Orientation.signs 8 0x72308296907470439261324021404310))).map Grid.toRows)
private def box8291_13_gram30_run0 : Option (Grid 12) := box8291_13_gram30_run0Rows.map Grid.ofRows
private theorem box8291_13_gram30_run0_eq : (box8291_13_gram20_right.bind (run row8291Orientation.signs 8 0x72308296907470439261324021404310)) = box8291_13_gram30_run0 := by decide +kernel

private theorem box8291_13_gram30_run : box8291_13_gram20_right.bind (run row8291Orientation.signs 8 0x72308296907470439261324021404310) = box8291_13_gram30_run0 :=
  box8291_13_gram30_run0_eq

private def box8291_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram30_run0 0 0 0 6 (137092156546104) false).map Grid.toRows)
private def box8291_13_gram30_left : Option (Grid 12) := box8291_13_gram30_leftRows.map Grid.ofRows
private theorem box8291_13_gram30_left_eq : splitChild? row8291Orientation.signs box8291_13_gram30_run0 0 0 0 6 (137092156546104) false = box8291_13_gram30_left := by decide +kernel

private def box8291_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram30_run0 0 0 0 6 (137092156546104) true).map Grid.toRows)
private def box8291_13_gram30_right : Option (Grid 12) := box8291_13_gram30_rightRows.map Grid.ofRows
private theorem box8291_13_gram30_right_eq : splitChild? row8291Orientation.signs box8291_13_gram30_run0 0 0 0 6 (137092156546104) true = box8291_13_gram30_right := by decide +kernel

private theorem box8291_13_gram31_run : box8291_13_gram30_left.bind (run row8291Orientation.signs 0 0x0) = box8291_13_gram30_left :=
  run_from_zero row8291Orientation.signs 0 box8291_13_gram30_left

private def box8291_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram30_left 0 0 0 4 (65371098534974) false).map Grid.toRows)
private def box8291_13_gram31_left : Option (Grid 12) := box8291_13_gram31_leftRows.map Grid.ofRows
private theorem box8291_13_gram31_left_eq : splitChild? row8291Orientation.signs box8291_13_gram30_left 0 0 0 4 (65371098534974) false = box8291_13_gram31_left := by decide +kernel

private def box8291_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram30_left 0 0 0 4 (65371098534974) true).map Grid.toRows)
private def box8291_13_gram31_right : Option (Grid 12) := box8291_13_gram31_rightRows.map Grid.ofRows
private theorem box8291_13_gram31_right_eq : splitChild? row8291Orientation.signs box8291_13_gram30_left 0 0 0 4 (65371098534974) true = box8291_13_gram31_right := by decide +kernel

private def box8291_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram31_left.bind (run row8291Orientation.signs 32 0x72b5b2a5b243ba80b480754072403240b387b08783a6a28682a58294a0946374b04370435062b05276a974b865a885b7b097b387b24350a2b3429042754087a9b487b38742a5a0945074b24354a250a2a792904292617540834072403240214087a9a28642a5a094908454a250a2a792806272408296a28682947043926163418041a32121404310))).map Grid.toRows)
private def box8291_13_gram32_run0 : Option (Grid 12) := box8291_13_gram32_run0Rows.map Grid.ofRows
private theorem box8291_13_gram32_run0_eq : (box8291_13_gram31_left.bind (run row8291Orientation.signs 32 0x72b5b2a5b243ba80b480754072403240b387b08783a6a28682a58294a0946374b04370435062b05276a974b865a885b7b097b387b24350a2b3429042754087a9b487b38742a5a0945074b24354a250a2a792904292617540834072403240214087a9a28642a5a094908454a250a2a792806272408296a28682947043926163418041a32121404310)) = box8291_13_gram32_run0 := by decide +kernel

private def box8291_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram32_run0.bind (run row8291Orientation.signs 32 0x72b5b2a5b243ba80b480754072403240b387b08783a6a28682a58294a0946374b04370435062b05276a974b865a885b7b097b387b24350a2b3429042754087a9b487b38742a5a094))).map Grid.toRows)
private def box8291_13_gram32_run32 : Option (Grid 12) := box8291_13_gram32_run32Rows.map Grid.ofRows
private theorem box8291_13_gram32_run32_eq : (box8291_13_gram32_run0.bind (run row8291Orientation.signs 32 0x72b5b2a5b243ba80b480754072403240b387b08783a6a28682a58294a0946374b04370435062b05276a974b865a885b7b097b387b24350a2b3429042754087a9b487b38742a5a094)) = box8291_13_gram32_run32 := by decide +kernel

private def box8291_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram32_run32.bind (run row8291Orientation.signs 4 0x72b5b2a5b243ba80))).map Grid.toRows)
private def box8291_13_gram32_run64 : Option (Grid 12) := box8291_13_gram32_run64Rows.map Grid.ofRows
private theorem box8291_13_gram32_run64_eq : (box8291_13_gram32_run32.bind (run row8291Orientation.signs 4 0x72b5b2a5b243ba80)) = box8291_13_gram32_run64 := by decide +kernel

private theorem box8291_13_gram32_run : box8291_13_gram31_left.bind (run row8291Orientation.signs 68 0x72b5b2a5b243ba80b480754072403240b387b08783a6a28682a58294a0946374b04370435062b05276a974b865a885b7b097b387b24350a2b3429042754087a9b487b38742a5a0945074b24354a250a2a792904292617540834072403240214087a9a28642a5a094908454a250a2a792806272408296a28682947043926163418041a32121404310) = box8291_13_gram32_run64 :=
  run_from_eq row8291Orientation.signs 32 36 0x72b5b2a5b243ba80b480754072403240b387b08783a6a28682a58294a0946374b04370435062b05276a974b865a885b7b097b387b24350a2b3429042754087a9b487b38742a5a0945074b24354a250a2a792904292617540834072403240214087a9a28642a5a094908454a250a2a792806272408296a28682947043926163418041a32121404310 box8291_13_gram32_run0_eq (run_from_eq row8291Orientation.signs 32 4 0x72b5b2a5b243ba80b480754072403240b387b08783a6a28682a58294a0946374b04370435062b05276a974b865a885b7b097b387b24350a2b3429042754087a9b487b38742a5a094 box8291_13_gram32_run32_eq (box8291_13_gram32_run64_eq))

def box8291_13_gram32 : Tree 12 := .close 68 0x72b5b2a5b243ba80b480754072403240b387b08783a6a28682a58294a0946374b04370435062b05276a974b865a885b7b097b387b24350a2b3429042754087a9b487b38742a5a0945074b24354a250a2a792904292617540834072403240214087a9a28642a5a094908454a250a2a792806272408296a28682947043926163418041a32121404310
private theorem box8291_13_gram32_checked : box8291_13_gram32.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram32_run (by decide +kernel)

private def box8291_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram31_right.bind (run row8291Orientation.signs 32 0xb065509250626520b6a895a865a885b750b7b08750a28062ba52b0529042754087a9a28642a595a482945074b243b04354a250a2a79275403240b097b487b3878296a28642a58294a0945074724354a250a29042926183403240214087a9a28642a5a79280628296a2868294908490647243704392618041324021404310))).map Grid.toRows)
private def box8291_13_gram33_run0 : Option (Grid 12) := box8291_13_gram33_run0Rows.map Grid.ofRows
private theorem box8291_13_gram33_run0_eq : (box8291_13_gram31_right.bind (run row8291Orientation.signs 32 0xb065509250626520b6a895a865a885b750b7b08750a28062ba52b0529042754087a9a28642a595a482945074b243b04354a250a2a79275403240b097b487b3878296a28642a58294a0945074724354a250a29042926183403240214087a9a28642a5a79280628296a2868294908490647243704392618041324021404310)) = box8291_13_gram33_run0 := by decide +kernel

private def box8291_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram33_run0.bind (run row8291Orientation.signs 31 0xb065509250626520b6a895a865a885b750b7b08750a28062ba52b0529042754087a9a28642a595a482945074b243b04354a250a2a79275403240b097b487))).map Grid.toRows)
private def box8291_13_gram33_run32 : Option (Grid 12) := box8291_13_gram33_run32Rows.map Grid.ofRows
private theorem box8291_13_gram33_run32_eq : (box8291_13_gram33_run0.bind (run row8291Orientation.signs 31 0xb065509250626520b6a895a865a885b750b7b08750a28062ba52b0529042754087a9a28642a595a482945074b243b04354a250a2a79275403240b097b487)) = box8291_13_gram33_run32 := by decide +kernel

private theorem box8291_13_gram33_run : box8291_13_gram31_right.bind (run row8291Orientation.signs 63 0xb065509250626520b6a895a865a885b750b7b08750a28062ba52b0529042754087a9a28642a595a482945074b243b04354a250a2a79275403240b097b487b3878296a28642a58294a0945074724354a250a29042926183403240214087a9a28642a5a79280628296a2868294908490647243704392618041324021404310) = box8291_13_gram33_run32 :=
  run_from_eq row8291Orientation.signs 32 31 0xb065509250626520b6a895a865a885b750b7b08750a28062ba52b0529042754087a9a28642a595a482945074b243b04354a250a2a79275403240b097b487b3878296a28642a58294a0945074724354a250a29042926183403240214087a9a28642a5a79280628296a2868294908490647243704392618041324021404310 box8291_13_gram33_run0_eq (box8291_13_gram33_run32_eq)

def box8291_13_gram33 : Tree 12 := .close 63 0xb065509250626520b6a895a865a885b750b7b08750a28062ba52b0529042754087a9a28642a595a482945074b243b04354a250a2a79275403240b097b487b3878296a28642a58294a0945074724354a250a29042926183403240214087a9a28642a5a79280628296a2868294908490647243704392618041324021404310
private theorem box8291_13_gram33_checked : box8291_13_gram33.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram33_run (by decide +kernel)

def box8291_13_gram31 : Tree 12 := .split 0 0x0 0 4 (65371098534974) box8291_13_gram32 box8291_13_gram33
private theorem box8291_13_gram31_checked : box8291_13_gram31.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram31_run box8291_13_gram31_left_eq box8291_13_gram31_right_eq box8291_13_gram32_checked box8291_13_gram33_checked

private def box8291_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram30_right.bind (run row8291Orientation.signs 32 0x405354a25362506265a995a865a885b753b7b38783a6a28642a595a48294b34285a09580b4807540324087a985b7a286a086b2a542a58294507454a250a2a7928062b052879082907540a3407240a2869286a08642a582945074b243b04354a250a280628290b387a286928642a58790829083a6a2869286a086908480628290a310b09780a6a08690a4a0649062806263406310))).map Grid.toRows)
private def box8291_13_gram34_run0 : Option (Grid 12) := box8291_13_gram34_run0Rows.map Grid.ofRows
private theorem box8291_13_gram34_run0_eq : (box8291_13_gram30_right.bind (run row8291Orientation.signs 32 0x405354a25362506265a995a865a885b753b7b38783a6a28642a595a48294b34285a09580b4807540324087a985b7a286a086b2a542a58294507454a250a2a7928062b052879082907540a3407240a2869286a08642a582945074b243b04354a250a280628290b387a286928642a58790829083a6a2869286a086908480628290a310b09780a6a08690a4a0649062806263406310)) = box8291_13_gram34_run0 := by decide +kernel

private def box8291_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram34_run0.bind (run row8291Orientation.signs 32 0x405354a25362506265a995a865a885b753b7b38783a6a28642a595a48294b34285a09580b4807540324087a985b7a286a086b2a542a58294507454a250a2a7928062b052879082907540a3407240a2869286a086))).map Grid.toRows)
private def box8291_13_gram34_run32 : Option (Grid 12) := box8291_13_gram34_run32Rows.map Grid.ofRows
private theorem box8291_13_gram34_run32_eq : (box8291_13_gram34_run0.bind (run row8291Orientation.signs 32 0x405354a25362506265a995a865a885b753b7b38783a6a28642a595a48294b34285a09580b4807540324087a985b7a286a086b2a542a58294507454a250a2a7928062b052879082907540a3407240a2869286a086)) = box8291_13_gram34_run32 := by decide +kernel

private def box8291_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram34_run32.bind (run row8291Orientation.signs 10 0x405354a25362506265a995a865a885b753b7b387))).map Grid.toRows)
private def box8291_13_gram34_run64 : Option (Grid 12) := box8291_13_gram34_run64Rows.map Grid.ofRows
private theorem box8291_13_gram34_run64_eq : (box8291_13_gram34_run32.bind (run row8291Orientation.signs 10 0x405354a25362506265a995a865a885b753b7b387)) = box8291_13_gram34_run64 := by decide +kernel

private theorem box8291_13_gram34_run : box8291_13_gram30_right.bind (run row8291Orientation.signs 74 0x405354a25362506265a995a865a885b753b7b38783a6a28642a595a48294b34285a09580b4807540324087a985b7a286a086b2a542a58294507454a250a2a7928062b052879082907540a3407240a2869286a08642a582945074b243b04354a250a280628290b387a286928642a58790829083a6a2869286a086908480628290a310b09780a6a08690a4a0649062806263406310) = box8291_13_gram34_run64 :=
  run_from_eq row8291Orientation.signs 32 42 0x405354a25362506265a995a865a885b753b7b38783a6a28642a595a48294b34285a09580b4807540324087a985b7a286a086b2a542a58294507454a250a2a7928062b052879082907540a3407240a2869286a08642a582945074b243b04354a250a280628290b387a286928642a58790829083a6a2869286a086908480628290a310b09780a6a08690a4a0649062806263406310 box8291_13_gram34_run0_eq (run_from_eq row8291Orientation.signs 32 10 0x405354a25362506265a995a865a885b753b7b38783a6a28642a595a48294b34285a09580b4807540324087a985b7a286a086b2a542a58294507454a250a2a7928062b052879082907540a3407240a2869286a086 box8291_13_gram34_run32_eq (box8291_13_gram34_run64_eq))

def box8291_13_gram34 : Tree 12 := .close 74 0x405354a25362506265a995a865a885b753b7b38783a6a28642a595a48294b34285a09580b4807540324087a985b7a286a086b2a542a58294507454a250a2a7928062b052879082907540a3407240a2869286a08642a582945074b243b04354a250a280628290b387a286928642a58790829083a6a2869286a086908480628290a310b09780a6a08690a4a0649062806263406310
private theorem box8291_13_gram34_checked : box8291_13_gram34.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram34_run (by decide +kernel)

def box8291_13_gram30 : Tree 12 := .split 8 0x72308296907470439261324021404310 0 6 (137092156546104) box8291_13_gram31 box8291_13_gram34
private theorem box8291_13_gram30_checked : box8291_13_gram30.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram30_run box8291_13_gram30_left_eq box8291_13_gram30_right_eq box8291_13_gram31_checked box8291_13_gram34_checked

def box8291_13_gram20 : Tree 12 := .split 0 0x0 0 4 (52808163057425) box8291_13_gram21 box8291_13_gram30
private theorem box8291_13_gram20_checked : box8291_13_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram20_run box8291_13_gram20_left_eq box8291_13_gram20_right_eq box8291_13_gram21_checked box8291_13_gram30_checked

private def box8291_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram19_right.bind (run row8291Orientation.signs 32 0xa25454a25420a28642a550a4826454a24062a28642a58294a286428642a582948290a28642a5809490628290a286928682909286908482a0a09880a68094a0649062))).map Grid.toRows)
private def box8291_13_gram35_run0 : Option (Grid 12) := box8291_13_gram35_run0Rows.map Grid.ofRows
private theorem box8291_13_gram35_run0_eq : (box8291_13_gram19_right.bind (run row8291Orientation.signs 32 0xa25454a25420a28642a550a4826454a24062a28642a58294a286428642a582948290a28642a5809490628290a286928682909286908482a0a09880a68094a0649062)) = box8291_13_gram35_run0 := by decide +kernel

private def box8291_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram35_run0.bind (run row8291Orientation.signs 1 0xa254))).map Grid.toRows)
private def box8291_13_gram35_run32 : Option (Grid 12) := box8291_13_gram35_run32Rows.map Grid.ofRows
private theorem box8291_13_gram35_run32_eq : (box8291_13_gram35_run0.bind (run row8291Orientation.signs 1 0xa254)) = box8291_13_gram35_run32 := by decide +kernel

private theorem box8291_13_gram35_run : box8291_13_gram19_right.bind (run row8291Orientation.signs 33 0xa25454a25420a28642a550a4826454a24062a28642a58294a286428642a582948290a28642a5809490628290a286928682909286908482a0a09880a68094a0649062) = box8291_13_gram35_run32 :=
  run_from_eq row8291Orientation.signs 32 1 0xa25454a25420a28642a550a4826454a24062a28642a58294a286428642a582948290a28642a5809490628290a286928682909286908482a0a09880a68094a0649062 box8291_13_gram35_run0_eq (box8291_13_gram35_run32_eq)

def box8291_13_gram35 : Tree 12 := .close 33 0xa25454a25420a28642a550a4826454a24062a28642a58294a286428642a582948290a28642a5809490628290a286928682909286908482a0a09880a68094a0649062
private theorem box8291_13_gram35_checked : box8291_13_gram35.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram35_run (by decide +kernel)

def box8291_13_gram19 : Tree 12 := .split 0 0x0 0 6 (158974129434860) box8291_13_gram20 box8291_13_gram35
private theorem box8291_13_gram19_checked : box8291_13_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram19_run box8291_13_gram19_left_eq box8291_13_gram19_right_eq box8291_13_gram20_checked box8291_13_gram35_checked

private def box8291_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram18_right.bind (run row8291Orientation.signs 5 0x908480a6a06490626042))).map Grid.toRows)
private def box8291_13_gram36_run0 : Option (Grid 12) := box8291_13_gram36_run0Rows.map Grid.ofRows
private theorem box8291_13_gram36_run0_eq : (box8291_13_gram18_right.bind (run row8291Orientation.signs 5 0x908480a6a06490626042)) = box8291_13_gram36_run0 := by decide +kernel

private theorem box8291_13_gram36_run : box8291_13_gram18_right.bind (run row8291Orientation.signs 5 0x908480a6a06490626042) = box8291_13_gram36_run0 :=
  box8291_13_gram36_run0_eq

private def box8291_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram36_run0 0 0 0 6 (139774003155487) false).map Grid.toRows)
private def box8291_13_gram36_left : Option (Grid 12) := box8291_13_gram36_leftRows.map Grid.ofRows
private theorem box8291_13_gram36_left_eq : splitChild? row8291Orientation.signs box8291_13_gram36_run0 0 0 0 6 (139774003155487) false = box8291_13_gram36_left := by decide +kernel

private def box8291_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram36_run0 0 0 0 6 (139774003155487) true).map Grid.toRows)
private def box8291_13_gram36_right : Option (Grid 12) := box8291_13_gram36_rightRows.map Grid.ofRows
private theorem box8291_13_gram36_right_eq : splitChild? row8291Orientation.signs box8291_13_gram36_run0 0 0 0 6 (139774003155487) true = box8291_13_gram36_right := by decide +kernel

private theorem box8291_13_gram37_run : box8291_13_gram36_left.bind (run row8291Orientation.signs 0 0x0) = box8291_13_gram36_left :=
  run_from_zero row8291Orientation.signs 0 box8291_13_gram36_left

private def box8291_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram36_left 0 0 0 4 (96754338516032) false).map Grid.toRows)
private def box8291_13_gram37_left : Option (Grid 12) := box8291_13_gram37_leftRows.map Grid.ofRows
private theorem box8291_13_gram37_left_eq : splitChild? row8291Orientation.signs box8291_13_gram36_left 0 0 0 4 (96754338516032) false = box8291_13_gram37_left := by decide +kernel

private def box8291_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram36_left 0 0 0 4 (96754338516032) true).map Grid.toRows)
private def box8291_13_gram37_right : Option (Grid 12) := box8291_13_gram37_rightRows.map Grid.ofRows
private theorem box8291_13_gram37_right_eq : splitChild? row8291Orientation.signs box8291_13_gram36_left 0 0 0 4 (96754338516032) true = box8291_13_gram37_right := by decide +kernel

private def box8291_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram37_left.bind (run row8291Orientation.signs 32 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a086908672b5b2a542a58294b24372438062b052b3428790ba80b48075403240b087a286a08672b542a582945074b24354a250a28062b05287907540a286a08642a58294b243b04354a250a2806250423240b487b3878296a28642a58294b0739261879083402140a286a08642a5806283a68296a2868294a36470439261634021404310))).map Grid.toRows)
private def box8291_13_gram38_run0 : Option (Grid 12) := box8291_13_gram38_run0Rows.map Grid.ofRows
private theorem box8291_13_gram38_run0_eq : (box8291_13_gram37_left.bind (run row8291Orientation.signs 32 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a086908672b5b2a542a58294b24372438062b052b3428790ba80b48075403240b087a286a08672b542a582945074b24354a250a28062b05287907540a286a08642a58294b243b04354a250a2806250423240b487b3878296a28642a58294b0739261879083402140a286a08642a5806283a68296a2868294a36470439261634021404310)) = box8291_13_gram38_run0 := by decide +kernel

private def box8291_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram38_run0.bind (run row8291Orientation.signs 32 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a086908672b5b2a542a58294b24372438062b052b3428790ba80b48075403240b087a286a08672b542a582945074b24354a250a28062b05287907540a286a08642a58294))).map Grid.toRows)
private def box8291_13_gram38_run32 : Option (Grid 12) := box8291_13_gram38_run32Rows.map Grid.ofRows
private theorem box8291_13_gram38_run32_eq : (box8291_13_gram38_run0.bind (run row8291Orientation.signs 32 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a086908672b5b2a542a58294b24372438062b052b3428790ba80b48075403240b087a286a08672b542a582945074b24354a250a28062b05287907540a286a08642a58294)) = box8291_13_gram38_run32 := by decide +kernel

private def box8291_13_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram38_run32.bind (run row8291Orientation.signs 24 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a0869086))).map Grid.toRows)
private def box8291_13_gram38_run64 : Option (Grid 12) := box8291_13_gram38_run64Rows.map Grid.ofRows
private theorem box8291_13_gram38_run64_eq : (box8291_13_gram38_run32.bind (run row8291Orientation.signs 24 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a0869086)) = box8291_13_gram38_run64 := by decide +kernel

private theorem box8291_13_gram38_run : box8291_13_gram37_left.bind (run row8291Orientation.signs 88 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a086908672b5b2a542a58294b24372438062b052b3428790ba80b48075403240b087a286a08672b542a582945074b24354a250a28062b05287907540a286a08642a58294b243b04354a250a2806250423240b487b3878296a28642a58294b0739261879083402140a286a08642a5806283a68296a2868294a36470439261634021404310) = box8291_13_gram38_run64 :=
  run_from_eq row8291Orientation.signs 32 56 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a086908672b5b2a542a58294b24372438062b052b3428790ba80b48075403240b087a286a08672b542a582945074b24354a250a28062b05287907540a286a08642a58294b243b04354a250a2806250423240b487b3878296a28642a58294b0739261879083402140a286a08642a5806283a68296a2868294a36470439261634021404310 box8291_13_gram38_run0_eq (run_from_eq row8291Orientation.signs 32 24 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a086908672b5b2a542a58294b24372438062b052b3428790ba80b48075403240b087a286a08672b542a582945074b24354a250a28062b05287907540a286a08642a58294 box8291_13_gram38_run32_eq (box8291_13_gram38_run64_eq))

def box8291_13_gram38 : Tree 12 := .close 88 0x20b7b287b08782a68296a2b572b5b2a5b2437243b472b072b04292618790ba80b48032402140b387b087a286a086908672b5b2a542a58294b24372438062b052b3428790ba80b48075403240b087a286a08672b542a582945074b24354a250a28062b05287907540a286a08642a58294b243b04354a250a2806250423240b487b3878296a28642a58294b0739261879083402140a286a08642a5806283a68296a2868294a36470439261634021404310
private theorem box8291_13_gram38_checked : box8291_13_gram38.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram38_run (by decide +kernel)

private def box8291_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram37_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_13_gram39_run0 : Option (Grid 12) := box8291_13_gram39_run0Rows.map Grid.ofRows
private theorem box8291_13_gram39_run0_eq : (box8291_13_gram37_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_13_gram39_run0 := by decide +kernel

private theorem box8291_13_gram39_run : box8291_13_gram37_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_13_gram39_run0 :=
  box8291_13_gram39_run0_eq

def box8291_13_gram39 : Tree 12 := .close 1 0x6140
private theorem box8291_13_gram39_checked : box8291_13_gram39.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram39_run (by decide +kernel)

def box8291_13_gram37 : Tree 12 := .split 0 0x0 0 4 (96754338516032) box8291_13_gram38 box8291_13_gram39
private theorem box8291_13_gram37_checked : box8291_13_gram37.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram37_run box8291_13_gram37_left_eq box8291_13_gram37_right_eq box8291_13_gram38_checked box8291_13_gram39_checked

private def box8291_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram36_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_13_gram40_run0 : Option (Grid 12) := box8291_13_gram40_run0Rows.map Grid.ofRows
private theorem box8291_13_gram40_run0_eq : (box8291_13_gram36_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_13_gram40_run0 := by decide +kernel

private theorem box8291_13_gram40_run : box8291_13_gram36_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_13_gram40_run0 :=
  box8291_13_gram40_run0_eq

def box8291_13_gram40 : Tree 12 := .close 1 0x6140
private theorem box8291_13_gram40_checked : box8291_13_gram40.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram40_run (by decide +kernel)

def box8291_13_gram36 : Tree 12 := .split 5 0x908480a6a06490626042 0 6 (139774003155487) box8291_13_gram37 box8291_13_gram40
private theorem box8291_13_gram36_checked : box8291_13_gram36.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram36_run box8291_13_gram36_left_eq box8291_13_gram36_right_eq box8291_13_gram37_checked box8291_13_gram40_checked

def box8291_13_gram18 : Tree 12 := .split 0 0x0 0 4 (77934034012523) box8291_13_gram19 box8291_13_gram36
theorem box8291_13_gram18_checked : box8291_13_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram18_run box8291_13_gram18_left_eq box8291_13_gram18_right_eq box8291_13_gram19_checked box8291_13_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
