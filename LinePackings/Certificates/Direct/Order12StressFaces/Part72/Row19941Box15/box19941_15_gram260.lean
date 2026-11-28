module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_15_gram260_run : box19941_15_gram224_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram224_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram224_right

private def box19941_15_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram224_right 0 0 3 11 (-80776313327735) false).map Grid.toRows)
private def box19941_15_gram260_left : Option (Grid 12) := box19941_15_gram260_leftRows.map Grid.ofRows
private theorem box19941_15_gram260_left_eq : splitChild? row19941Orientation.signs box19941_15_gram224_right 0 0 3 11 (-80776313327735) false = box19941_15_gram260_left := by decide +kernel

private def box19941_15_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram224_right 0 0 3 11 (-80776313327735) true).map Grid.toRows)
private def box19941_15_gram260_right : Option (Grid 12) := box19941_15_gram260_rightRows.map Grid.ofRows
private theorem box19941_15_gram260_right_eq : splitChild? row19941Orientation.signs box19941_15_gram224_right 0 0 3 11 (-80776313327735) true = box19941_15_gram260_right := by decide +kernel

private def box19941_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram260_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731))).map Grid.toRows)
private def box19941_15_gram261_run0 : Option (Grid 12) := box19941_15_gram261_run0Rows.map Grid.ofRows
private theorem box19941_15_gram261_run0_eq : (box19941_15_gram260_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731)) = box19941_15_gram261_run0 := by decide +kernel

private theorem box19941_15_gram261_run : box19941_15_gram260_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731) = box19941_15_gram261_run0 :=
  box19941_15_gram261_run0_eq

private def box19941_15_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram261_run0 0 0 4 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram261_left : Option (Grid 12) := box19941_15_gram261_leftRows.map Grid.ofRows
private theorem box19941_15_gram261_left_eq : splitChild? row19941Orientation.signs box19941_15_gram261_run0 0 0 4 11 (160479671668762) false = box19941_15_gram261_left := by decide +kernel

private def box19941_15_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram261_run0 0 0 4 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram261_right : Option (Grid 12) := box19941_15_gram261_rightRows.map Grid.ofRows
private theorem box19941_15_gram261_right_eq : splitChild? row19941Orientation.signs box19941_15_gram261_run0 0 0 4 11 (160479671668762) true = box19941_15_gram261_right := by decide +kernel

private def box19941_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram261_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_15_gram262_run0 : Option (Grid 12) := box19941_15_gram262_run0Rows.map Grid.ofRows
private theorem box19941_15_gram262_run0_eq : (box19941_15_gram261_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_15_gram262_run0 := by decide +kernel

private theorem box19941_15_gram262_run : box19941_15_gram261_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_15_gram262_run0 :=
  box19941_15_gram262_run0_eq

private def box19941_15_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram262_run0 0 0 1 11 (148274085788527) false).map Grid.toRows)
private def box19941_15_gram262_left : Option (Grid 12) := box19941_15_gram262_leftRows.map Grid.ofRows
private theorem box19941_15_gram262_left_eq : splitChild? row19941Orientation.signs box19941_15_gram262_run0 0 0 1 11 (148274085788527) false = box19941_15_gram262_left := by decide +kernel

private def box19941_15_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram262_run0 0 0 1 11 (148274085788527) true).map Grid.toRows)
private def box19941_15_gram262_right : Option (Grid 12) := box19941_15_gram262_rightRows.map Grid.ofRows
private theorem box19941_15_gram262_right_eq : splitChild? row19941Orientation.signs box19941_15_gram262_run0 0 0 1 11 (148274085788527) true = box19941_15_gram262_right := by decide +kernel

private def box19941_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram262_left.bind (run row19941Orientation.signs 32 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b6918691847192719761b741874184b0612074ba81b961b960b9b6a764a7b7a487946184a67491749074b07380739062b69187419231648061947094b974906292b186919081b671867184719371b7418741904174ba81b964a797b4b7a487946194917474ba64a797b4b7a491a4b974a974a1748471b74184b074bab251b051b741))).map Grid.toRows)
private def box19941_15_gram263_run0 : Option (Grid 12) := box19941_15_gram263_run0Rows.map Grid.ofRows
private theorem box19941_15_gram263_run0_eq : (box19941_15_gram262_left.bind (run row19941Orientation.signs 32 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b6918691847192719761b741874184b0612074ba81b961b960b9b6a764a7b7a487946184a67491749074b07380739062b69187419231648061947094b974906292b186919081b671867184719371b7418741904174ba81b964a797b4b7a487946194917474ba64a797b4b7a491a4b974a974a1748471b74184b074bab251b051b741)) = box19941_15_gram263_run0 := by decide +kernel

private def box19941_15_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram263_run0.bind (run row19941Orientation.signs 32 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b6918691847192719761b741874184b0612074ba81b961b960b9b6a764a7b7a487946184a67491749074b07380739062b69187419231648061947094b974906292b1))).map Grid.toRows)
private def box19941_15_gram263_run32 : Option (Grid 12) := box19941_15_gram263_run32Rows.map Grid.ofRows
private theorem box19941_15_gram263_run32_eq : (box19941_15_gram263_run0.bind (run row19941Orientation.signs 32 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b6918691847192719761b741874184b0612074ba81b961b960b9b6a764a7b7a487946184a67491749074b07380739062b69187419231648061947094b974906292b1)) = box19941_15_gram263_run32 := by decide +kernel

private def box19941_15_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram263_run32.bind (run row19941Orientation.signs 24 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b691))).map Grid.toRows)
private def box19941_15_gram263_run64 : Option (Grid 12) := box19941_15_gram263_run64Rows.map Grid.ofRows
private theorem box19941_15_gram263_run64_eq : (box19941_15_gram263_run32.bind (run row19941Orientation.signs 24 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b691)) = box19941_15_gram263_run64 := by decide +kernel

private theorem box19941_15_gram263_run : box19941_15_gram262_left.bind (run row19941Orientation.signs 88 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b6918691847192719761b741874184b0612074ba81b961b960b9b6a764a7b7a487946184a67491749074b07380739062b69187419231648061947094b974906292b186919081b671867184719371b7418741904174ba81b964a797b4b7a487946194917474ba64a797b4b7a491a4b974a974a1748471b74184b074bab251b051b741) = box19941_15_gram263_run64 :=
  run_from_eq row19941Orientation.signs 32 56 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b6918691847192719761b741874184b0612074ba81b961b960b9b6a764a7b7a487946184a67491749074b07380739062b69187419231648061947094b974906292b186919081b671867184719371b7418741904174ba81b964a797b4b7a487946194917474ba64a797b4b7a491a4b974a974a1748471b74184b074bab251b051b741 box19941_15_gram263_run0_eq (run_from_eq row19941Orientation.signs 32 24 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b6918691847192719761b741874184b0612074ba81b961b960b9b6a764a7b7a487946184a67491749074b07380739062b69187419231648061947094b974906292b1 box19941_15_gram263_run32_eq (box19941_15_gram263_run64_eq))

def box19941_15_gram263 : Tree 12 := .close 88 0xb1626152b63265326391b291b261b251213061209310321061b960b9b6a72196b7a46184917481749074906264b1b6918691847192719761b741874184b0612074ba81b961b960b9b6a764a7b7a487946184a67491749074b07380739062b69187419231648061947094b974906292b186919081b671867184719371b7418741904174ba81b964a797b4b7a487946194917474ba64a797b4b7a491a4b974a974a1748471b74184b074bab251b051b741
private theorem box19941_15_gram263_checked : box19941_15_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram262_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram263_run (by decide +kernel)

private def box19941_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram262_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram264_run0 : Option (Grid 12) := box19941_15_gram264_run0Rows.map Grid.ofRows
private theorem box19941_15_gram264_run0_eq : (box19941_15_gram262_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram264_run0 := by decide +kernel

private theorem box19941_15_gram264_run : box19941_15_gram262_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram264_run0 :=
  box19941_15_gram264_run0_eq

def box19941_15_gram264 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram264_checked : box19941_15_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram262_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram264_run (by decide +kernel)

def box19941_15_gram262 : Tree 12 := .split 1 0x74ba 1 11 (148274085788527) box19941_15_gram263 box19941_15_gram264
private theorem box19941_15_gram262_checked : box19941_15_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram261_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram262_run box19941_15_gram262_left_eq box19941_15_gram262_right_eq box19941_15_gram263_checked box19941_15_gram264_checked

private def box19941_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram261_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0))).map Grid.toRows)
private def box19941_15_gram265_run0 : Option (Grid 12) := box19941_15_gram265_run0Rows.map Grid.ofRows
private theorem box19941_15_gram265_run0_eq : (box19941_15_gram261_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0)) = box19941_15_gram265_run0 := by decide +kernel

private theorem box19941_15_gram265_run : box19941_15_gram261_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0) = box19941_15_gram265_run0 :=
  box19941_15_gram265_run0_eq

def box19941_15_gram265 : Tree 12 := .close 9 0xb7a4b783874174ba74b9b7a4b783874184b0
private theorem box19941_15_gram265_checked : box19941_15_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram261_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram265_run (by decide +kernel)

def box19941_15_gram261 : Tree 12 := .split 5 0xb05174ba81b3b153b731 4 11 (160479671668762) box19941_15_gram262 box19941_15_gram265
private theorem box19941_15_gram261_checked : box19941_15_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram260_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram261_run box19941_15_gram261_left_eq box19941_15_gram261_right_eq box19941_15_gram262_checked box19941_15_gram265_checked

private def box19941_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram260_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_15_gram266_run0 : Option (Grid 12) := box19941_15_gram266_run0Rows.map Grid.ofRows
private theorem box19941_15_gram266_run0_eq : (box19941_15_gram260_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_15_gram266_run0 := by decide +kernel

private theorem box19941_15_gram266_run : box19941_15_gram260_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_15_gram266_run0 :=
  box19941_15_gram266_run0_eq

private def box19941_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram266_run0 0 0 1 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram266_left : Option (Grid 12) := box19941_15_gram266_leftRows.map Grid.ofRows
private theorem box19941_15_gram266_left_eq : splitChild? row19941Orientation.signs box19941_15_gram266_run0 0 0 1 11 (160479671668762) false = box19941_15_gram266_left := by decide +kernel

private def box19941_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram266_run0 0 0 1 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram266_right : Option (Grid 12) := box19941_15_gram266_rightRows.map Grid.ofRows
private theorem box19941_15_gram266_right_eq : splitChild? row19941Orientation.signs box19941_15_gram266_run0 0 0 1 11 (160479671668762) true = box19941_15_gram266_right := by decide +kernel

private def box19941_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram266_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_15_gram267_run0 : Option (Grid 12) := box19941_15_gram267_run0Rows.map Grid.ofRows
private theorem box19941_15_gram267_run0_eq : (box19941_15_gram266_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_15_gram267_run0 := by decide +kernel

private theorem box19941_15_gram267_run : box19941_15_gram266_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_15_gram267_run0 :=
  box19941_15_gram267_run0_eq

private def box19941_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram267_run0 0 0 4 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram267_left : Option (Grid 12) := box19941_15_gram267_leftRows.map Grid.ofRows
private theorem box19941_15_gram267_left_eq : splitChild? row19941Orientation.signs box19941_15_gram267_run0 0 0 4 11 (160479671668762) false = box19941_15_gram267_left := by decide +kernel

private def box19941_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram267_run0 0 0 4 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram267_right : Option (Grid 12) := box19941_15_gram267_rightRows.map Grid.ofRows
private theorem box19941_15_gram267_right_eq : splitChild? row19941Orientation.signs box19941_15_gram267_run0 0 0 4 11 (160479671668762) true = box19941_15_gram267_right := by decide +kernel

private theorem box19941_15_gram268_run : box19941_15_gram267_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram267_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram267_left

private def box19941_15_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram267_left 0 0 3 11 (-51232444410428) false).map Grid.toRows)
private def box19941_15_gram268_left : Option (Grid 12) := box19941_15_gram268_leftRows.map Grid.ofRows
private theorem box19941_15_gram268_left_eq : splitChild? row19941Orientation.signs box19941_15_gram267_left 0 0 3 11 (-51232444410428) false = box19941_15_gram268_left := by decide +kernel

private def box19941_15_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram267_left 0 0 3 11 (-51232444410428) true).map Grid.toRows)
private def box19941_15_gram268_right : Option (Grid 12) := box19941_15_gram268_rightRows.map Grid.ofRows
private theorem box19941_15_gram268_right_eq : splitChild? row19941Orientation.signs box19941_15_gram267_left 0 0 3 11 (-51232444410428) true = box19941_15_gram268_right := by decide +kernel

private def box19941_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram268_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253))).map Grid.toRows)
private def box19941_15_gram269_run0 : Option (Grid 12) := box19941_15_gram269_run0Rows.map Grid.ofRows
private theorem box19941_15_gram269_run0_eq : (box19941_15_gram268_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253)) = box19941_15_gram269_run0 := by decide +kernel

private theorem box19941_15_gram269_run : box19941_15_gram268_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253) = box19941_15_gram269_run0 :=
  box19941_15_gram269_run0_eq

private def box19941_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram269_run0 0 0 1 11 (137347822306155) false).map Grid.toRows)
private def box19941_15_gram269_left : Option (Grid 12) := box19941_15_gram269_leftRows.map Grid.ofRows
private theorem box19941_15_gram269_left_eq : splitChild? row19941Orientation.signs box19941_15_gram269_run0 0 0 1 11 (137347822306155) false = box19941_15_gram269_left := by decide +kernel

private def box19941_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram269_run0 0 0 1 11 (137347822306155) true).map Grid.toRows)
private def box19941_15_gram269_right : Option (Grid 12) := box19941_15_gram269_rightRows.map Grid.ofRows
private theorem box19941_15_gram269_right_eq : splitChild? row19941Orientation.signs box19941_15_gram269_run0 0 0 1 11 (137347822306155) true = box19941_15_gram269_right := by decide +kernel

private def box19941_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram269_left.bind (run row19941Orientation.signs 32 0xb6326391b29121306120321021b993b86198b6a786a7b7a487948194b974a6749174a8b387b392b39783b253605260328471b74150212130321074ba93b8a3b721b5b97487b3b253b7412130321074bab74184b081b02130321074ba21b5b051b721))).map Grid.toRows)
private def box19941_15_gram270_run0 : Option (Grid 12) := box19941_15_gram270_run0Rows.map Grid.ofRows
private theorem box19941_15_gram270_run0_eq : (box19941_15_gram269_left.bind (run row19941Orientation.signs 32 0xb6326391b29121306120321021b993b86198b6a786a7b7a487948194b974a6749174a8b387b392b39783b253605260328471b74150212130321074ba93b8a3b721b5b97487b3b253b7412130321074bab74184b081b02130321074ba21b5b051b721)) = box19941_15_gram270_run0 := by decide +kernel

private def box19941_15_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram270_run0.bind (run row19941Orientation.signs 17 0xb6326391b29121306120321021b993b86198b6a786a7b7a487948194b974a6749174))).map Grid.toRows)
private def box19941_15_gram270_run32 : Option (Grid 12) := box19941_15_gram270_run32Rows.map Grid.ofRows
private theorem box19941_15_gram270_run32_eq : (box19941_15_gram270_run0.bind (run row19941Orientation.signs 17 0xb6326391b29121306120321021b993b86198b6a786a7b7a487948194b974a6749174)) = box19941_15_gram270_run32 := by decide +kernel

private theorem box19941_15_gram270_run : box19941_15_gram269_left.bind (run row19941Orientation.signs 49 0xb6326391b29121306120321021b993b86198b6a786a7b7a487948194b974a6749174a8b387b392b39783b253605260328471b74150212130321074ba93b8a3b721b5b97487b3b253b7412130321074bab74184b081b02130321074ba21b5b051b721) = box19941_15_gram270_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb6326391b29121306120321021b993b86198b6a786a7b7a487948194b974a6749174a8b387b392b39783b253605260328471b74150212130321074ba93b8a3b721b5b97487b3b253b7412130321074bab74184b081b02130321074ba21b5b051b721 box19941_15_gram270_run0_eq (box19941_15_gram270_run32_eq)

def box19941_15_gram270 : Tree 12 := .close 49 0xb6326391b29121306120321021b993b86198b6a786a7b7a487948194b974a6749174a8b387b392b39783b253605260328471b74150212130321074ba93b8a3b721b5b97487b3b253b7412130321074bab74184b081b02130321074ba21b5b051b721
private theorem box19941_15_gram270_checked : box19941_15_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram269_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram270_run (by decide +kernel)

private def box19941_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram269_right.bind (run row19941Orientation.signs 32 0x72a67296a276a675a6b3a5b3a2b392b3b6327532653263917291b67193719271973193b8a3b7b6a76194b974a67491749783b741874184b0648074ba93b864a7b97486718471b7418741403184b074baa5b1b08184714351b74174baa1b481b354b1b051b731))).map Grid.toRows)
private def box19941_15_gram271_run0 : Option (Grid 12) := box19941_15_gram271_run0Rows.map Grid.ofRows
private theorem box19941_15_gram271_run0_eq : (box19941_15_gram269_right.bind (run row19941Orientation.signs 32 0x72a67296a276a675a6b3a5b3a2b392b3b6327532653263917291b67193719271973193b8a3b7b6a76194b974a67491749783b741874184b0648074ba93b864a7b97486718471b7418741403184b074baa5b1b08184714351b74174baa1b481b354b1b051b731)) = box19941_15_gram271_run0 := by decide +kernel

private def box19941_15_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram271_run0.bind (run row19941Orientation.signs 19 0x72a67296a276a675a6b3a5b3a2b392b3b6327532653263917291b67193719271973193b8a3b7))).map Grid.toRows)
private def box19941_15_gram271_run32 : Option (Grid 12) := box19941_15_gram271_run32Rows.map Grid.ofRows
private theorem box19941_15_gram271_run32_eq : (box19941_15_gram271_run0.bind (run row19941Orientation.signs 19 0x72a67296a276a675a6b3a5b3a2b392b3b6327532653263917291b67193719271973193b8a3b7)) = box19941_15_gram271_run32 := by decide +kernel

private theorem box19941_15_gram271_run : box19941_15_gram269_right.bind (run row19941Orientation.signs 51 0x72a67296a276a675a6b3a5b3a2b392b3b6327532653263917291b67193719271973193b8a3b7b6a76194b974a67491749783b741874184b0648074ba93b864a7b97486718471b7418741403184b074baa5b1b08184714351b74174baa1b481b354b1b051b731) = box19941_15_gram271_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x72a67296a276a675a6b3a5b3a2b392b3b6327532653263917291b67193719271973193b8a3b7b6a76194b974a67491749783b741874184b0648074ba93b864a7b97486718471b7418741403184b074baa5b1b08184714351b74174baa1b481b354b1b051b731 box19941_15_gram271_run0_eq (box19941_15_gram271_run32_eq)

def box19941_15_gram271 : Tree 12 := .close 51 0x72a67296a276a675a6b3a5b3a2b392b3b6327532653263917291b67193719271973193b8a3b7b6a76194b974a67491749783b741874184b0648074ba93b864a7b97486718471b7418741403184b074baa5b1b08184714351b74174baa1b481b354b1b051b731
private theorem box19941_15_gram271_checked : box19941_15_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram269_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram271_run (by decide +kernel)

def box19941_15_gram269 : Tree 12 := .split 3 0x43baa2b5b253 1 11 (137347822306155) box19941_15_gram270 box19941_15_gram271
private theorem box19941_15_gram269_checked : box19941_15_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram269_run box19941_15_gram269_left_eq box19941_15_gram269_right_eq box19941_15_gram270_checked box19941_15_gram271_checked

private def box19941_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram268_right.bind (run row19941Orientation.signs 14 0x861086b360b3615363b260b25362b652653232b081b3b683b083b253))).map Grid.toRows)
private def box19941_15_gram272_run0 : Option (Grid 12) := box19941_15_gram272_run0Rows.map Grid.ofRows
private theorem box19941_15_gram272_run0_eq : (box19941_15_gram268_right.bind (run row19941Orientation.signs 14 0x861086b360b3615363b260b25362b652653232b081b3b683b083b253)) = box19941_15_gram272_run0 := by decide +kernel

private theorem box19941_15_gram272_run : box19941_15_gram268_right.bind (run row19941Orientation.signs 14 0x861086b360b3615363b260b25362b652653232b081b3b683b083b253) = box19941_15_gram272_run0 :=
  box19941_15_gram272_run0_eq

def box19941_15_gram272 : Tree 12 := .close 14 0x861086b360b3615363b260b25362b652653232b081b3b683b083b253
private theorem box19941_15_gram272_checked : box19941_15_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram268_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram272_run (by decide +kernel)

def box19941_15_gram268 : Tree 12 := .split 0 0x0 3 11 (-51232444410428) box19941_15_gram269 box19941_15_gram272
private theorem box19941_15_gram268_checked : box19941_15_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram267_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram268_run box19941_15_gram268_left_eq box19941_15_gram268_right_eq box19941_15_gram269_checked box19941_15_gram272_checked

private def box19941_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram267_right.bind (run row19941Orientation.signs 3 0x93b8b9a484b0))).map Grid.toRows)
private def box19941_15_gram273_run0 : Option (Grid 12) := box19941_15_gram273_run0Rows.map Grid.ofRows
private theorem box19941_15_gram273_run0_eq : (box19941_15_gram267_right.bind (run row19941Orientation.signs 3 0x93b8b9a484b0)) = box19941_15_gram273_run0 := by decide +kernel

private theorem box19941_15_gram273_run : box19941_15_gram267_right.bind (run row19941Orientation.signs 3 0x93b8b9a484b0) = box19941_15_gram273_run0 :=
  box19941_15_gram273_run0_eq

private def box19941_15_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram273_run0 0 0 3 11 (-51232444410428) false).map Grid.toRows)
private def box19941_15_gram273_left : Option (Grid 12) := box19941_15_gram273_leftRows.map Grid.ofRows
private theorem box19941_15_gram273_left_eq : splitChild? row19941Orientation.signs box19941_15_gram273_run0 0 0 3 11 (-51232444410428) false = box19941_15_gram273_left := by decide +kernel

private def box19941_15_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram273_run0 0 0 3 11 (-51232444410428) true).map Grid.toRows)
private def box19941_15_gram273_right : Option (Grid 12) := box19941_15_gram273_rightRows.map Grid.ofRows
private theorem box19941_15_gram273_right_eq : splitChild? row19941Orientation.signs box19941_15_gram273_run0 0 0 3 11 (-51232444410428) true = box19941_15_gram273_right := by decide +kernel

private def box19941_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram273_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_15_gram274_run0 : Option (Grid 12) := box19941_15_gram274_run0Rows.map Grid.ofRows
private theorem box19941_15_gram274_run0_eq : (box19941_15_gram273_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_15_gram274_run0 := by decide +kernel

private theorem box19941_15_gram274_run : box19941_15_gram273_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_15_gram274_run0 :=
  box19941_15_gram274_run0_eq

private def box19941_15_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram274_run0 0 0 1 11 (137347822306155) false).map Grid.toRows)
private def box19941_15_gram274_left : Option (Grid 12) := box19941_15_gram274_leftRows.map Grid.ofRows
private theorem box19941_15_gram274_left_eq : splitChild? row19941Orientation.signs box19941_15_gram274_run0 0 0 1 11 (137347822306155) false = box19941_15_gram274_left := by decide +kernel

private def box19941_15_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram274_run0 0 0 1 11 (137347822306155) true).map Grid.toRows)
private def box19941_15_gram274_right : Option (Grid 12) := box19941_15_gram274_rightRows.map Grid.ofRows
private theorem box19941_15_gram274_right_eq : splitChild? row19941Orientation.signs box19941_15_gram274_run0 0 0 1 11 (137347822306155) true = box19941_15_gram274_right := by decide +kernel

private def box19941_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram274_left.bind (run row19941Orientation.signs 14 0xb0848471874174bab7a48794b74174bab74184b081b074bab051b721))).map Grid.toRows)
private def box19941_15_gram275_run0 : Option (Grid 12) := box19941_15_gram275_run0Rows.map Grid.ofRows
private theorem box19941_15_gram275_run0_eq : (box19941_15_gram274_left.bind (run row19941Orientation.signs 14 0xb0848471874174bab7a48794b74174bab74184b081b074bab051b721)) = box19941_15_gram275_run0 := by decide +kernel

private theorem box19941_15_gram275_run : box19941_15_gram274_left.bind (run row19941Orientation.signs 14 0xb0848471874174bab7a48794b74174bab74184b081b074bab051b721) = box19941_15_gram275_run0 :=
  box19941_15_gram275_run0_eq

def box19941_15_gram275 : Tree 12 := .close 14 0xb0848471874174bab7a48794b74174bab74184b081b074bab051b721
private theorem box19941_15_gram275_checked : box19941_15_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram274_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram275_run (by decide +kernel)

private def box19941_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram274_right.bind (run row19941Orientation.signs 21 0x874184b074bab7a4879481949174978374814081b741874184b0b48074ba81b3b0814081b051b73181b0))).map Grid.toRows)
private def box19941_15_gram276_run0 : Option (Grid 12) := box19941_15_gram276_run0Rows.map Grid.ofRows
private theorem box19941_15_gram276_run0_eq : (box19941_15_gram274_right.bind (run row19941Orientation.signs 21 0x874184b074bab7a4879481949174978374814081b741874184b0b48074ba81b3b0814081b051b73181b0)) = box19941_15_gram276_run0 := by decide +kernel

private theorem box19941_15_gram276_run : box19941_15_gram274_right.bind (run row19941Orientation.signs 21 0x874184b074bab7a4879481949174978374814081b741874184b0b48074ba81b3b0814081b051b73181b0) = box19941_15_gram276_run0 :=
  box19941_15_gram276_run0_eq

def box19941_15_gram276 : Tree 12 := .close 21 0x874184b074bab7a4879481949174978374814081b741874184b0b48074ba81b3b0814081b051b73181b0
private theorem box19941_15_gram276_checked : box19941_15_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram274_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram276_run (by decide +kernel)

def box19941_15_gram274 : Tree 12 := .split 1 0xb253 1 11 (137347822306155) box19941_15_gram275 box19941_15_gram276
private theorem box19941_15_gram274_checked : box19941_15_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram273_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram274_run box19941_15_gram274_left_eq box19941_15_gram274_right_eq box19941_15_gram275_checked box19941_15_gram276_checked

private def box19941_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram273_right.bind (run row19941Orientation.signs 8 0x906363b2b652653263b993b8b683b253))).map Grid.toRows)
private def box19941_15_gram277_run0 : Option (Grid 12) := box19941_15_gram277_run0Rows.map Grid.ofRows
private theorem box19941_15_gram277_run0_eq : (box19941_15_gram273_right.bind (run row19941Orientation.signs 8 0x906363b2b652653263b993b8b683b253)) = box19941_15_gram277_run0 := by decide +kernel

private theorem box19941_15_gram277_run : box19941_15_gram273_right.bind (run row19941Orientation.signs 8 0x906363b2b652653263b993b8b683b253) = box19941_15_gram277_run0 :=
  box19941_15_gram277_run0_eq

def box19941_15_gram277 : Tree 12 := .close 8 0x906363b2b652653263b993b8b683b253
private theorem box19941_15_gram277_checked : box19941_15_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram273_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram277_run (by decide +kernel)

def box19941_15_gram273 : Tree 12 := .split 3 0x93b8b9a484b0 3 11 (-51232444410428) box19941_15_gram274 box19941_15_gram277
private theorem box19941_15_gram273_checked : box19941_15_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram267_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram273_run box19941_15_gram273_left_eq box19941_15_gram273_right_eq box19941_15_gram274_checked box19941_15_gram277_checked

def box19941_15_gram267 : Tree 12 := .split 1 0xb051 4 11 (160479671668762) box19941_15_gram268 box19941_15_gram273
private theorem box19941_15_gram267_checked : box19941_15_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram266_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram267_run box19941_15_gram267_left_eq box19941_15_gram267_right_eq box19941_15_gram268_checked box19941_15_gram273_checked

private theorem box19941_15_gram278_run : box19941_15_gram266_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram266_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram266_right

private def box19941_15_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram266_right 0 0 4 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram278_left : Option (Grid 12) := box19941_15_gram278_leftRows.map Grid.ofRows
private theorem box19941_15_gram278_left_eq : splitChild? row19941Orientation.signs box19941_15_gram266_right 0 0 4 11 (160479671668762) false = box19941_15_gram278_left := by decide +kernel

private def box19941_15_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram266_right 0 0 4 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram278_right : Option (Grid 12) := box19941_15_gram278_rightRows.map Grid.ofRows
private theorem box19941_15_gram278_right_eq : splitChild? row19941Orientation.signs box19941_15_gram266_right 0 0 4 11 (160479671668762) true = box19941_15_gram278_right := by decide +kernel

private def box19941_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram278_left.bind (run row19941Orientation.signs 8 0x708181b3b253b341435143baa5b454b1))).map Grid.toRows)
private def box19941_15_gram279_run0 : Option (Grid 12) := box19941_15_gram279_run0Rows.map Grid.ofRows
private theorem box19941_15_gram279_run0_eq : (box19941_15_gram278_left.bind (run row19941Orientation.signs 8 0x708181b3b253b341435143baa5b454b1)) = box19941_15_gram279_run0 := by decide +kernel

private theorem box19941_15_gram279_run : box19941_15_gram278_left.bind (run row19941Orientation.signs 8 0x708181b3b253b341435143baa5b454b1) = box19941_15_gram279_run0 :=
  box19941_15_gram279_run0_eq

private def box19941_15_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram279_run0 0 0 1 11 (183611521031369) false).map Grid.toRows)
private def box19941_15_gram279_left : Option (Grid 12) := box19941_15_gram279_leftRows.map Grid.ofRows
private theorem box19941_15_gram279_left_eq : splitChild? row19941Orientation.signs box19941_15_gram279_run0 0 0 1 11 (183611521031369) false = box19941_15_gram279_left := by decide +kernel

private def box19941_15_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram279_run0 0 0 1 11 (183611521031369) true).map Grid.toRows)
private def box19941_15_gram279_right : Option (Grid 12) := box19941_15_gram279_rightRows.map Grid.ofRows
private theorem box19941_15_gram279_right_eq : splitChild? row19941Orientation.signs box19941_15_gram279_run0 0 0 1 11 (183611521031369) true = box19941_15_gram279_right := by decide +kernel

private def box19941_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram279_left.bind (run row19941Orientation.signs 23 0x63ba63b8b386a354a5b3b683a653b63265326381b671435132b081b0b7306120a354605254b180b150b1b081b051))).map Grid.toRows)
private def box19941_15_gram280_run0 : Option (Grid 12) := box19941_15_gram280_run0Rows.map Grid.ofRows
private theorem box19941_15_gram280_run0_eq : (box19941_15_gram279_left.bind (run row19941Orientation.signs 23 0x63ba63b8b386a354a5b3b683a653b63265326381b671435132b081b0b7306120a354605254b180b150b1b081b051)) = box19941_15_gram280_run0 := by decide +kernel

private theorem box19941_15_gram280_run : box19941_15_gram279_left.bind (run row19941Orientation.signs 23 0x63ba63b8b386a354a5b3b683a653b63265326381b671435132b081b0b7306120a354605254b180b150b1b081b051) = box19941_15_gram280_run0 :=
  box19941_15_gram280_run0_eq

def box19941_15_gram280 : Tree 12 := .close 23 0x63ba63b8b386a354a5b3b683a653b63265326381b671435132b081b0b7306120a354605254b180b150b1b081b051
private theorem box19941_15_gram280_checked : box19941_15_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram279_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram280_run (by decide +kernel)

private def box19941_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram279_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram281_run0 : Option (Grid 12) := box19941_15_gram281_run0Rows.map Grid.ofRows
private theorem box19941_15_gram281_run0_eq : (box19941_15_gram279_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram281_run0 := by decide +kernel

private theorem box19941_15_gram281_run : box19941_15_gram279_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram281_run0 :=
  box19941_15_gram281_run0_eq

def box19941_15_gram281 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram281_checked : box19941_15_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram279_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram281_run (by decide +kernel)

def box19941_15_gram279 : Tree 12 := .split 8 0x708181b3b253b341435143baa5b454b1 1 11 (183611521031369) box19941_15_gram280 box19941_15_gram281
private theorem box19941_15_gram279_checked : box19941_15_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram278_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram279_run box19941_15_gram279_left_eq box19941_15_gram279_right_eq box19941_15_gram280_checked box19941_15_gram281_checked

private def box19941_15_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram278_right.bind (run row19941Orientation.signs 1 0x41b8))).map Grid.toRows)
private def box19941_15_gram282_run0 : Option (Grid 12) := box19941_15_gram282_run0Rows.map Grid.ofRows
private theorem box19941_15_gram282_run0_eq : (box19941_15_gram278_right.bind (run row19941Orientation.signs 1 0x41b8)) = box19941_15_gram282_run0 := by decide +kernel

private theorem box19941_15_gram282_run : box19941_15_gram278_right.bind (run row19941Orientation.signs 1 0x41b8) = box19941_15_gram282_run0 :=
  box19941_15_gram282_run0_eq

def box19941_15_gram282 : Tree 12 := .close 1 0x41b8
private theorem box19941_15_gram282_checked : box19941_15_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram278_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram282_run (by decide +kernel)

def box19941_15_gram278 : Tree 12 := .split 0 0x0 4 11 (160479671668762) box19941_15_gram279 box19941_15_gram282
private theorem box19941_15_gram278_checked : box19941_15_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram266_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram278_run box19941_15_gram278_left_eq box19941_15_gram278_right_eq box19941_15_gram279_checked box19941_15_gram282_checked

def box19941_15_gram266 : Tree 12 := .split 1 0xb083 1 11 (160479671668762) box19941_15_gram267 box19941_15_gram278
private theorem box19941_15_gram266_checked : box19941_15_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram260_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram266_run box19941_15_gram266_left_eq box19941_15_gram266_right_eq box19941_15_gram267_checked box19941_15_gram278_checked

def box19941_15_gram260 : Tree 12 := .split 0 0x0 3 11 (-80776313327735) box19941_15_gram261 box19941_15_gram266
theorem box19941_15_gram260_checked : box19941_15_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram260_run box19941_15_gram260_left_eq box19941_15_gram260_right_eq box19941_15_gram261_checked box19941_15_gram266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
