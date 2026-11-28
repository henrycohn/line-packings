module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.Bounds

/-! # Gram checks for row 21110 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram18_left.bind (run row21110Orientation.signs 7 0x5321541092532153532150213210))).map Grid.toRows)
private def box21110_6_gram19_run0 : Option (Grid 12) := box21110_6_gram19_run0Rows.map Grid.ofRows
private theorem box21110_6_gram19_run0_eq : (box21110_6_gram18_left.bind (run row21110Orientation.signs 7 0x5321541092532153532150213210)) = box21110_6_gram19_run0 := by decide +kernel

private theorem box21110_6_gram19_run : box21110_6_gram18_left.bind (run row21110Orientation.signs 7 0x5321541092532153532150213210) = box21110_6_gram19_run0 :=
  box21110_6_gram19_run0_eq

private def box21110_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram19_run0 0 0 0 7 (186437713389444) false).map Grid.toRows)
private def box21110_6_gram19_left : Option (Grid 12) := box21110_6_gram19_leftRows.map Grid.ofRows
private theorem box21110_6_gram19_left_eq : splitChild? row21110Orientation.signs box21110_6_gram19_run0 0 0 0 7 (186437713389444) false = box21110_6_gram19_left := by decide +kernel

private def box21110_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram19_run0 0 0 0 7 (186437713389444) true).map Grid.toRows)
private def box21110_6_gram19_right : Option (Grid 12) := box21110_6_gram19_rightRows.map Grid.ofRows
private theorem box21110_6_gram19_right_eq : splitChild? row21110Orientation.signs box21110_6_gram19_run0 0 0 0 7 (186437713389444) true = box21110_6_gram19_right := by decide +kernel

private def box21110_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram19_left.bind (run row21110Orientation.signs 9 0x605261406543634060526543634060526543))).map Grid.toRows)
private def box21110_6_gram20_run0 : Option (Grid 12) := box21110_6_gram20_run0Rows.map Grid.ofRows
private theorem box21110_6_gram20_run0_eq : (box21110_6_gram19_left.bind (run row21110Orientation.signs 9 0x605261406543634060526543634060526543)) = box21110_6_gram20_run0 := by decide +kernel

private theorem box21110_6_gram20_run : box21110_6_gram19_left.bind (run row21110Orientation.signs 9 0x605261406543634060526543634060526543) = box21110_6_gram20_run0 :=
  box21110_6_gram20_run0_eq

private def box21110_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram20_run0 0 0 1 2 (65753803333615) false).map Grid.toRows)
private def box21110_6_gram20_left : Option (Grid 12) := box21110_6_gram20_leftRows.map Grid.ofRows
private theorem box21110_6_gram20_left_eq : splitChild? row21110Orientation.signs box21110_6_gram20_run0 0 0 1 2 (65753803333615) false = box21110_6_gram20_left := by decide +kernel

private def box21110_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram20_run0 0 0 1 2 (65753803333615) true).map Grid.toRows)
private def box21110_6_gram20_right : Option (Grid 12) := box21110_6_gram20_rightRows.map Grid.ofRows
private theorem box21110_6_gram20_right_eq : splitChild? row21110Orientation.signs box21110_6_gram20_run0 0 0 1 2 (65753803333615) true = box21110_6_gram20_right := by decide +kernel

private def box21110_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram20_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_6_gram21_run0 : Option (Grid 12) := box21110_6_gram21_run0Rows.map Grid.ofRows
private theorem box21110_6_gram21_run0_eq : (box21110_6_gram20_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_6_gram21_run0 := by decide +kernel

private theorem box21110_6_gram21_run : box21110_6_gram20_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_6_gram21_run0 :=
  box21110_6_gram21_run0_eq

def box21110_6_gram21 : Tree 12 := .close 2 0x31203251
private theorem box21110_6_gram21_checked : box21110_6_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram21_run (by decide +kernel)

private def box21110_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram20_right.bind (run row21110Orientation.signs 27 0x6052904191766543a05176219640634061409076a1546052a45196405410908765439832803282717621532150219240712042103210))).map Grid.toRows)
private def box21110_6_gram22_run0 : Option (Grid 12) := box21110_6_gram22_run0Rows.map Grid.ofRows
private theorem box21110_6_gram22_run0_eq : (box21110_6_gram20_right.bind (run row21110Orientation.signs 27 0x6052904191766543a05176219640634061409076a1546052a45196405410908765439832803282717621532150219240712042103210)) = box21110_6_gram22_run0 := by decide +kernel

private theorem box21110_6_gram22_run : box21110_6_gram20_right.bind (run row21110Orientation.signs 27 0x6052904191766543a05176219640634061409076a1546052a45196405410908765439832803282717621532150219240712042103210) = box21110_6_gram22_run0 :=
  box21110_6_gram22_run0_eq

private def box21110_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram22_run0 0 0 0 7 (176469602840645) false).map Grid.toRows)
private def box21110_6_gram22_left : Option (Grid 12) := box21110_6_gram22_leftRows.map Grid.ofRows
private theorem box21110_6_gram22_left_eq : splitChild? row21110Orientation.signs box21110_6_gram22_run0 0 0 0 7 (176469602840645) false = box21110_6_gram22_left := by decide +kernel

private def box21110_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram22_run0 0 0 0 7 (176469602840645) true).map Grid.toRows)
private def box21110_6_gram22_right : Option (Grid 12) := box21110_6_gram22_rightRows.map Grid.ofRows
private theorem box21110_6_gram22_right_eq : splitChild? row21110Orientation.signs box21110_6_gram22_run0 0 0 0 7 (176469602840645) true = box21110_6_gram22_right := by decide +kernel

private def box21110_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram22_left.bind (run row21110Orientation.signs 8 0x96409076964090769640907684538532))).map Grid.toRows)
private def box21110_6_gram23_run0 : Option (Grid 12) := box21110_6_gram23_run0Rows.map Grid.ofRows
private theorem box21110_6_gram23_run0_eq : (box21110_6_gram22_left.bind (run row21110Orientation.signs 8 0x96409076964090769640907684538532)) = box21110_6_gram23_run0 := by decide +kernel

private theorem box21110_6_gram23_run : box21110_6_gram22_left.bind (run row21110Orientation.signs 8 0x96409076964090769640907684538532) = box21110_6_gram23_run0 :=
  box21110_6_gram23_run0_eq

private def box21110_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram23_run0 0 0 1 2 (73474686721568) false).map Grid.toRows)
private def box21110_6_gram23_left : Option (Grid 12) := box21110_6_gram23_leftRows.map Grid.ofRows
private theorem box21110_6_gram23_left_eq : splitChild? row21110Orientation.signs box21110_6_gram23_run0 0 0 1 2 (73474686721568) false = box21110_6_gram23_left := by decide +kernel

private def box21110_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram23_run0 0 0 1 2 (73474686721568) true).map Grid.toRows)
private def box21110_6_gram23_right : Option (Grid 12) := box21110_6_gram23_rightRows.map Grid.ofRows
private theorem box21110_6_gram23_right_eq : splitChild? row21110Orientation.signs box21110_6_gram23_run0 0 0 1 2 (73474686721568) true = box21110_6_gram23_right := by decide +kernel

private def box21110_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram23_left.bind (run row21110Orientation.signs 21 0x84b6b4a5b584a490b4869076a054845385328671a49096409076a05481328271a4515431762153217120))).map Grid.toRows)
private def box21110_6_gram24_run0 : Option (Grid 12) := box21110_6_gram24_run0Rows.map Grid.ofRows
private theorem box21110_6_gram24_run0_eq : (box21110_6_gram23_left.bind (run row21110Orientation.signs 21 0x84b6b4a5b584a490b4869076a054845385328671a49096409076a05481328271a4515431762153217120)) = box21110_6_gram24_run0 := by decide +kernel

private theorem box21110_6_gram24_run : box21110_6_gram23_left.bind (run row21110Orientation.signs 21 0x84b6b4a5b584a490b4869076a054845385328671a49096409076a05481328271a4515431762153217120) = box21110_6_gram24_run0 :=
  box21110_6_gram24_run0_eq

def box21110_6_gram24 : Tree 12 := .close 21 0x84b6b4a5b584a490b4869076a054845385328671a49096409076a05481328271a4515431762153217120
private theorem box21110_6_gram24_checked : box21110_6_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram24_run (by decide +kernel)

private def box21110_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram23_right.bind (run row21110Orientation.signs 31 0x86baa6b8a8b6a854853284328671a690a49096409076a054813282717621a49096406140541090766052654281328271a051423176215021712042103210))).map Grid.toRows)
private def box21110_6_gram25_run0 : Option (Grid 12) := box21110_6_gram25_run0Rows.map Grid.ofRows
private theorem box21110_6_gram25_run0_eq : (box21110_6_gram23_right.bind (run row21110Orientation.signs 31 0x86baa6b8a8b6a854853284328671a690a49096409076a054813282717621a49096406140541090766052654281328271a051423176215021712042103210)) = box21110_6_gram25_run0 := by decide +kernel

private theorem box21110_6_gram25_run : box21110_6_gram23_right.bind (run row21110Orientation.signs 31 0x86baa6b8a8b6a854853284328671a690a49096409076a054813282717621a49096406140541090766052654281328271a051423176215021712042103210) = box21110_6_gram25_run0 :=
  box21110_6_gram25_run0_eq

def box21110_6_gram25 : Tree 12 := .close 31 0x86baa6b8a8b6a854853284328671a690a49096409076a054813282717621a49096406140541090766052654281328271a051423176215021712042103210
private theorem box21110_6_gram25_checked : box21110_6_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram25_run (by decide +kernel)

def box21110_6_gram23 : Tree 12 := .split 8 0x96409076964090769640907684538532 1 2 (73474686721568) box21110_6_gram24 box21110_6_gram25
private theorem box21110_6_gram23_checked : box21110_6_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram23_run box21110_6_gram23_left_eq box21110_6_gram23_right_eq box21110_6_gram24_checked box21110_6_gram25_checked

private def box21110_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram22_right.bind (run row21110Orientation.signs 32 0x90768132827196409076813282719640907681328271964090768132827196409076813282719640605281328271907665438132827176219640634061409076605296409076654381328271762196406340614090766052813282719640907665438132827176219640634061407120))).map Grid.toRows)
private def box21110_6_gram26_run0 : Option (Grid 12) := box21110_6_gram26_run0Rows.map Grid.ofRows
private theorem box21110_6_gram26_run0_eq : (box21110_6_gram22_right.bind (run row21110Orientation.signs 32 0x90768132827196409076813282719640907681328271964090768132827196409076813282719640605281328271907665438132827176219640634061409076605296409076654381328271762196406340614090766052813282719640907665438132827176219640634061407120)) = box21110_6_gram26_run0 := by decide +kernel

private def box21110_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram26_run0.bind (run row21110Orientation.signs 24 0x907681328271964090768132827196409076813282719640907681328271964090768132827196406052813282719076))).map Grid.toRows)
private def box21110_6_gram26_run32 : Option (Grid 12) := box21110_6_gram26_run32Rows.map Grid.ofRows
private theorem box21110_6_gram26_run32_eq : (box21110_6_gram26_run0.bind (run row21110Orientation.signs 24 0x907681328271964090768132827196409076813282719640907681328271964090768132827196406052813282719076)) = box21110_6_gram26_run32 := by decide +kernel

private theorem box21110_6_gram26_run : box21110_6_gram22_right.bind (run row21110Orientation.signs 56 0x90768132827196409076813282719640907681328271964090768132827196409076813282719640605281328271907665438132827176219640634061409076605296409076654381328271762196406340614090766052813282719640907665438132827176219640634061407120) = box21110_6_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 24 0x90768132827196409076813282719640907681328271964090768132827196409076813282719640605281328271907665438132827176219640634061409076605296409076654381328271762196406340614090766052813282719640907665438132827176219640634061407120 box21110_6_gram26_run0_eq (box21110_6_gram26_run32_eq)

private def box21110_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram26_run32 0 0 1 2 (73474686721568) false).map Grid.toRows)
private def box21110_6_gram26_left : Option (Grid 12) := box21110_6_gram26_leftRows.map Grid.ofRows
private theorem box21110_6_gram26_left_eq : splitChild? row21110Orientation.signs box21110_6_gram26_run32 0 0 1 2 (73474686721568) false = box21110_6_gram26_left := by decide +kernel

private def box21110_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram26_run32 0 0 1 2 (73474686721568) true).map Grid.toRows)
private def box21110_6_gram26_right : Option (Grid 12) := box21110_6_gram26_rightRows.map Grid.ofRows
private theorem box21110_6_gram26_right_eq : splitChild? row21110Orientation.signs box21110_6_gram26_run32 0 0 1 2 (73474686721568) true = box21110_6_gram26_right := by decide +kernel

private def box21110_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram26_left.bind (run row21110Orientation.signs 32 0xb4a5b5a4b4a0a490b4609076b584b084b064a05476218021a49096406140b4869076a0548453605265428532813286718271a4515431423176215321502171203210))).map Grid.toRows)
private def box21110_6_gram27_run0 : Option (Grid 12) := box21110_6_gram27_run0Rows.map Grid.ofRows
private theorem box21110_6_gram27_run0_eq : (box21110_6_gram26_left.bind (run row21110Orientation.signs 32 0xb4a5b5a4b4a0a490b4609076b584b084b064a05476218021a49096406140b4869076a0548453605265428532813286718271a4515431423176215321502171203210)) = box21110_6_gram27_run0 := by decide +kernel

private def box21110_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram27_run0.bind (run row21110Orientation.signs 1 0xb4a5))).map Grid.toRows)
private def box21110_6_gram27_run32 : Option (Grid 12) := box21110_6_gram27_run32Rows.map Grid.ofRows
private theorem box21110_6_gram27_run32_eq : (box21110_6_gram27_run0.bind (run row21110Orientation.signs 1 0xb4a5)) = box21110_6_gram27_run32 := by decide +kernel

private theorem box21110_6_gram27_run : box21110_6_gram26_left.bind (run row21110Orientation.signs 33 0xb4a5b5a4b4a0a490b4609076b584b084b064a05476218021a49096406140b4869076a0548453605265428532813286718271a4515431423176215321502171203210) = box21110_6_gram27_run32 :=
  run_from_eq row21110Orientation.signs 32 1 0xb4a5b5a4b4a0a490b4609076b584b084b064a05476218021a49096406140b4869076a0548453605265428532813286718271a4515431423176215321502171203210 box21110_6_gram27_run0_eq (box21110_6_gram27_run32_eq)

def box21110_6_gram27 : Tree 12 := .close 33 0xb4a5b5a4b4a0a490b4609076b584b084b064a05476218021a49096406140b4869076a0548453605265428532813286718271a4515431423176215321502171203210
private theorem box21110_6_gram27_checked : box21110_6_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram27_run (by decide +kernel)

private def box21110_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram26_right.bind (run row21110Orientation.signs 32 0x84b6b4a5b5848532843286718271a490b4609076b084b064a054843281328032827176218021a490964061405410b4869076a054605265428432813286718271a05142317621532150219640712042103210))).map Grid.toRows)
private def box21110_6_gram28_run0 : Option (Grid 12) := box21110_6_gram28_run0Rows.map Grid.ofRows
private theorem box21110_6_gram28_run0_eq : (box21110_6_gram26_right.bind (run row21110Orientation.signs 32 0x84b6b4a5b5848532843286718271a490b4609076b084b064a054843281328032827176218021a490964061405410b4869076a054605265428432813286718271a05142317621532150219640712042103210)) = box21110_6_gram28_run0 := by decide +kernel

private def box21110_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram28_run0.bind (run row21110Orientation.signs 9 0x84b6b4a5b5848532843286718271a490b460))).map Grid.toRows)
private def box21110_6_gram28_run32 : Option (Grid 12) := box21110_6_gram28_run32Rows.map Grid.ofRows
private theorem box21110_6_gram28_run32_eq : (box21110_6_gram28_run0.bind (run row21110Orientation.signs 9 0x84b6b4a5b5848532843286718271a490b460)) = box21110_6_gram28_run32 := by decide +kernel

private theorem box21110_6_gram28_run : box21110_6_gram26_right.bind (run row21110Orientation.signs 41 0x84b6b4a5b5848532843286718271a490b4609076b084b064a054843281328032827176218021a490964061405410b4869076a054605265428432813286718271a05142317621532150219640712042103210) = box21110_6_gram28_run32 :=
  run_from_eq row21110Orientation.signs 32 9 0x84b6b4a5b5848532843286718271a490b4609076b084b064a054843281328032827176218021a490964061405410b4869076a054605265428432813286718271a05142317621532150219640712042103210 box21110_6_gram28_run0_eq (box21110_6_gram28_run32_eq)

def box21110_6_gram28 : Tree 12 := .close 41 0x84b6b4a5b5848532843286718271a490b4609076b084b064a054843281328032827176218021a490964061405410b4869076a054605265428432813286718271a05142317621532150219640712042103210
private theorem box21110_6_gram28_checked : box21110_6_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram28_run (by decide +kernel)

def box21110_6_gram26 : Tree 12 := .split 56 0x90768132827196409076813282719640907681328271964090768132827196409076813282719640605281328271907665438132827176219640634061409076605296409076654381328271762196406340614090766052813282719640907665438132827176219640634061407120 1 2 (73474686721568) box21110_6_gram27 box21110_6_gram28
private theorem box21110_6_gram26_checked : box21110_6_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram26_run box21110_6_gram26_left_eq box21110_6_gram26_right_eq box21110_6_gram27_checked box21110_6_gram28_checked

def box21110_6_gram22 : Tree 12 := .split 27 0x6052904191766543a05176219640634061409076a1546052a45196405410908765439832803282717621532150219240712042103210 0 7 (176469602840645) box21110_6_gram23 box21110_6_gram26
private theorem box21110_6_gram22_checked : box21110_6_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram22_run box21110_6_gram22_left_eq box21110_6_gram22_right_eq box21110_6_gram23_checked box21110_6_gram26_checked

def box21110_6_gram20 : Tree 12 := .split 9 0x605261406543634060526543634060526543 1 2 (65753803333615) box21110_6_gram21 box21110_6_gram22
private theorem box21110_6_gram20_checked : box21110_6_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram20_run box21110_6_gram20_left_eq box21110_6_gram20_right_eq box21110_6_gram21_checked box21110_6_gram22_checked

private theorem box21110_6_gram29_run : box21110_6_gram19_right.bind (run row21110Orientation.signs 0 0x0) = box21110_6_gram19_right :=
  run_from_zero row21110Orientation.signs 0 box21110_6_gram19_right

private def box21110_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram19_right 0 0 1 2 (65753803333615) false).map Grid.toRows)
private def box21110_6_gram29_left : Option (Grid 12) := box21110_6_gram29_leftRows.map Grid.ofRows
private theorem box21110_6_gram29_left_eq : splitChild? row21110Orientation.signs box21110_6_gram19_right 0 0 1 2 (65753803333615) false = box21110_6_gram29_left := by decide +kernel

private def box21110_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram19_right 0 0 1 2 (65753803333615) true).map Grid.toRows)
private def box21110_6_gram29_right : Option (Grid 12) := box21110_6_gram29_rightRows.map Grid.ofRows
private theorem box21110_6_gram29_right_eq : splitChild? row21110Orientation.signs box21110_6_gram19_right 0 0 1 2 (65753803333615) true = box21110_6_gram29_right := by decide +kernel

private def box21110_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram29_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_6_gram30_run0 : Option (Grid 12) := box21110_6_gram30_run0Rows.map Grid.ofRows
private theorem box21110_6_gram30_run0_eq : (box21110_6_gram29_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_6_gram30_run0 := by decide +kernel

private theorem box21110_6_gram30_run : box21110_6_gram29_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_6_gram30_run0 :=
  box21110_6_gram30_run0_eq

def box21110_6_gram30 : Tree 12 := .close 2 0x31203251
private theorem box21110_6_gram30_checked : box21110_6_gram30.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram30_run (by decide +kernel)

private def box21110_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram29_right.bind (run row21110Orientation.signs 31 0x60528132827165438132827163406052813282716543813282716340a154605281328271a451a0515410a154654381328271423153215021712042103210))).map Grid.toRows)
private def box21110_6_gram31_run0 : Option (Grid 12) := box21110_6_gram31_run0Rows.map Grid.ofRows
private theorem box21110_6_gram31_run0_eq : (box21110_6_gram29_right.bind (run row21110Orientation.signs 31 0x60528132827165438132827163406052813282716543813282716340a154605281328271a451a0515410a154654381328271423153215021712042103210)) = box21110_6_gram31_run0 := by decide +kernel

private theorem box21110_6_gram31_run : box21110_6_gram29_right.bind (run row21110Orientation.signs 31 0x60528132827165438132827163406052813282716543813282716340a154605281328271a451a0515410a154654381328271423153215021712042103210) = box21110_6_gram31_run0 :=
  box21110_6_gram31_run0_eq

private def box21110_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram31_run0 0 0 0 7 (196405823938243) false).map Grid.toRows)
private def box21110_6_gram31_left : Option (Grid 12) := box21110_6_gram31_leftRows.map Grid.ofRows
private theorem box21110_6_gram31_left_eq : splitChild? row21110Orientation.signs box21110_6_gram31_run0 0 0 0 7 (196405823938243) false = box21110_6_gram31_left := by decide +kernel

private def box21110_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram31_run0 0 0 0 7 (196405823938243) true).map Grid.toRows)
private def box21110_6_gram31_right : Option (Grid 12) := box21110_6_gram31_rightRows.map Grid.ofRows
private theorem box21110_6_gram31_right_eq : splitChild? row21110Orientation.signs box21110_6_gram31_run0 0 0 0 7 (196405823938243) true = box21110_6_gram31_right := by decide +kernel

private def box21110_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram31_left.bind (run row21110Orientation.signs 26 0x9076964090769640b48690768132867182719640907696409076b06496409087b486983284328132803286718271762161407120))).map Grid.toRows)
private def box21110_6_gram32_run0 : Option (Grid 12) := box21110_6_gram32_run0Rows.map Grid.ofRows
private theorem box21110_6_gram32_run0_eq : (box21110_6_gram31_left.bind (run row21110Orientation.signs 26 0x9076964090769640b48690768132867182719640907696409076b06496409087b486983284328132803286718271762161407120)) = box21110_6_gram32_run0 := by decide +kernel

private theorem box21110_6_gram32_run : box21110_6_gram31_left.bind (run row21110Orientation.signs 26 0x9076964090769640b48690768132867182719640907696409076b06496409087b486983284328132803286718271762161407120) = box21110_6_gram32_run0 :=
  box21110_6_gram32_run0_eq

private def box21110_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram32_run0 0 0 1 2 (73474686721568) false).map Grid.toRows)
private def box21110_6_gram32_left : Option (Grid 12) := box21110_6_gram32_leftRows.map Grid.ofRows
private theorem box21110_6_gram32_left_eq : splitChild? row21110Orientation.signs box21110_6_gram32_run0 0 0 1 2 (73474686721568) false = box21110_6_gram32_left := by decide +kernel

private def box21110_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram32_run0 0 0 1 2 (73474686721568) true).map Grid.toRows)
private def box21110_6_gram32_right : Option (Grid 12) := box21110_6_gram32_rightRows.map Grid.ofRows
private theorem box21110_6_gram32_right_eq : splitChild? row21110Orientation.signs box21110_6_gram32_run0 0 0 1 2 (73474686721568) true = box21110_6_gram32_right := by decide +kernel

private def box21110_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram32_left.bind (run row21110Orientation.signs 32 0xb182b172816286b182b1b781b2818271b2616140b176b1a5b584a15484536052853284328132b78182717621a490b460614054109076b1a5b175b584b084a154a0548453654363526052654285328432813280328271a4515431423176215321802150219640712042103210))).map Grid.toRows)
private def box21110_6_gram33_run0 : Option (Grid 12) := box21110_6_gram33_run0Rows.map Grid.ofRows
private theorem box21110_6_gram33_run0_eq : (box21110_6_gram32_left.bind (run row21110Orientation.signs 32 0xb182b172816286b182b1b781b2818271b2616140b176b1a5b584a15484536052853284328132b78182717621a490b460614054109076b1a5b175b584b084a154a0548453654363526052654285328432813280328271a4515431423176215321802150219640712042103210)) = box21110_6_gram33_run0 := by decide +kernel

private def box21110_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram33_run0.bind (run row21110Orientation.signs 22 0xb182b172816286b182b1b781b2818271b2616140b176b1a5b584a15484536052853284328132b78182717621))).map Grid.toRows)
private def box21110_6_gram33_run32 : Option (Grid 12) := box21110_6_gram33_run32Rows.map Grid.ofRows
private theorem box21110_6_gram33_run32_eq : (box21110_6_gram33_run0.bind (run row21110Orientation.signs 22 0xb182b172816286b182b1b781b2818271b2616140b176b1a5b584a15484536052853284328132b78182717621)) = box21110_6_gram33_run32 := by decide +kernel

private theorem box21110_6_gram33_run : box21110_6_gram32_left.bind (run row21110Orientation.signs 54 0xb182b172816286b182b1b781b2818271b2616140b176b1a5b584a15484536052853284328132b78182717621a490b460614054109076b1a5b175b584b084a154a0548453654363526052654285328432813280328271a4515431423176215321802150219640712042103210) = box21110_6_gram33_run32 :=
  run_from_eq row21110Orientation.signs 32 22 0xb182b172816286b182b1b781b2818271b2616140b176b1a5b584a15484536052853284328132b78182717621a490b460614054109076b1a5b175b584b084a154a0548453654363526052654285328432813280328271a4515431423176215321802150219640712042103210 box21110_6_gram33_run0_eq (box21110_6_gram33_run32_eq)

def box21110_6_gram33 : Tree 12 := .close 54 0xb182b172816286b182b1b781b2818271b2616140b176b1a5b584a15484536052853284328132b78182717621a490b460614054109076b1a5b175b584b084a154a0548453654363526052654285328432813280328271a4515431423176215321802150219640712042103210
private theorem box21110_6_gram33_checked : box21110_6_gram33.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram33_run (by decide +kernel)

private def box21110_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram32_right.bind (run row21110Orientation.signs 32 0xb096b9a5b584b084b05490548021b4609640954095ba9087b9a5b584b084b0549832853284328132803282719841b960b46096409540541091769076b584b084927360526542853284328132803282717621732150219640712042103210))).map Grid.toRows)
private def box21110_6_gram34_run0 : Option (Grid 12) := box21110_6_gram34_run0Rows.map Grid.ofRows
private theorem box21110_6_gram34_run0_eq : (box21110_6_gram32_right.bind (run row21110Orientation.signs 32 0xb096b9a5b584b084b05490548021b4609640954095ba9087b9a5b584b084b0549832853284328132803282719841b960b46096409540541091769076b584b084927360526542853284328132803282717621732150219640712042103210)) = box21110_6_gram34_run0 := by decide +kernel

private def box21110_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram34_run0.bind (run row21110Orientation.signs 15 0xb096b9a5b584b084b05490548021b4609640954095ba9087b9a5b584b084))).map Grid.toRows)
private def box21110_6_gram34_run32 : Option (Grid 12) := box21110_6_gram34_run32Rows.map Grid.ofRows
private theorem box21110_6_gram34_run32_eq : (box21110_6_gram34_run0.bind (run row21110Orientation.signs 15 0xb096b9a5b584b084b05490548021b4609640954095ba9087b9a5b584b084)) = box21110_6_gram34_run32 := by decide +kernel

private theorem box21110_6_gram34_run : box21110_6_gram32_right.bind (run row21110Orientation.signs 47 0xb096b9a5b584b084b05490548021b4609640954095ba9087b9a5b584b084b0549832853284328132803282719841b960b46096409540541091769076b584b084927360526542853284328132803282717621732150219640712042103210) = box21110_6_gram34_run32 :=
  run_from_eq row21110Orientation.signs 32 15 0xb096b9a5b584b084b05490548021b4609640954095ba9087b9a5b584b084b0549832853284328132803282719841b960b46096409540541091769076b584b084927360526542853284328132803282717621732150219640712042103210 box21110_6_gram34_run0_eq (box21110_6_gram34_run32_eq)

def box21110_6_gram34 : Tree 12 := .close 47 0xb096b9a5b584b084b05490548021b4609640954095ba9087b9a5b584b084b0549832853284328132803282719841b960b46096409540541091769076b584b084927360526542853284328132803282717621732150219640712042103210
private theorem box21110_6_gram34_checked : box21110_6_gram34.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram34_run (by decide +kernel)

def box21110_6_gram32 : Tree 12 := .split 26 0x9076964090769640b48690768132867182719640907696409076b06496409087b486983284328132803286718271762161407120 1 2 (73474686721568) box21110_6_gram33 box21110_6_gram34
private theorem box21110_6_gram32_checked : box21110_6_gram32.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram32_run box21110_6_gram32_left_eq box21110_6_gram32_right_eq box21110_6_gram33_checked box21110_6_gram34_checked

private def box21110_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram31_right.bind (run row21110Orientation.signs 32 0xb182b17282b1b781b281b261b176b1a5b5848453a1b28532813276b1b781b2818271b261b460b176b076a2b5b17585b4b781b281b460b176b175b084b054b283843281328032b78182717621b4606140b1a5b175b584b0846052b7618021b460b175b584b084b06465438532843281328032827180216340b48684328132867182717532813282717621732161407120))).map Grid.toRows)
private def box21110_6_gram35_run0 : Option (Grid 12) := box21110_6_gram35_run0Rows.map Grid.ofRows
private theorem box21110_6_gram35_run0_eq : (box21110_6_gram31_right.bind (run row21110Orientation.signs 32 0xb182b17282b1b781b281b261b176b1a5b5848453a1b28532813276b1b781b2818271b261b460b176b076a2b5b17585b4b781b281b460b176b175b084b054b283843281328032b78182717621b4606140b1a5b175b584b0846052b7618021b460b175b584b084b06465438532843281328032827180216340b48684328132867182717532813282717621732161407120)) = box21110_6_gram35_run0 := by decide +kernel

private def box21110_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram35_run0.bind (run row21110Orientation.signs 32 0xb182b17282b1b781b281b261b176b1a5b5848453a1b28532813276b1b781b2818271b261b460b176b076a2b5b17585b4b781b281b460b176b175b084b054b283843281328032b78182717621b4606140))).map Grid.toRows)
private def box21110_6_gram35_run32 : Option (Grid 12) := box21110_6_gram35_run32Rows.map Grid.ofRows
private theorem box21110_6_gram35_run32_eq : (box21110_6_gram35_run0.bind (run row21110Orientation.signs 32 0xb182b17282b1b781b281b261b176b1a5b5848453a1b28532813276b1b781b2818271b261b460b176b076a2b5b17585b4b781b281b460b176b175b084b054b283843281328032b78182717621b4606140)) = box21110_6_gram35_run32 := by decide +kernel

private def box21110_6_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram35_run32.bind (run row21110Orientation.signs 8 0xb182b17282b1b781b281b261b176b1a5))).map Grid.toRows)
private def box21110_6_gram35_run64 : Option (Grid 12) := box21110_6_gram35_run64Rows.map Grid.ofRows
private theorem box21110_6_gram35_run64_eq : (box21110_6_gram35_run32.bind (run row21110Orientation.signs 8 0xb182b17282b1b781b281b261b176b1a5)) = box21110_6_gram35_run64 := by decide +kernel

private theorem box21110_6_gram35_run : box21110_6_gram31_right.bind (run row21110Orientation.signs 72 0xb182b17282b1b781b281b261b176b1a5b5848453a1b28532813276b1b781b2818271b261b460b176b076a2b5b17585b4b781b281b460b176b175b084b054b283843281328032b78182717621b4606140b1a5b175b584b0846052b7618021b460b175b584b084b06465438532843281328032827180216340b48684328132867182717532813282717621732161407120) = box21110_6_gram35_run64 :=
  run_from_eq row21110Orientation.signs 32 40 0xb182b17282b1b781b281b261b176b1a5b5848453a1b28532813276b1b781b2818271b261b460b176b076a2b5b17585b4b781b281b460b176b175b084b054b283843281328032b78182717621b4606140b1a5b175b584b0846052b7618021b460b175b584b084b06465438532843281328032827180216340b48684328132867182717532813282717621732161407120 box21110_6_gram35_run0_eq (run_from_eq row21110Orientation.signs 32 8 0xb182b17282b1b781b281b261b176b1a5b5848453a1b28532813276b1b781b2818271b261b460b176b076a2b5b17585b4b781b281b460b176b175b084b054b283843281328032b78182717621b4606140 box21110_6_gram35_run32_eq (box21110_6_gram35_run64_eq))

def box21110_6_gram35 : Tree 12 := .close 72 0xb182b17282b1b781b281b261b176b1a5b5848453a1b28532813276b1b781b2818271b261b460b176b076a2b5b17585b4b781b281b460b176b175b084b054b283843281328032b78182717621b4606140b1a5b175b584b0846052b7618021b460b175b584b084b06465438532843281328032827180216340b48684328132867182717532813282717621732161407120
private theorem box21110_6_gram35_checked : box21110_6_gram35.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram35_run (by decide +kernel)

def box21110_6_gram31 : Tree 12 := .split 31 0x60528132827165438132827163406052813282716543813282716340a154605281328271a451a0515410a154654381328271423153215021712042103210 0 7 (196405823938243) box21110_6_gram32 box21110_6_gram35
private theorem box21110_6_gram31_checked : box21110_6_gram31.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram31_run box21110_6_gram31_left_eq box21110_6_gram31_right_eq box21110_6_gram32_checked box21110_6_gram35_checked

def box21110_6_gram29 : Tree 12 := .split 0 0x0 1 2 (65753803333615) box21110_6_gram30 box21110_6_gram31
private theorem box21110_6_gram29_checked : box21110_6_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram29_run box21110_6_gram29_left_eq box21110_6_gram29_right_eq box21110_6_gram30_checked box21110_6_gram31_checked

def box21110_6_gram19 : Tree 12 := .split 7 0x5321541092532153532150213210 0 7 (186437713389444) box21110_6_gram20 box21110_6_gram29
theorem box21110_6_gram19_checked : box21110_6_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram19_run box21110_6_gram19_left_eq box21110_6_gram19_right_eq box21110_6_gram20_checked box21110_6_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
