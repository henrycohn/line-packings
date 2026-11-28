module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.Bounds

/-! # Gram checks for row 21110 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram22_left.bind (run row21110Orientation.signs 4 0x5410925353215021))).map Grid.toRows)
private def box21110_8_gram23_run0 : Option (Grid 12) := box21110_8_gram23_run0Rows.map Grid.ofRows
private theorem box21110_8_gram23_run0_eq : (box21110_8_gram22_left.bind (run row21110Orientation.signs 4 0x5410925353215021)) = box21110_8_gram23_run0 := by decide +kernel

private theorem box21110_8_gram23_run : box21110_8_gram22_left.bind (run row21110Orientation.signs 4 0x5410925353215021) = box21110_8_gram23_run0 :=
  box21110_8_gram23_run0_eq

private def box21110_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram23_run0 0 0 0 7 (187193730449687) false).map Grid.toRows)
private def box21110_8_gram23_left : Option (Grid 12) := box21110_8_gram23_leftRows.map Grid.ofRows
private theorem box21110_8_gram23_left_eq : splitChild? row21110Orientation.signs box21110_8_gram23_run0 0 0 0 7 (187193730449687) false = box21110_8_gram23_left := by decide +kernel

private def box21110_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram23_run0 0 0 0 7 (187193730449687) true).map Grid.toRows)
private def box21110_8_gram23_right : Option (Grid 12) := box21110_8_gram23_rightRows.map Grid.ofRows
private theorem box21110_8_gram23_right_eq : splitChild? row21110Orientation.signs box21110_8_gram23_run0 0 0 0 7 (187193730449687) true = box21110_8_gram23_right := by decide +kernel

private def box21110_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram23_left.bind (run row21110Orientation.signs 3 0x634060526543))).map Grid.toRows)
private def box21110_8_gram24_run0 : Option (Grid 12) := box21110_8_gram24_run0Rows.map Grid.ofRows
private theorem box21110_8_gram24_run0_eq : (box21110_8_gram23_left.bind (run row21110Orientation.signs 3 0x634060526543)) = box21110_8_gram24_run0 := by decide +kernel

private theorem box21110_8_gram24_run : box21110_8_gram23_left.bind (run row21110Orientation.signs 3 0x634060526543) = box21110_8_gram24_run0 :=
  box21110_8_gram24_run0_eq

private def box21110_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram24_run0 0 0 1 2 (67419924236921) false).map Grid.toRows)
private def box21110_8_gram24_left : Option (Grid 12) := box21110_8_gram24_leftRows.map Grid.ofRows
private theorem box21110_8_gram24_left_eq : splitChild? row21110Orientation.signs box21110_8_gram24_run0 0 0 1 2 (67419924236921) false = box21110_8_gram24_left := by decide +kernel

private def box21110_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram24_run0 0 0 1 2 (67419924236921) true).map Grid.toRows)
private def box21110_8_gram24_right : Option (Grid 12) := box21110_8_gram24_rightRows.map Grid.ofRows
private theorem box21110_8_gram24_right_eq : splitChild? row21110Orientation.signs box21110_8_gram24_run0 0 0 1 2 (67419924236921) true = box21110_8_gram24_right := by decide +kernel

private def box21110_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram24_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_8_gram25_run0 : Option (Grid 12) := box21110_8_gram25_run0Rows.map Grid.ofRows
private theorem box21110_8_gram25_run0_eq : (box21110_8_gram24_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_8_gram25_run0 := by decide +kernel

private theorem box21110_8_gram25_run : box21110_8_gram24_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_8_gram25_run0 :=
  box21110_8_gram25_run0_eq

def box21110_8_gram25 : Tree 12 := .close 2 0x31203251
private theorem box21110_8_gram25_checked : box21110_8_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram25_run (by decide +kernel)

private def box21110_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram24_right.bind (run row21110Orientation.signs 32 0x90419176605296409076964090766543762196406340614090766052964090766543a0517621964063406140a1549054605265216140541065439642532150219240712042103210))).map Grid.toRows)
private def box21110_8_gram26_run0 : Option (Grid 12) := box21110_8_gram26_run0Rows.map Grid.ofRows
private theorem box21110_8_gram26_run0_eq : (box21110_8_gram24_right.bind (run row21110Orientation.signs 32 0x90419176605296409076964090766543762196406340614090766052964090766543a0517621964063406140a1549054605265216140541065439642532150219240712042103210)) = box21110_8_gram26_run0 := by decide +kernel

private def box21110_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram26_run0.bind (run row21110Orientation.signs 4 0x9041917660529640))).map Grid.toRows)
private def box21110_8_gram26_run32 : Option (Grid 12) := box21110_8_gram26_run32Rows.map Grid.ofRows
private theorem box21110_8_gram26_run32_eq : (box21110_8_gram26_run0.bind (run row21110Orientation.signs 4 0x9041917660529640)) = box21110_8_gram26_run32 := by decide +kernel

private theorem box21110_8_gram26_run : box21110_8_gram24_right.bind (run row21110Orientation.signs 36 0x90419176605296409076964090766543762196406340614090766052964090766543a0517621964063406140a1549054605265216140541065439642532150219240712042103210) = box21110_8_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 4 0x90419176605296409076964090766543762196406340614090766052964090766543a0517621964063406140a1549054605265216140541065439642532150219240712042103210 box21110_8_gram26_run0_eq (box21110_8_gram26_run32_eq)

private def box21110_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram26_run32 0 0 0 7 (177234192524077) false).map Grid.toRows)
private def box21110_8_gram26_left : Option (Grid 12) := box21110_8_gram26_leftRows.map Grid.ofRows
private theorem box21110_8_gram26_left_eq : splitChild? row21110Orientation.signs box21110_8_gram26_run32 0 0 0 7 (177234192524077) false = box21110_8_gram26_left := by decide +kernel

private def box21110_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram26_run32 0 0 0 7 (177234192524077) true).map Grid.toRows)
private def box21110_8_gram26_right : Option (Grid 12) := box21110_8_gram26_rightRows.map Grid.ofRows
private theorem box21110_8_gram26_right_eq : splitChild? row21110Orientation.signs box21110_8_gram26_run32 0 0 0 7 (177234192524077) true = box21110_8_gram26_right := by decide +kernel

private def box21110_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram26_left.bind (run row21110Orientation.signs 15 0x614090766052964090766543964090768453853276219640634061407120))).map Grid.toRows)
private def box21110_8_gram27_run0 : Option (Grid 12) := box21110_8_gram27_run0Rows.map Grid.ofRows
private theorem box21110_8_gram27_run0_eq : (box21110_8_gram26_left.bind (run row21110Orientation.signs 15 0x614090766052964090766543964090768453853276219640634061407120)) = box21110_8_gram27_run0 := by decide +kernel

private theorem box21110_8_gram27_run : box21110_8_gram26_left.bind (run row21110Orientation.signs 15 0x614090766052964090766543964090768453853276219640634061407120) = box21110_8_gram27_run0 :=
  box21110_8_gram27_run0_eq

private def box21110_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram27_run0 0 0 1 2 (75077520734961) false).map Grid.toRows)
private def box21110_8_gram27_left : Option (Grid 12) := box21110_8_gram27_leftRows.map Grid.ofRows
private theorem box21110_8_gram27_left_eq : splitChild? row21110Orientation.signs box21110_8_gram27_run0 0 0 1 2 (75077520734961) false = box21110_8_gram27_left := by decide +kernel

private def box21110_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram27_run0 0 0 1 2 (75077520734961) true).map Grid.toRows)
private def box21110_8_gram27_right : Option (Grid 12) := box21110_8_gram27_rightRows.map Grid.ofRows
private theorem box21110_8_gram27_right_eq : splitChild? row21110Orientation.signs box21110_8_gram27_run0 0 0 1 2 (75077520734961) true = box21110_8_gram27_right := by decide +kernel

private def box21110_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram27_left.bind (run row21110Orientation.signs 32 0x54a8a8b686717621a690a49096406140a6b89076a854a0548453605285328132867182717621a490964061409076a05465436052654281328271a45154317621532150219640712042103210))).map Grid.toRows)
private def box21110_8_gram28_run0 : Option (Grid 12) := box21110_8_gram28_run0Rows.map Grid.ofRows
private theorem box21110_8_gram28_run0_eq : (box21110_8_gram27_left.bind (run row21110Orientation.signs 32 0x54a8a8b686717621a690a49096406140a6b89076a854a0548453605285328132867182717621a490964061409076a05465436052654281328271a45154317621532150219640712042103210)) = box21110_8_gram28_run0 := by decide +kernel

private def box21110_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram28_run0.bind (run row21110Orientation.signs 6 0x54a8a8b686717621a690a490))).map Grid.toRows)
private def box21110_8_gram28_run32 : Option (Grid 12) := box21110_8_gram28_run32Rows.map Grid.ofRows
private theorem box21110_8_gram28_run32_eq : (box21110_8_gram28_run0.bind (run row21110Orientation.signs 6 0x54a8a8b686717621a690a490)) = box21110_8_gram28_run32 := by decide +kernel

private theorem box21110_8_gram28_run : box21110_8_gram27_left.bind (run row21110Orientation.signs 38 0x54a8a8b686717621a690a49096406140a6b89076a854a0548453605285328132867182717621a490964061409076a05465436052654281328271a45154317621532150219640712042103210) = box21110_8_gram28_run32 :=
  run_from_eq row21110Orientation.signs 32 6 0x54a8a8b686717621a690a49096406140a6b89076a854a0548453605285328132867182717621a490964061409076a05465436052654281328271a45154317621532150219640712042103210 box21110_8_gram28_run0_eq (box21110_8_gram28_run32_eq)

def box21110_8_gram28 : Tree 12 := .close 38 0x54a8a8b686717621a690a49096406140a6b89076a854a0548453605285328132867182717621a490964061409076a05465436052654281328271a45154317621532150219640712042103210
private theorem box21110_8_gram28_checked : box21110_8_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram28_run (by decide +kernel)

private def box21110_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram27_right.bind (run row21110Orientation.signs 32 0x86baa6b8a8b6a8548532843286718271a690a490964086baa6b886979076a854a0549832853284328132867182719841a690a49096409076a0549273813282717621a490964093409140614054109076a0546052654281328271a451a05142317621652173215321502196409240712042103210))).map Grid.toRows)
private def box21110_8_gram29_run0 : Option (Grid 12) := box21110_8_gram29_run0Rows.map Grid.ofRows
private theorem box21110_8_gram29_run0_eq : (box21110_8_gram27_right.bind (run row21110Orientation.signs 32 0x86baa6b8a8b6a8548532843286718271a690a490964086baa6b886979076a854a0549832853284328132867182719841a690a49096409076a0549273813282717621a490964093409140614054109076a0546052654281328271a451a05142317621652173215321502196409240712042103210)) = box21110_8_gram29_run0 := by decide +kernel

private def box21110_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram29_run0.bind (run row21110Orientation.signs 26 0x86baa6b8a8b6a8548532843286718271a690a490964086baa6b886979076a854a0549832853284328132867182719841a690a490))).map Grid.toRows)
private def box21110_8_gram29_run32 : Option (Grid 12) := box21110_8_gram29_run32Rows.map Grid.ofRows
private theorem box21110_8_gram29_run32_eq : (box21110_8_gram29_run0.bind (run row21110Orientation.signs 26 0x86baa6b8a8b6a8548532843286718271a690a490964086baa6b886979076a854a0549832853284328132867182719841a690a490)) = box21110_8_gram29_run32 := by decide +kernel

private theorem box21110_8_gram29_run : box21110_8_gram27_right.bind (run row21110Orientation.signs 58 0x86baa6b8a8b6a8548532843286718271a690a490964086baa6b886979076a854a0549832853284328132867182719841a690a49096409076a0549273813282717621a490964093409140614054109076a0546052654281328271a451a05142317621652173215321502196409240712042103210) = box21110_8_gram29_run32 :=
  run_from_eq row21110Orientation.signs 32 26 0x86baa6b8a8b6a8548532843286718271a690a490964086baa6b886979076a854a0549832853284328132867182719841a690a49096409076a0549273813282717621a490964093409140614054109076a0546052654281328271a451a05142317621652173215321502196409240712042103210 box21110_8_gram29_run0_eq (box21110_8_gram29_run32_eq)

def box21110_8_gram29 : Tree 12 := .close 58 0x86baa6b8a8b6a8548532843286718271a690a490964086baa6b886979076a854a0549832853284328132867182719841a690a49096409076a0549273813282717621a490964093409140614054109076a0546052654281328271a451a05142317621652173215321502196409240712042103210
private theorem box21110_8_gram29_checked : box21110_8_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box21110_8_gram29_run (by decide +kernel)

def box21110_8_gram27 : Tree 12 := .split 15 0x614090766052964090766543964090768453853276219640634061407120 1 2 (75077520734961) box21110_8_gram28 box21110_8_gram29
private theorem box21110_8_gram27_checked : box21110_8_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box21110_8_gram27_run box21110_8_gram27_left_eq box21110_8_gram27_right_eq box21110_8_gram28_checked box21110_8_gram29_checked

private def box21110_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram26_right.bind (run row21110Orientation.signs 32 0x9076813282719640907681328271964090769640907696409076964090768132827176219640614090766052813282719640907665439640634090766052813282719640907665438132827176219640634061409076605281328271964090766543813282717621634061407120))).map Grid.toRows)
private def box21110_8_gram30_run0 : Option (Grid 12) := box21110_8_gram30_run0Rows.map Grid.ofRows
private theorem box21110_8_gram30_run0_eq : (box21110_8_gram26_right.bind (run row21110Orientation.signs 32 0x9076813282719640907681328271964090769640907696409076964090768132827176219640614090766052813282719640907665439640634090766052813282719640907665438132827176219640634061409076605281328271964090766543813282717621634061407120)) = box21110_8_gram30_run0 := by decide +kernel

private def box21110_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram30_run0.bind (run row21110Orientation.signs 23 0x90768132827196409076813282719640907696409076964090769640907681328271762196406140907660528132))).map Grid.toRows)
private def box21110_8_gram30_run32 : Option (Grid 12) := box21110_8_gram30_run32Rows.map Grid.ofRows
private theorem box21110_8_gram30_run32_eq : (box21110_8_gram30_run0.bind (run row21110Orientation.signs 23 0x90768132827196409076813282719640907696409076964090769640907681328271762196406140907660528132)) = box21110_8_gram30_run32 := by decide +kernel

private theorem box21110_8_gram30_run : box21110_8_gram26_right.bind (run row21110Orientation.signs 55 0x9076813282719640907681328271964090769640907696409076964090768132827176219640614090766052813282719640907665439640634090766052813282719640907665438132827176219640634061409076605281328271964090766543813282717621634061407120) = box21110_8_gram30_run32 :=
  run_from_eq row21110Orientation.signs 32 23 0x9076813282719640907681328271964090769640907696409076964090768132827176219640614090766052813282719640907665439640634090766052813282719640907665438132827176219640634061409076605281328271964090766543813282717621634061407120 box21110_8_gram30_run0_eq (box21110_8_gram30_run32_eq)

private def box21110_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram30_run32 0 0 1 2 (75077520734961) false).map Grid.toRows)
private def box21110_8_gram30_left : Option (Grid 12) := box21110_8_gram30_leftRows.map Grid.ofRows
private theorem box21110_8_gram30_left_eq : splitChild? row21110Orientation.signs box21110_8_gram30_run32 0 0 1 2 (75077520734961) false = box21110_8_gram30_left := by decide +kernel

private def box21110_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram30_run32 0 0 1 2 (75077520734961) true).map Grid.toRows)
private def box21110_8_gram30_right : Option (Grid 12) := box21110_8_gram30_rightRows.map Grid.ofRows
private theorem box21110_8_gram30_right_eq : splitChild? row21110Orientation.signs box21110_8_gram30_run32 0 0 1 2 (75077520734961) true = box21110_8_gram30_right := by decide +kernel

private def box21110_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram30_left.bind (run row21110Orientation.signs 32 0x54a8a8b684b6b4a5b584a8548453853286b1867182717621a690a490b46096406140a6b89076b1a5b584b084b064a854a154a05484536052853281328671827176218021a490964061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210))).map Grid.toRows)
private def box21110_8_gram31_run0 : Option (Grid 12) := box21110_8_gram31_run0Rows.map Grid.ofRows
private theorem box21110_8_gram31_run0_eq : (box21110_8_gram30_left.bind (run row21110Orientation.signs 32 0x54a8a8b684b6b4a5b584a8548453853286b1867182717621a690a490b46096406140a6b89076b1a5b584b084b064a854a154a05484536052853281328671827176218021a490964061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210)) = box21110_8_gram31_run0 := by decide +kernel

private def box21110_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram31_run0.bind (run row21110Orientation.signs 28 0x54a8a8b684b6b4a5b584a8548453853286b1867182717621a690a490b46096406140a6b89076b1a5b584b084b064a854a154a05484536052))).map Grid.toRows)
private def box21110_8_gram31_run32 : Option (Grid 12) := box21110_8_gram31_run32Rows.map Grid.ofRows
private theorem box21110_8_gram31_run32_eq : (box21110_8_gram31_run0.bind (run row21110Orientation.signs 28 0x54a8a8b684b6b4a5b584a8548453853286b1867182717621a690a490b46096406140a6b89076b1a5b584b084b064a854a154a05484536052)) = box21110_8_gram31_run32 := by decide +kernel

private theorem box21110_8_gram31_run : box21110_8_gram30_left.bind (run row21110Orientation.signs 60 0x54a8a8b684b6b4a5b584a8548453853286b1867182717621a690a490b46096406140a6b89076b1a5b584b084b064a854a154a05484536052853281328671827176218021a490964061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210) = box21110_8_gram31_run32 :=
  run_from_eq row21110Orientation.signs 32 28 0x54a8a8b684b6b4a5b584a8548453853286b1867182717621a690a490b46096406140a6b89076b1a5b584b084b064a854a154a05484536052853281328671827176218021a490964061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210 box21110_8_gram31_run0_eq (box21110_8_gram31_run32_eq)

def box21110_8_gram31 : Tree 12 := .close 60 0x54a8a8b684b6b4a5b584a8548453853286b1867182717621a690a490b46096406140a6b89076b1a5b584b084b064a854a154a05484536052853281328671827176218021a490964061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210
private theorem box21110_8_gram31_checked : box21110_8_gram31.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram31_run (by decide +kernel)

private def box21110_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram30_right.bind (run row21110Orientation.signs 32 0x9753738282515341549095ba85bab5a9a8b69076b9a5b584a8549354a6b0a690a490b960b4609640954095baa6b89076b584b084a854b054a054853284328132803286718271a490b960b46096409076b584b084b0648432813280328271a0517621964061405410b4869076a15460526542853275328432813286718271a4515431423176216521732153215021712042103210))).map Grid.toRows)
private def box21110_8_gram32_run0 : Option (Grid 12) := box21110_8_gram32_run0Rows.map Grid.ofRows
private theorem box21110_8_gram32_run0_eq : (box21110_8_gram30_right.bind (run row21110Orientation.signs 32 0x9753738282515341549095ba85bab5a9a8b69076b9a5b584a8549354a6b0a690a490b960b4609640954095baa6b89076b584b084a854b054a054853284328132803286718271a490b960b46096409076b584b084b0648432813280328271a0517621964061405410b4869076a15460526542853275328432813286718271a4515431423176216521732153215021712042103210)) = box21110_8_gram32_run0 := by decide +kernel

private def box21110_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram32_run0.bind (run row21110Orientation.signs 32 0x9753738282515341549095ba85bab5a9a8b69076b9a5b584a8549354a6b0a690a490b960b4609640954095baa6b89076b584b084a854b054a054853284328132803286718271a490b960b46096409076b584b084))).map Grid.toRows)
private def box21110_8_gram32_run32 : Option (Grid 12) := box21110_8_gram32_run32Rows.map Grid.ofRows
private theorem box21110_8_gram32_run32_eq : (box21110_8_gram32_run0.bind (run row21110Orientation.signs 32 0x9753738282515341549095ba85bab5a9a8b69076b9a5b584a8549354a6b0a690a490b960b4609640954095baa6b89076b584b084a854b054a054853284328132803286718271a490b960b46096409076b584b084)) = box21110_8_gram32_run32 := by decide +kernel

private def box21110_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram32_run32.bind (run row21110Orientation.signs 10 0x9753738282515341549095ba85bab5a9a8b69076))).map Grid.toRows)
private def box21110_8_gram32_run64 : Option (Grid 12) := box21110_8_gram32_run64Rows.map Grid.ofRows
private theorem box21110_8_gram32_run64_eq : (box21110_8_gram32_run32.bind (run row21110Orientation.signs 10 0x9753738282515341549095ba85bab5a9a8b69076)) = box21110_8_gram32_run64 := by decide +kernel

private theorem box21110_8_gram32_run : box21110_8_gram30_right.bind (run row21110Orientation.signs 74 0x9753738282515341549095ba85bab5a9a8b69076b9a5b584a8549354a6b0a690a490b960b4609640954095baa6b89076b584b084a854b054a054853284328132803286718271a490b960b46096409076b584b084b0648432813280328271a0517621964061405410b4869076a15460526542853275328432813286718271a4515431423176216521732153215021712042103210) = box21110_8_gram32_run64 :=
  run_from_eq row21110Orientation.signs 32 42 0x9753738282515341549095ba85bab5a9a8b69076b9a5b584a8549354a6b0a690a490b960b4609640954095baa6b89076b584b084a854b054a054853284328132803286718271a490b960b46096409076b584b084b0648432813280328271a0517621964061405410b4869076a15460526542853275328432813286718271a4515431423176216521732153215021712042103210 box21110_8_gram32_run0_eq (run_from_eq row21110Orientation.signs 32 10 0x9753738282515341549095ba85bab5a9a8b69076b9a5b584a8549354a6b0a690a490b960b4609640954095baa6b89076b584b084a854b054a054853284328132803286718271a490b960b46096409076b584b084 box21110_8_gram32_run32_eq (box21110_8_gram32_run64_eq))

def box21110_8_gram32 : Tree 12 := .close 74 0x9753738282515341549095ba85bab5a9a8b69076b9a5b584a8549354a6b0a690a490b960b4609640954095baa6b89076b584b084a854b054a054853284328132803286718271a490b960b46096409076b584b084b0648432813280328271a0517621964061405410b4869076a15460526542853275328432813286718271a4515431423176216521732153215021712042103210
private theorem box21110_8_gram32_checked : box21110_8_gram32.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box21110_8_gram32_run (by decide +kernel)

def box21110_8_gram30 : Tree 12 := .split 55 0x9076813282719640907681328271964090769640907696409076964090768132827176219640614090766052813282719640907665439640634090766052813282719640907665438132827176219640634061409076605281328271964090766543813282717621634061407120 1 2 (75077520734961) box21110_8_gram31 box21110_8_gram32
private theorem box21110_8_gram30_checked : box21110_8_gram30.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram30_run box21110_8_gram30_left_eq box21110_8_gram30_right_eq box21110_8_gram31_checked box21110_8_gram32_checked

def box21110_8_gram26 : Tree 12 := .split 36 0x90419176605296409076964090766543762196406340614090766052964090766543a0517621964063406140a1549054605265216140541065439642532150219240712042103210 0 7 (177234192524077) box21110_8_gram27 box21110_8_gram30
private theorem box21110_8_gram26_checked : box21110_8_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram26_run box21110_8_gram26_left_eq box21110_8_gram26_right_eq box21110_8_gram27_checked box21110_8_gram30_checked

def box21110_8_gram24 : Tree 12 := .split 3 0x634060526543 1 2 (67419924236921) box21110_8_gram25 box21110_8_gram26
private theorem box21110_8_gram24_checked : box21110_8_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box21110_8_gram24_run box21110_8_gram24_left_eq box21110_8_gram24_right_eq box21110_8_gram25_checked box21110_8_gram26_checked

private def box21110_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram23_right.bind (run row21110Orientation.signs 2 0x84538521))).map Grid.toRows)
private def box21110_8_gram33_run0 : Option (Grid 12) := box21110_8_gram33_run0Rows.map Grid.ofRows
private theorem box21110_8_gram33_run0_eq : (box21110_8_gram23_right.bind (run row21110Orientation.signs 2 0x84538521)) = box21110_8_gram33_run0 := by decide +kernel

private theorem box21110_8_gram33_run : box21110_8_gram23_right.bind (run row21110Orientation.signs 2 0x84538521) = box21110_8_gram33_run0 :=
  box21110_8_gram33_run0_eq

private def box21110_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram33_run0 0 0 1 2 (67419924236921) false).map Grid.toRows)
private def box21110_8_gram33_left : Option (Grid 12) := box21110_8_gram33_leftRows.map Grid.ofRows
private theorem box21110_8_gram33_left_eq : splitChild? row21110Orientation.signs box21110_8_gram33_run0 0 0 1 2 (67419924236921) false = box21110_8_gram33_left := by decide +kernel

private def box21110_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram33_run0 0 0 1 2 (67419924236921) true).map Grid.toRows)
private def box21110_8_gram33_right : Option (Grid 12) := box21110_8_gram33_rightRows.map Grid.ofRows
private theorem box21110_8_gram33_right_eq : splitChild? row21110Orientation.signs box21110_8_gram33_run0 0 0 1 2 (67419924236921) true = box21110_8_gram33_right := by decide +kernel

private def box21110_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram33_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_8_gram34_run0 : Option (Grid 12) := box21110_8_gram34_run0Rows.map Grid.ofRows
private theorem box21110_8_gram34_run0_eq : (box21110_8_gram33_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_8_gram34_run0 := by decide +kernel

private theorem box21110_8_gram34_run : box21110_8_gram33_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_8_gram34_run0 :=
  box21110_8_gram34_run0_eq

def box21110_8_gram34 : Tree 12 := .close 2 0x31203251
private theorem box21110_8_gram34_checked : box21110_8_gram34.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram34_run (by decide +kernel)

private def box21110_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram33_right.bind (run row21110Orientation.signs 4 0x9253423153213210))).map Grid.toRows)
private def box21110_8_gram35_run0 : Option (Grid 12) := box21110_8_gram35_run0Rows.map Grid.ofRows
private theorem box21110_8_gram35_run0_eq : (box21110_8_gram33_right.bind (run row21110Orientation.signs 4 0x9253423153213210)) = box21110_8_gram35_run0 := by decide +kernel

private theorem box21110_8_gram35_run : box21110_8_gram33_right.bind (run row21110Orientation.signs 4 0x9253423153213210) = box21110_8_gram35_run0 :=
  box21110_8_gram35_run0_eq

private def box21110_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram35_run0 0 0 0 7 (197153268375297) false).map Grid.toRows)
private def box21110_8_gram35_left : Option (Grid 12) := box21110_8_gram35_leftRows.map Grid.ofRows
private theorem box21110_8_gram35_left_eq : splitChild? row21110Orientation.signs box21110_8_gram35_run0 0 0 0 7 (197153268375297) false = box21110_8_gram35_left := by decide +kernel

private def box21110_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram35_run0 0 0 0 7 (197153268375297) true).map Grid.toRows)
private def box21110_8_gram35_right : Option (Grid 12) := box21110_8_gram35_rightRows.map Grid.ofRows
private theorem box21110_8_gram35_right_eq : splitChild? row21110Orientation.signs box21110_8_gram35_run0 0 0 0 7 (197153268375297) true = box21110_8_gram35_right := by decide +kernel

private def box21110_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram35_left.bind (run row21110Orientation.signs 32 0x90769640b48690769640907684328132827176219640614060528132827165438132867182717621652163406140605281328271652161409087654398328132803282717120))).map Grid.toRows)
private def box21110_8_gram36_run0 : Option (Grid 12) := box21110_8_gram36_run0Rows.map Grid.ofRows
private theorem box21110_8_gram36_run0_eq : (box21110_8_gram35_left.bind (run row21110Orientation.signs 32 0x90769640b48690769640907684328132827176219640614060528132827165438132867182717621652163406140605281328271652161409087654398328132803282717120)) = box21110_8_gram36_run0 := by decide +kernel

private def box21110_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram36_run0.bind (run row21110Orientation.signs 3 0x90769640b486))).map Grid.toRows)
private def box21110_8_gram36_run32 : Option (Grid 12) := box21110_8_gram36_run32Rows.map Grid.ofRows
private theorem box21110_8_gram36_run32_eq : (box21110_8_gram36_run0.bind (run row21110Orientation.signs 3 0x90769640b486)) = box21110_8_gram36_run32 := by decide +kernel

private theorem box21110_8_gram36_run : box21110_8_gram35_left.bind (run row21110Orientation.signs 35 0x90769640b48690769640907684328132827176219640614060528132827165438132867182717621652163406140605281328271652161409087654398328132803282717120) = box21110_8_gram36_run32 :=
  run_from_eq row21110Orientation.signs 32 3 0x90769640b48690769640907684328132827176219640614060528132827165438132867182717621652163406140605281328271652161409087654398328132803282717120 box21110_8_gram36_run0_eq (box21110_8_gram36_run32_eq)

private def box21110_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram36_run32 0 0 1 2 (75077520734961) false).map Grid.toRows)
private def box21110_8_gram36_left : Option (Grid 12) := box21110_8_gram36_leftRows.map Grid.ofRows
private theorem box21110_8_gram36_left_eq : splitChild? row21110Orientation.signs box21110_8_gram36_run32 0 0 1 2 (75077520734961) false = box21110_8_gram36_left := by decide +kernel

private def box21110_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram36_run32 0 0 1 2 (75077520734961) true).map Grid.toRows)
private def box21110_8_gram36_right : Option (Grid 12) := box21110_8_gram36_rightRows.map Grid.ofRows
private theorem box21110_8_gram36_right_eq : splitChild? row21110Orientation.signs box21110_8_gram36_run32 0 0 1 2 (75077520734961) true = box21110_8_gram36_right := by decide +kernel

private def box21110_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram36_left.bind (run row21110Orientation.signs 32 0xb68286b182b1b2818271b2616140b176b1a5b5848453a1b2b4626052853284328132b781b2818271b261b176b1a5b584a1546543853284328132b7818271a2517621634061405410b486b1a5b175b584a15484536052654285327532813286718271a451543142317621732153215021712042103210))).map Grid.toRows)
private def box21110_8_gram37_run0 : Option (Grid 12) := box21110_8_gram37_run0Rows.map Grid.ofRows
private theorem box21110_8_gram37_run0_eq : (box21110_8_gram36_left.bind (run row21110Orientation.signs 32 0xb68286b182b1b2818271b2616140b176b1a5b5848453a1b2b4626052853284328132b781b2818271b261b176b1a5b584a1546543853284328132b7818271a2517621634061405410b486b1a5b175b584a15484536052654285327532813286718271a451543142317621732153215021712042103210)) = box21110_8_gram37_run0 := by decide +kernel

private def box21110_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram37_run0.bind (run row21110Orientation.signs 27 0xb68286b182b1b2818271b2616140b176b1a5b5848453a1b2b4626052853284328132b781b2818271b261b176b1a5b584a15465438532))).map Grid.toRows)
private def box21110_8_gram37_run32 : Option (Grid 12) := box21110_8_gram37_run32Rows.map Grid.ofRows
private theorem box21110_8_gram37_run32_eq : (box21110_8_gram37_run0.bind (run row21110Orientation.signs 27 0xb68286b182b1b2818271b2616140b176b1a5b5848453a1b2b4626052853284328132b781b2818271b261b176b1a5b584a15465438532)) = box21110_8_gram37_run32 := by decide +kernel

private theorem box21110_8_gram37_run : box21110_8_gram36_left.bind (run row21110Orientation.signs 59 0xb68286b182b1b2818271b2616140b176b1a5b5848453a1b2b4626052853284328132b781b2818271b261b176b1a5b584a1546543853284328132b7818271a2517621634061405410b486b1a5b175b584a15484536052654285327532813286718271a451543142317621732153215021712042103210) = box21110_8_gram37_run32 :=
  run_from_eq row21110Orientation.signs 32 27 0xb68286b182b1b2818271b2616140b176b1a5b5848453a1b2b4626052853284328132b781b2818271b261b176b1a5b584a1546543853284328132b7818271a2517621634061405410b486b1a5b175b584a15484536052654285327532813286718271a451543142317621732153215021712042103210 box21110_8_gram37_run0_eq (box21110_8_gram37_run32_eq)

def box21110_8_gram37 : Tree 12 := .close 59 0xb68286b182b1b2818271b2616140b176b1a5b5848453a1b2b4626052853284328132b781b2818271b261b176b1a5b584a1546543853284328132b7818271a2517621634061405410b486b1a5b175b584a15484536052654285327532813286718271a451543142317621732153215021712042103210
private theorem box21110_8_gram37_checked : box21110_8_gram37.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram37_run (by decide +kernel)

private def box21110_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram36_right.bind (run row21110Orientation.signs 32 0x954095bab5a99087b9a5987585b4b58498548532843280328271b960b4609640954095ba9076b9a5b584b084b054853284328132803282718021b960b460964095409087b584b084b0649832843281328032827198417621802161405410b48691769273605265427532843281328671827142317621652173215321502196409240712042103210))).map Grid.toRows)
private def box21110_8_gram38_run0 : Option (Grid 12) := box21110_8_gram38_run0Rows.map Grid.ofRows
private theorem box21110_8_gram38_run0_eq : (box21110_8_gram36_right.bind (run row21110Orientation.signs 32 0x954095bab5a99087b9a5987585b4b58498548532843280328271b960b4609640954095ba9076b9a5b584b084b054853284328132803282718021b960b460964095409087b584b084b0649832843281328032827198417621802161405410b48691769273605265427532843281328671827142317621652173215321502196409240712042103210)) = box21110_8_gram38_run0 := by decide +kernel

private def box21110_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram38_run0.bind (run row21110Orientation.signs 32 0x954095bab5a99087b9a5987585b4b58498548532843280328271b960b4609640954095ba9076b9a5b584b084b054853284328132803282718021b960b460964095409087b584b084))).map Grid.toRows)
private def box21110_8_gram38_run32 : Option (Grid 12) := box21110_8_gram38_run32Rows.map Grid.ofRows
private theorem box21110_8_gram38_run32_eq : (box21110_8_gram38_run0.bind (run row21110Orientation.signs 32 0x954095bab5a99087b9a5987585b4b58498548532843280328271b960b4609640954095ba9076b9a5b584b084b054853284328132803282718021b960b460964095409087b584b084)) = box21110_8_gram38_run32 := by decide +kernel

private def box21110_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram38_run32.bind (run row21110Orientation.signs 4 0x954095bab5a99087))).map Grid.toRows)
private def box21110_8_gram38_run64 : Option (Grid 12) := box21110_8_gram38_run64Rows.map Grid.ofRows
private theorem box21110_8_gram38_run64_eq : (box21110_8_gram38_run32.bind (run row21110Orientation.signs 4 0x954095bab5a99087)) = box21110_8_gram38_run64 := by decide +kernel

private theorem box21110_8_gram38_run : box21110_8_gram36_right.bind (run row21110Orientation.signs 68 0x954095bab5a99087b9a5987585b4b58498548532843280328271b960b4609640954095ba9076b9a5b584b084b054853284328132803282718021b960b460964095409087b584b084b0649832843281328032827198417621802161405410b48691769273605265427532843281328671827142317621652173215321502196409240712042103210) = box21110_8_gram38_run64 :=
  run_from_eq row21110Orientation.signs 32 36 0x954095bab5a99087b9a5987585b4b58498548532843280328271b960b4609640954095ba9076b9a5b584b084b054853284328132803282718021b960b460964095409087b584b084b0649832843281328032827198417621802161405410b48691769273605265427532843281328671827142317621652173215321502196409240712042103210 box21110_8_gram38_run0_eq (run_from_eq row21110Orientation.signs 32 4 0x954095bab5a99087b9a5987585b4b58498548532843280328271b960b4609640954095ba9076b9a5b584b084b054853284328132803282718021b960b460964095409087b584b084 box21110_8_gram38_run32_eq (box21110_8_gram38_run64_eq))

def box21110_8_gram38 : Tree 12 := .close 68 0x954095bab5a99087b9a5987585b4b58498548532843280328271b960b4609640954095ba9076b9a5b584b084b054853284328132803282718021b960b460964095409087b584b084b0649832843281328032827198417621802161405410b48691769273605265427532843281328671827142317621652173215321502196409240712042103210
private theorem box21110_8_gram38_checked : box21110_8_gram38.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box21110_8_gram38_run (by decide +kernel)

def box21110_8_gram36 : Tree 12 := .split 35 0x90769640b48690769640907684328132827176219640614060528132827165438132867182717621652163406140605281328271652161409087654398328132803282717120 1 2 (75077520734961) box21110_8_gram37 box21110_8_gram38
private theorem box21110_8_gram36_checked : box21110_8_gram36.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box21110_8_gram36_run box21110_8_gram36_left_eq box21110_8_gram36_right_eq box21110_8_gram37_checked box21110_8_gram38_checked

private def box21110_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram35_right.bind (run row21110Orientation.signs 32 0xb486b175b584b064853281328671827176216140b48660528432813286718271654381328271634060528132827165438132827176216521634061406052654375328132827173207120))).map Grid.toRows)
private def box21110_8_gram39_run0 : Option (Grid 12) := box21110_8_gram39_run0Rows.map Grid.ofRows
private theorem box21110_8_gram39_run0_eq : (box21110_8_gram35_right.bind (run row21110Orientation.signs 32 0xb486b175b584b064853281328671827176216140b48660528432813286718271654381328271634060528132827165438132827176216521634061406052654375328132827173207120)) = box21110_8_gram39_run0 := by decide +kernel

private def box21110_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram39_run0.bind (run row21110Orientation.signs 5 0xb486b175b584b0648532))).map Grid.toRows)
private def box21110_8_gram39_run32 : Option (Grid 12) := box21110_8_gram39_run32Rows.map Grid.ofRows
private theorem box21110_8_gram39_run32_eq : (box21110_8_gram39_run0.bind (run row21110Orientation.signs 5 0xb486b175b584b0648532)) = box21110_8_gram39_run32 := by decide +kernel

private theorem box21110_8_gram39_run : box21110_8_gram35_right.bind (run row21110Orientation.signs 37 0xb486b175b584b064853281328671827176216140b48660528432813286718271654381328271634060528132827165438132827176216521634061406052654375328132827173207120) = box21110_8_gram39_run32 :=
  run_from_eq row21110Orientation.signs 32 5 0xb486b175b584b064853281328671827176216140b48660528432813286718271654381328271634060528132827165438132827176216521634061406052654375328132827173207120 box21110_8_gram39_run0_eq (box21110_8_gram39_run32_eq)

private def box21110_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram39_run32 0 0 1 2 (75077520734961) false).map Grid.toRows)
private def box21110_8_gram39_left : Option (Grid 12) := box21110_8_gram39_leftRows.map Grid.ofRows
private theorem box21110_8_gram39_left_eq : splitChild? row21110Orientation.signs box21110_8_gram39_run32 0 0 1 2 (75077520734961) false = box21110_8_gram39_left := by decide +kernel

private def box21110_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram39_run32 0 0 1 2 (75077520734961) true).map Grid.toRows)
private def box21110_8_gram39_right : Option (Grid 12) := box21110_8_gram39_rightRows.map Grid.ofRows
private theorem box21110_8_gram39_right_eq : splitChild? row21110Orientation.signs box21110_8_gram39_run32 0 0 1 2 (75077520734961) true = box21110_8_gram39_right := by decide +kernel

private def box21110_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram39_left.bind (run row21110Orientation.signs 32 0x42b6b48585b4b283b462b35285328432b2818271b261b386b186b1a5b485b175b584a154845385328432813286718271b76154314231762175215321712042103210))).map Grid.toRows)
private def box21110_8_gram40_run0 : Option (Grid 12) := box21110_8_gram40_run0Rows.map Grid.ofRows
private theorem box21110_8_gram40_run0_eq : (box21110_8_gram39_left.bind (run row21110Orientation.signs 32 0x42b6b48585b4b283b462b35285328432b2818271b261b386b186b1a5b485b175b584a154845385328432813286718271b76154314231762175215321712042103210)) = box21110_8_gram40_run0 := by decide +kernel

private def box21110_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram40_run0.bind (run row21110Orientation.signs 1 0x42b6))).map Grid.toRows)
private def box21110_8_gram40_run32 : Option (Grid 12) := box21110_8_gram40_run32Rows.map Grid.ofRows
private theorem box21110_8_gram40_run32_eq : (box21110_8_gram40_run0.bind (run row21110Orientation.signs 1 0x42b6)) = box21110_8_gram40_run32 := by decide +kernel

private theorem box21110_8_gram40_run : box21110_8_gram39_left.bind (run row21110Orientation.signs 33 0x42b6b48585b4b283b462b35285328432b2818271b261b386b186b1a5b485b175b584a154845385328432813286718271b76154314231762175215321712042103210) = box21110_8_gram40_run32 :=
  run_from_eq row21110Orientation.signs 32 1 0x42b6b48585b4b283b462b35285328432b2818271b261b386b186b1a5b485b175b584a154845385328432813286718271b76154314231762175215321712042103210 box21110_8_gram40_run0_eq (box21110_8_gram40_run32_eq)

def box21110_8_gram40 : Tree 12 := .close 33 0x42b6b48585b4b283b462b35285328432b2818271b261b386b186b1a5b485b175b584a154845385328432813286718271b76154314231762175215321712042103210
private theorem box21110_8_gram40_checked : box21110_8_gram40.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram40_run (by decide +kernel)

private def box21110_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram39_right.bind (run row21110Orientation.signs 32 0xb283b253b382b35282b1b2818271b261b1a5b584b384b184b460a1b8b1a5b584b184b084b164b05485328432813280328271a8518021b46061405410b084a854a1546052654285328432813280328271a45154314231652153215021712042103210))).map Grid.toRows)
private def box21110_8_gram41_run0 : Option (Grid 12) := box21110_8_gram41_run0Rows.map Grid.ofRows
private theorem box21110_8_gram41_run0_eq : (box21110_8_gram39_right.bind (run row21110Orientation.signs 32 0xb283b253b382b35282b1b2818271b261b1a5b584b384b184b460a1b8b1a5b584b184b084b164b05485328432813280328271a8518021b46061405410b084a854a1546052654285328432813280328271a45154314231652153215021712042103210)) = box21110_8_gram41_run0 := by decide +kernel

private def box21110_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram41_run0.bind (run row21110Orientation.signs 17 0xb283b253b382b35282b1b2818271b261b1a5b584b384b184b460a1b8b1a5b584b184))).map Grid.toRows)
private def box21110_8_gram41_run32 : Option (Grid 12) := box21110_8_gram41_run32Rows.map Grid.ofRows
private theorem box21110_8_gram41_run32_eq : (box21110_8_gram41_run0.bind (run row21110Orientation.signs 17 0xb283b253b382b35282b1b2818271b261b1a5b584b384b184b460a1b8b1a5b584b184)) = box21110_8_gram41_run32 := by decide +kernel

private theorem box21110_8_gram41_run : box21110_8_gram39_right.bind (run row21110Orientation.signs 49 0xb283b253b382b35282b1b2818271b261b1a5b584b384b184b460a1b8b1a5b584b184b084b164b05485328432813280328271a8518021b46061405410b084a854a1546052654285328432813280328271a45154314231652153215021712042103210) = box21110_8_gram41_run32 :=
  run_from_eq row21110Orientation.signs 32 17 0xb283b253b382b35282b1b2818271b261b1a5b584b384b184b460a1b8b1a5b584b184b084b164b05485328432813280328271a8518021b46061405410b084a854a1546052654285328432813280328271a45154314231652153215021712042103210 box21110_8_gram41_run0_eq (box21110_8_gram41_run32_eq)

def box21110_8_gram41 : Tree 12 := .close 49 0xb283b253b382b35282b1b2818271b261b1a5b584b384b184b460a1b8b1a5b584b184b084b164b05485328432813280328271a8518021b46061405410b084a854a1546052654285328432813280328271a45154314231652153215021712042103210
private theorem box21110_8_gram41_checked : box21110_8_gram41.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box21110_8_gram41_run (by decide +kernel)

def box21110_8_gram39 : Tree 12 := .split 37 0xb486b175b584b064853281328671827176216140b48660528432813286718271654381328271634060528132827165438132827176216521634061406052654375328132827173207120 1 2 (75077520734961) box21110_8_gram40 box21110_8_gram41
private theorem box21110_8_gram39_checked : box21110_8_gram39.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram39_run box21110_8_gram39_left_eq box21110_8_gram39_right_eq box21110_8_gram40_checked box21110_8_gram41_checked

def box21110_8_gram35 : Tree 12 := .split 4 0x9253423153213210 0 7 (197153268375297) box21110_8_gram36 box21110_8_gram39
private theorem box21110_8_gram35_checked : box21110_8_gram35.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram35_run box21110_8_gram35_left_eq box21110_8_gram35_right_eq box21110_8_gram36_checked box21110_8_gram39_checked

def box21110_8_gram33 : Tree 12 := .split 2 0x84538521 1 2 (67419924236921) box21110_8_gram34 box21110_8_gram35
private theorem box21110_8_gram33_checked : box21110_8_gram33.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram33_run box21110_8_gram33_left_eq box21110_8_gram33_right_eq box21110_8_gram34_checked box21110_8_gram35_checked

def box21110_8_gram23 : Tree 12 := .split 4 0x5410925353215021 0 7 (187193730449687) box21110_8_gram24 box21110_8_gram33
theorem box21110_8_gram23_checked : box21110_8_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box21110_8_gram23_run box21110_8_gram23_left_eq box21110_8_gram23_right_eq box21110_8_gram24_checked box21110_8_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
