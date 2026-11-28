module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.Bounds

/-! # Gram checks for row 21110 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram20_left.bind (run row21110Orientation.signs 1 0x9253))).map Grid.toRows)
private def box21110_7_gram21_run0 : Option (Grid 12) := box21110_7_gram21_run0Rows.map Grid.ofRows
private theorem box21110_7_gram21_run0_eq : (box21110_7_gram20_left.bind (run row21110Orientation.signs 1 0x9253)) = box21110_7_gram21_run0 := by decide +kernel

private theorem box21110_7_gram21_run : box21110_7_gram20_left.bind (run row21110Orientation.signs 1 0x9253) = box21110_7_gram21_run0 :=
  box21110_7_gram21_run0_eq

private def box21110_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram21_run0 0 0 0 7 (186816273498659) false).map Grid.toRows)
private def box21110_7_gram21_left : Option (Grid 12) := box21110_7_gram21_leftRows.map Grid.ofRows
private theorem box21110_7_gram21_left_eq : splitChild? row21110Orientation.signs box21110_7_gram21_run0 0 0 0 7 (186816273498659) false = box21110_7_gram21_left := by decide +kernel

private def box21110_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram21_run0 0 0 0 7 (186816273498659) true).map Grid.toRows)
private def box21110_7_gram21_right : Option (Grid 12) := box21110_7_gram21_rightRows.map Grid.ofRows
private theorem box21110_7_gram21_right_eq : splitChild? row21110Orientation.signs box21110_7_gram21_run0 0 0 0 7 (186816273498659) true = box21110_7_gram21_right := by decide +kernel

private theorem box21110_7_gram22_run : box21110_7_gram21_left.bind (run row21110Orientation.signs 0 0x0) = box21110_7_gram21_left :=
  run_from_zero row21110Orientation.signs 0 box21110_7_gram21_left

private def box21110_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram21_left 0 0 1 2 (66585502687715) false).map Grid.toRows)
private def box21110_7_gram22_left : Option (Grid 12) := box21110_7_gram22_leftRows.map Grid.ofRows
private theorem box21110_7_gram22_left_eq : splitChild? row21110Orientation.signs box21110_7_gram21_left 0 0 1 2 (66585502687715) false = box21110_7_gram22_left := by decide +kernel

private def box21110_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram21_left 0 0 1 2 (66585502687715) true).map Grid.toRows)
private def box21110_7_gram22_right : Option (Grid 12) := box21110_7_gram22_rightRows.map Grid.ofRows
private theorem box21110_7_gram22_right_eq : splitChild? row21110Orientation.signs box21110_7_gram21_left 0 0 1 2 (66585502687715) true = box21110_7_gram22_right := by decide +kernel

private def box21110_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram22_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_7_gram23_run0 : Option (Grid 12) := box21110_7_gram23_run0Rows.map Grid.ofRows
private theorem box21110_7_gram23_run0_eq : (box21110_7_gram22_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_7_gram23_run0 := by decide +kernel

private theorem box21110_7_gram23_run : box21110_7_gram22_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_7_gram23_run0 :=
  box21110_7_gram23_run0_eq

def box21110_7_gram23 : Tree 12 := .close 2 0x31203251
private theorem box21110_7_gram23_checked : box21110_7_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram23_run (by decide +kernel)

private def box21110_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram22_right.bind (run row21110Orientation.signs 11 0xa051a1549054a4515410964242315321502142103210))).map Grid.toRows)
private def box21110_7_gram24_run0 : Option (Grid 12) := box21110_7_gram24_run0Rows.map Grid.ofRows
private theorem box21110_7_gram24_run0_eq : (box21110_7_gram22_right.bind (run row21110Orientation.signs 11 0xa051a1549054a4515410964242315321502142103210)) = box21110_7_gram24_run0 := by decide +kernel

private theorem box21110_7_gram24_run : box21110_7_gram22_right.bind (run row21110Orientation.signs 11 0xa051a1549054a4515410964242315321502142103210) = box21110_7_gram24_run0 :=
  box21110_7_gram24_run0_eq

private def box21110_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram24_run0 0 0 0 7 (176852725051001) false).map Grid.toRows)
private def box21110_7_gram24_left : Option (Grid 12) := box21110_7_gram24_leftRows.map Grid.ofRows
private theorem box21110_7_gram24_left_eq : splitChild? row21110Orientation.signs box21110_7_gram24_run0 0 0 0 7 (176852725051001) false = box21110_7_gram24_left := by decide +kernel

private def box21110_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram24_run0 0 0 0 7 (176852725051001) true).map Grid.toRows)
private def box21110_7_gram24_right : Option (Grid 12) := box21110_7_gram24_rightRows.map Grid.ofRows
private theorem box21110_7_gram24_right_eq : splitChild? row21110Orientation.signs box21110_7_gram24_run0 0 0 0 7 (176852725051001) true = box21110_7_gram24_right := by decide +kernel

private def box21110_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram24_left.bind (run row21110Orientation.signs 20 0x96409076964090769640907676219640605265436340605265436340614060528453654385327120))).map Grid.toRows)
private def box21110_7_gram25_run0 : Option (Grid 12) := box21110_7_gram25_run0Rows.map Grid.ofRows
private theorem box21110_7_gram25_run0_eq : (box21110_7_gram24_left.bind (run row21110Orientation.signs 20 0x96409076964090769640907676219640605265436340605265436340614060528453654385327120)) = box21110_7_gram25_run0 := by decide +kernel

private theorem box21110_7_gram25_run : box21110_7_gram24_left.bind (run row21110Orientation.signs 20 0x96409076964090769640907676219640605265436340605265436340614060528453654385327120) = box21110_7_gram25_run0 :=
  box21110_7_gram25_run0_eq

private def box21110_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram25_run0 0 0 1 2 (74274813840420) false).map Grid.toRows)
private def box21110_7_gram25_left : Option (Grid 12) := box21110_7_gram25_leftRows.map Grid.ofRows
private theorem box21110_7_gram25_left_eq : splitChild? row21110Orientation.signs box21110_7_gram25_run0 0 0 1 2 (74274813840420) false = box21110_7_gram25_left := by decide +kernel

private def box21110_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram25_run0 0 0 1 2 (74274813840420) true).map Grid.toRows)
private def box21110_7_gram25_right : Option (Grid 12) := box21110_7_gram25_rightRows.map Grid.ofRows
private theorem box21110_7_gram25_right_eq : splitChild? row21110Orientation.signs box21110_7_gram25_run0 0 0 1 2 (74274813840420) true = box21110_7_gram25_right := by decide +kernel

private def box21110_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram25_left.bind (run row21110Orientation.signs 32 0x84b6b4a5b5848453853286718271a490b4869076a054845385328132867182717621a490964061409076a0546052654281328271a4515431423176215321502171203210))).map Grid.toRows)
private def box21110_7_gram26_run0 : Option (Grid 12) := box21110_7_gram26_run0Rows.map Grid.ofRows
private theorem box21110_7_gram26_run0_eq : (box21110_7_gram25_left.bind (run row21110Orientation.signs 32 0x84b6b4a5b5848453853286718271a490b4869076a054845385328132867182717621a490964061409076a0546052654281328271a4515431423176215321502171203210)) = box21110_7_gram26_run0 := by decide +kernel

private def box21110_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram26_run0.bind (run row21110Orientation.signs 2 0x84b6b4a5))).map Grid.toRows)
private def box21110_7_gram26_run32 : Option (Grid 12) := box21110_7_gram26_run32Rows.map Grid.ofRows
private theorem box21110_7_gram26_run32_eq : (box21110_7_gram26_run0.bind (run row21110Orientation.signs 2 0x84b6b4a5)) = box21110_7_gram26_run32 := by decide +kernel

private theorem box21110_7_gram26_run : box21110_7_gram25_left.bind (run row21110Orientation.signs 34 0x84b6b4a5b5848453853286718271a490b4869076a054845385328132867182717621a490964061409076a0546052654281328271a4515431423176215321502171203210) = box21110_7_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 2 0x84b6b4a5b5848453853286718271a490b4869076a054845385328132867182717621a490964061409076a0546052654281328271a4515431423176215321502171203210 box21110_7_gram26_run0_eq (box21110_7_gram26_run32_eq)

def box21110_7_gram26 : Tree 12 := .close 34 0x84b6b4a5b5848453853286718271a490b4869076a054845385328132867182717621a490964061409076a0546052654281328271a4515431423176215321502171203210
private theorem box21110_7_gram26_checked : box21110_7_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram26_run (by decide +kernel)

private def box21110_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram25_right.bind (run row21110Orientation.signs 32 0xa8b6a854a690a49086baa6b8a8b6a854a0548532843286718271a690a49096409076a0547621a4909640614054109076a05460526542a05176215021712042103210))).map Grid.toRows)
private def box21110_7_gram27_run0 : Option (Grid 12) := box21110_7_gram27_run0Rows.map Grid.ofRows
private theorem box21110_7_gram27_run0_eq : (box21110_7_gram25_right.bind (run row21110Orientation.signs 32 0xa8b6a854a690a49086baa6b8a8b6a854a0548532843286718271a690a49096409076a0547621a4909640614054109076a05460526542a05176215021712042103210)) = box21110_7_gram27_run0 := by decide +kernel

private def box21110_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram27_run0.bind (run row21110Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box21110_7_gram27_run32 : Option (Grid 12) := box21110_7_gram27_run32Rows.map Grid.ofRows
private theorem box21110_7_gram27_run32_eq : (box21110_7_gram27_run0.bind (run row21110Orientation.signs 1 0xa8b6)) = box21110_7_gram27_run32 := by decide +kernel

private theorem box21110_7_gram27_run : box21110_7_gram25_right.bind (run row21110Orientation.signs 33 0xa8b6a854a690a49086baa6b8a8b6a854a0548532843286718271a690a49096409076a0547621a4909640614054109076a05460526542a05176215021712042103210) = box21110_7_gram27_run32 :=
  run_from_eq row21110Orientation.signs 32 1 0xa8b6a854a690a49086baa6b8a8b6a854a0548532843286718271a690a49096409076a0547621a4909640614054109076a05460526542a05176215021712042103210 box21110_7_gram27_run0_eq (box21110_7_gram27_run32_eq)

def box21110_7_gram27 : Tree 12 := .close 33 0xa8b6a854a690a49086baa6b8a8b6a854a0548532843286718271a690a49096409076a0547621a4909640614054109076a05460526542a05176215021712042103210
private theorem box21110_7_gram27_checked : box21110_7_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box21110_7_gram27_run (by decide +kernel)

def box21110_7_gram25 : Tree 12 := .split 20 0x96409076964090769640907676219640605265436340605265436340614060528453654385327120 1 2 (74274813840420) box21110_7_gram26 box21110_7_gram27
private theorem box21110_7_gram25_checked : box21110_7_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box21110_7_gram25_run box21110_7_gram25_left_eq box21110_7_gram25_right_eq box21110_7_gram26_checked box21110_7_gram27_checked

private def box21110_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram24_right.bind (run row21110Orientation.signs 29 0x90769640907696409076964090768132827196409076964090767621964061406052654381328271634060526543813282716340605265437120))).map Grid.toRows)
private def box21110_7_gram28_run0 : Option (Grid 12) := box21110_7_gram28_run0Rows.map Grid.ofRows
private theorem box21110_7_gram28_run0_eq : (box21110_7_gram24_right.bind (run row21110Orientation.signs 29 0x90769640907696409076964090768132827196409076964090767621964061406052654381328271634060526543813282716340605265437120)) = box21110_7_gram28_run0 := by decide +kernel

private theorem box21110_7_gram28_run : box21110_7_gram24_right.bind (run row21110Orientation.signs 29 0x90769640907696409076964090768132827196409076964090767621964061406052654381328271634060526543813282716340605265437120) = box21110_7_gram28_run0 :=
  box21110_7_gram28_run0_eq

private def box21110_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram28_run0 0 0 1 2 (74274813840420) false).map Grid.toRows)
private def box21110_7_gram28_left : Option (Grid 12) := box21110_7_gram28_leftRows.map Grid.ofRows
private theorem box21110_7_gram28_left_eq : splitChild? row21110Orientation.signs box21110_7_gram28_run0 0 0 1 2 (74274813840420) false = box21110_7_gram28_left := by decide +kernel

private def box21110_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram28_run0 0 0 1 2 (74274813840420) true).map Grid.toRows)
private def box21110_7_gram28_right : Option (Grid 12) := box21110_7_gram28_rightRows.map Grid.ofRows
private theorem box21110_7_gram28_right_eq : splitChild? row21110Orientation.signs box21110_7_gram28_run0 0 0 1 2 (74274813840420) true = box21110_7_gram28_right := by decide +kernel

private def box21110_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram28_left.bind (run row21110Orientation.signs 32 0x40b6b076b4a5b5a4b584b084b054b781a490b4609076b1a5b584b084b064a154a0548453605285328132827176218021a490964061405410b4869076a054845365436352605265428532813286718271a4515431423176215321502171203210))).map Grid.toRows)
private def box21110_7_gram29_run0 : Option (Grid 12) := box21110_7_gram29_run0Rows.map Grid.ofRows
private theorem box21110_7_gram29_run0_eq : (box21110_7_gram28_left.bind (run row21110Orientation.signs 32 0x40b6b076b4a5b5a4b584b084b054b781a490b4609076b1a5b584b084b064a154a0548453605285328132827176218021a490964061405410b4869076a054845365436352605265428532813286718271a4515431423176215321502171203210)) = box21110_7_gram29_run0 := by decide +kernel

private def box21110_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram29_run0.bind (run row21110Orientation.signs 16 0x40b6b076b4a5b5a4b584b084b054b781a490b4609076b1a5b584b084b064a154))).map Grid.toRows)
private def box21110_7_gram29_run32 : Option (Grid 12) := box21110_7_gram29_run32Rows.map Grid.ofRows
private theorem box21110_7_gram29_run32_eq : (box21110_7_gram29_run0.bind (run row21110Orientation.signs 16 0x40b6b076b4a5b5a4b584b084b054b781a490b4609076b1a5b584b084b064a154)) = box21110_7_gram29_run32 := by decide +kernel

private theorem box21110_7_gram29_run : box21110_7_gram28_left.bind (run row21110Orientation.signs 48 0x40b6b076b4a5b5a4b584b084b054b781a490b4609076b1a5b584b084b064a154a0548453605285328132827176218021a490964061405410b4869076a054845365436352605265428532813286718271a4515431423176215321502171203210) = box21110_7_gram29_run32 :=
  run_from_eq row21110Orientation.signs 32 16 0x40b6b076b4a5b5a4b584b084b054b781a490b4609076b1a5b584b084b064a154a0548453605285328132827176218021a490964061405410b4869076a054845365436352605265428532813286718271a4515431423176215321502171203210 box21110_7_gram29_run0_eq (box21110_7_gram29_run32_eq)

def box21110_7_gram29 : Tree 12 := .close 48 0x40b6b076b4a5b5a4b584b084b054b781a490b4609076b1a5b584b084b064a154a0548453605285328132827176218021a490964061405410b4869076a054845365436352605265428532813286718271a4515431423176215321502171203210
private theorem box21110_7_gram29_checked : box21110_7_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram29_run (by decide +kernel)

private def box21110_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram28_right.bind (run row21110Orientation.signs 32 0xb094b06460727681b9a0b4a0a490b46086baa6b8a8b69076b084a854b054a0548532843281328032867182718021a690a490b4609640a6b89076b584b084b064a854a05485328432813280328671827176218021a490964061405410b4869076a054605265428432813286718271a451a051543142317621532150219640712042103210))).map Grid.toRows)
private def box21110_7_gram30_run0 : Option (Grid 12) := box21110_7_gram30_run0Rows.map Grid.ofRows
private theorem box21110_7_gram30_run0_eq : (box21110_7_gram28_right.bind (run row21110Orientation.signs 32 0xb094b06460727681b9a0b4a0a490b46086baa6b8a8b69076b084a854b054a0548532843281328032867182718021a690a490b4609640a6b89076b584b084b064a854a05485328432813280328671827176218021a490964061405410b4869076a054605265428432813286718271a451a051543142317621532150219640712042103210)) = box21110_7_gram30_run0 := by decide +kernel

private def box21110_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram30_run0.bind (run row21110Orientation.signs 32 0xb094b06460727681b9a0b4a0a490b46086baa6b8a8b69076b084a854b054a0548532843281328032867182718021a690a490b4609640a6b89076b584b084b064a854a054))).map Grid.toRows)
private def box21110_7_gram30_run32 : Option (Grid 12) := box21110_7_gram30_run32Rows.map Grid.ofRows
private theorem box21110_7_gram30_run32_eq : (box21110_7_gram30_run0.bind (run row21110Orientation.signs 32 0xb094b06460727681b9a0b4a0a490b46086baa6b8a8b69076b084a854b054a0548532843281328032867182718021a690a490b4609640a6b89076b584b084b064a854a054)) = box21110_7_gram30_run32 := by decide +kernel

private def box21110_7_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram30_run32.bind (run row21110Orientation.signs 2 0xb094b064))).map Grid.toRows)
private def box21110_7_gram30_run64 : Option (Grid 12) := box21110_7_gram30_run64Rows.map Grid.ofRows
private theorem box21110_7_gram30_run64_eq : (box21110_7_gram30_run32.bind (run row21110Orientation.signs 2 0xb094b064)) = box21110_7_gram30_run64 := by decide +kernel

private theorem box21110_7_gram30_run : box21110_7_gram28_right.bind (run row21110Orientation.signs 66 0xb094b06460727681b9a0b4a0a490b46086baa6b8a8b69076b084a854b054a0548532843281328032867182718021a690a490b4609640a6b89076b584b084b064a854a05485328432813280328671827176218021a490964061405410b4869076a054605265428432813286718271a451a051543142317621532150219640712042103210) = box21110_7_gram30_run64 :=
  run_from_eq row21110Orientation.signs 32 34 0xb094b06460727681b9a0b4a0a490b46086baa6b8a8b69076b084a854b054a0548532843281328032867182718021a690a490b4609640a6b89076b584b084b064a854a05485328432813280328671827176218021a490964061405410b4869076a054605265428432813286718271a451a051543142317621532150219640712042103210 box21110_7_gram30_run0_eq (run_from_eq row21110Orientation.signs 32 2 0xb094b06460727681b9a0b4a0a490b46086baa6b8a8b69076b084a854b054a0548532843281328032867182718021a690a490b4609640a6b89076b584b084b064a854a054 box21110_7_gram30_run32_eq (box21110_7_gram30_run64_eq))

def box21110_7_gram30 : Tree 12 := .close 66 0xb094b06460727681b9a0b4a0a490b46086baa6b8a8b69076b084a854b054a0548532843281328032867182718021a690a490b4609640a6b89076b584b084b064a854a05485328432813280328671827176218021a490964061405410b4869076a054605265428432813286718271a451a051543142317621532150219640712042103210
private theorem box21110_7_gram30_checked : box21110_7_gram30.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box21110_7_gram30_run (by decide +kernel)

def box21110_7_gram28 : Tree 12 := .split 29 0x90769640907696409076964090768132827196409076964090767621964061406052654381328271634060526543813282716340605265437120 1 2 (74274813840420) box21110_7_gram29 box21110_7_gram30
private theorem box21110_7_gram28_checked : box21110_7_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram28_run box21110_7_gram28_left_eq box21110_7_gram28_right_eq box21110_7_gram29_checked box21110_7_gram30_checked

def box21110_7_gram24 : Tree 12 := .split 11 0xa051a1549054a4515410964242315321502142103210 0 7 (176852725051001) box21110_7_gram25 box21110_7_gram28
private theorem box21110_7_gram24_checked : box21110_7_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram24_run box21110_7_gram24_left_eq box21110_7_gram24_right_eq box21110_7_gram25_checked box21110_7_gram28_checked

def box21110_7_gram22 : Tree 12 := .split 0 0x0 1 2 (66585502687715) box21110_7_gram23 box21110_7_gram24
private theorem box21110_7_gram22_checked : box21110_7_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box21110_7_gram22_run box21110_7_gram22_left_eq box21110_7_gram22_right_eq box21110_7_gram23_checked box21110_7_gram24_checked

private theorem box21110_7_gram31_run : box21110_7_gram21_right.bind (run row21110Orientation.signs 0 0x0) = box21110_7_gram21_right :=
  run_from_zero row21110Orientation.signs 0 box21110_7_gram21_right

private def box21110_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram21_right 0 0 1 2 (66585502687715) false).map Grid.toRows)
private def box21110_7_gram31_left : Option (Grid 12) := box21110_7_gram31_leftRows.map Grid.ofRows
private theorem box21110_7_gram31_left_eq : splitChild? row21110Orientation.signs box21110_7_gram21_right 0 0 1 2 (66585502687715) false = box21110_7_gram31_left := by decide +kernel

private def box21110_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram21_right 0 0 1 2 (66585502687715) true).map Grid.toRows)
private def box21110_7_gram31_right : Option (Grid 12) := box21110_7_gram31_rightRows.map Grid.ofRows
private theorem box21110_7_gram31_right_eq : splitChild? row21110Orientation.signs box21110_7_gram21_right 0 0 1 2 (66585502687715) true = box21110_7_gram31_right := by decide +kernel

private def box21110_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram31_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_7_gram32_run0 : Option (Grid 12) := box21110_7_gram32_run0Rows.map Grid.ofRows
private theorem box21110_7_gram32_run0_eq : (box21110_7_gram31_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_7_gram32_run0 := by decide +kernel

private theorem box21110_7_gram32_run : box21110_7_gram31_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_7_gram32_run0 :=
  box21110_7_gram32_run0_eq

def box21110_7_gram32 : Tree 12 := .close 2 0x31203251
private theorem box21110_7_gram32_checked : box21110_7_gram32.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram32_run (by decide +kernel)

private def box21110_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram31_right.bind (run row21110Orientation.signs 5 0x54104231532150213210))).map Grid.toRows)
private def box21110_7_gram33_run0 : Option (Grid 12) := box21110_7_gram33_run0Rows.map Grid.ofRows
private theorem box21110_7_gram33_run0_eq : (box21110_7_gram31_right.bind (run row21110Orientation.signs 5 0x54104231532150213210)) = box21110_7_gram33_run0 := by decide +kernel

private theorem box21110_7_gram33_run : box21110_7_gram31_right.bind (run row21110Orientation.signs 5 0x54104231532150213210) = box21110_7_gram33_run0 :=
  box21110_7_gram33_run0_eq

private def box21110_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram33_run0 0 0 0 7 (196779821946317) false).map Grid.toRows)
private def box21110_7_gram33_left : Option (Grid 12) := box21110_7_gram33_leftRows.map Grid.ofRows
private theorem box21110_7_gram33_left_eq : splitChild? row21110Orientation.signs box21110_7_gram33_run0 0 0 0 7 (196779821946317) false = box21110_7_gram33_left := by decide +kernel

private def box21110_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram33_run0 0 0 0 7 (196779821946317) true).map Grid.toRows)
private def box21110_7_gram33_right : Option (Grid 12) := box21110_7_gram33_rightRows.map Grid.ofRows
private theorem box21110_7_gram33_right_eq : splitChild? row21110Orientation.signs box21110_7_gram33_run0 0 0 0 7 (196779821946317) true = box21110_7_gram33_right := by decide +kernel

private def box21110_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram33_left.bind (run row21110Orientation.signs 25 0xb486b064867176216140b4866052843281328671827165438132827176216340614060529087654398328132803282717120))).map Grid.toRows)
private def box21110_7_gram34_run0 : Option (Grid 12) := box21110_7_gram34_run0Rows.map Grid.ofRows
private theorem box21110_7_gram34_run0_eq : (box21110_7_gram33_left.bind (run row21110Orientation.signs 25 0xb486b064867176216140b4866052843281328671827165438132827176216340614060529087654398328132803282717120)) = box21110_7_gram34_run0 := by decide +kernel

private theorem box21110_7_gram34_run : box21110_7_gram33_left.bind (run row21110Orientation.signs 25 0xb486b064867176216140b4866052843281328671827165438132827176216340614060529087654398328132803282717120) = box21110_7_gram34_run0 :=
  box21110_7_gram34_run0_eq

private def box21110_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram34_run0 0 0 1 2 (74274813840420) false).map Grid.toRows)
private def box21110_7_gram34_left : Option (Grid 12) := box21110_7_gram34_leftRows.map Grid.ofRows
private theorem box21110_7_gram34_left_eq : splitChild? row21110Orientation.signs box21110_7_gram34_run0 0 0 1 2 (74274813840420) false = box21110_7_gram34_left := by decide +kernel

private def box21110_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram34_run0 0 0 1 2 (74274813840420) true).map Grid.toRows)
private def box21110_7_gram34_right : Option (Grid 12) := box21110_7_gram34_rightRows.map Grid.ofRows
private theorem box21110_7_gram34_right_eq : splitChild? row21110Orientation.signs box21110_7_gram34_run0 0 0 1 2 (74274813840420) true = box21110_7_gram34_right := by decide +kernel

private def box21110_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram34_left.bind (run row21110Orientation.signs 32 0x759495a3a3b2b382b2818271b261a351a3216140a1b8b386b176b1a5b584a154a2536352605285328432813286b1b781867182715410b486b1a5a385a265b584a854a354a1548453745365436352654285327532813286718271a45154314231762173215321502171203210))).map Grid.toRows)
private def box21110_7_gram35_run0 : Option (Grid 12) := box21110_7_gram35_run0Rows.map Grid.ofRows
private theorem box21110_7_gram35_run0_eq : (box21110_7_gram34_left.bind (run row21110Orientation.signs 32 0x759495a3a3b2b382b2818271b261a351a3216140a1b8b386b176b1a5b584a154a2536352605285328432813286b1b781867182715410b486b1a5a385a265b584a854a354a1548453745365436352654285327532813286718271a45154314231762173215321502171203210)) = box21110_7_gram35_run0 := by decide +kernel

private def box21110_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram35_run0.bind (run row21110Orientation.signs 22 0x759495a3a3b2b382b2818271b261a351a3216140a1b8b386b176b1a5b584a154a25363526052853284328132))).map Grid.toRows)
private def box21110_7_gram35_run32 : Option (Grid 12) := box21110_7_gram35_run32Rows.map Grid.ofRows
private theorem box21110_7_gram35_run32_eq : (box21110_7_gram35_run0.bind (run row21110Orientation.signs 22 0x759495a3a3b2b382b2818271b261a351a3216140a1b8b386b176b1a5b584a154a25363526052853284328132)) = box21110_7_gram35_run32 := by decide +kernel

private theorem box21110_7_gram35_run : box21110_7_gram34_left.bind (run row21110Orientation.signs 54 0x759495a3a3b2b382b2818271b261a351a3216140a1b8b386b176b1a5b584a154a2536352605285328432813286b1b781867182715410b486b1a5a385a265b584a854a354a1548453745365436352654285327532813286718271a45154314231762173215321502171203210) = box21110_7_gram35_run32 :=
  run_from_eq row21110Orientation.signs 32 22 0x759495a3a3b2b382b2818271b261a351a3216140a1b8b386b176b1a5b584a154a2536352605285328432813286b1b781867182715410b486b1a5a385a265b584a854a354a1548453745365436352654285327532813286718271a45154314231762173215321502171203210 box21110_7_gram35_run0_eq (box21110_7_gram35_run32_eq)

def box21110_7_gram35 : Tree 12 := .close 54 0x759495a3a3b2b382b2818271b261a351a3216140a1b8b386b176b1a5b584a154a2536352605285328432813286b1b781867182715410b486b1a5a385a265b584a854a354a1548453745365436352654285327532813286718271a45154314231762173215321502171203210
private theorem box21110_7_gram35_checked : box21110_7_gram35.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram35_run (by decide +kernel)

private def box21110_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram34_right.bind (run row21110Orientation.signs 32 0x75947453549095ba9087b9a5b58498328532843282719841b960b4609640954091409087b084b054983284328132803282719841b46054109176b584b084927392536052654285327532843281328032827142317621652173215321502196409240712042103210))).map Grid.toRows)
private def box21110_7_gram36_run0 : Option (Grid 12) := box21110_7_gram36_run0Rows.map Grid.ofRows
private theorem box21110_7_gram36_run0_eq : (box21110_7_gram34_right.bind (run row21110Orientation.signs 32 0x75947453549095ba9087b9a5b58498328532843282719841b960b4609640954091409087b084b054983284328132803282719841b46054109176b584b084927392536052654285327532843281328032827142317621652173215321502196409240712042103210)) = box21110_7_gram36_run0 := by decide +kernel

private def box21110_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram36_run0.bind (run row21110Orientation.signs 20 0x75947453549095ba9087b9a5b58498328532843282719841b960b4609640954091409087b084b054))).map Grid.toRows)
private def box21110_7_gram36_run32 : Option (Grid 12) := box21110_7_gram36_run32Rows.map Grid.ofRows
private theorem box21110_7_gram36_run32_eq : (box21110_7_gram36_run0.bind (run row21110Orientation.signs 20 0x75947453549095ba9087b9a5b58498328532843282719841b960b4609640954091409087b084b054)) = box21110_7_gram36_run32 := by decide +kernel

private theorem box21110_7_gram36_run : box21110_7_gram34_right.bind (run row21110Orientation.signs 52 0x75947453549095ba9087b9a5b58498328532843282719841b960b4609640954091409087b084b054983284328132803282719841b46054109176b584b084927392536052654285327532843281328032827142317621652173215321502196409240712042103210) = box21110_7_gram36_run32 :=
  run_from_eq row21110Orientation.signs 32 20 0x75947453549095ba9087b9a5b58498328532843282719841b960b4609640954091409087b084b054983284328132803282719841b46054109176b584b084927392536052654285327532843281328032827142317621652173215321502196409240712042103210 box21110_7_gram36_run0_eq (box21110_7_gram36_run32_eq)

def box21110_7_gram36 : Tree 12 := .close 52 0x75947453549095ba9087b9a5b58498328532843282719841b960b4609640954091409087b084b054983284328132803282719841b46054109176b584b084927392536052654285327532843281328032827142317621652173215321502196409240712042103210
private theorem box21110_7_gram36_checked : box21110_7_gram36.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box21110_7_gram36_run (by decide +kernel)

def box21110_7_gram34 : Tree 12 := .split 25 0xb486b064867176216140b4866052843281328671827165438132827176216340614060529087654398328132803282717120 1 2 (74274813840420) box21110_7_gram35 box21110_7_gram36
private theorem box21110_7_gram34_checked : box21110_7_gram34.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box21110_7_gram34_run box21110_7_gram34_left_eq box21110_7_gram34_right_eq box21110_7_gram35_checked box21110_7_gram36_checked

private def box21110_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram33_right.bind (run row21110Orientation.signs 22 0xb064b48684328132867182717621614060528132827165438132827163406052813282716543813282717120))).map Grid.toRows)
private def box21110_7_gram37_run0 : Option (Grid 12) := box21110_7_gram37_run0Rows.map Grid.ofRows
private theorem box21110_7_gram37_run0_eq : (box21110_7_gram33_right.bind (run row21110Orientation.signs 22 0xb064b48684328132867182717621614060528132827165438132827163406052813282716543813282717120)) = box21110_7_gram37_run0 := by decide +kernel

private theorem box21110_7_gram37_run : box21110_7_gram33_right.bind (run row21110Orientation.signs 22 0xb064b48684328132867182717621614060528132827165438132827163406052813282716543813282717120) = box21110_7_gram37_run0 :=
  box21110_7_gram37_run0_eq

private def box21110_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram37_run0 0 0 1 2 (74274813840420) false).map Grid.toRows)
private def box21110_7_gram37_left : Option (Grid 12) := box21110_7_gram37_leftRows.map Grid.ofRows
private theorem box21110_7_gram37_left_eq : splitChild? row21110Orientation.signs box21110_7_gram37_run0 0 0 1 2 (74274813840420) false = box21110_7_gram37_left := by decide +kernel

private def box21110_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram37_run0 0 0 1 2 (74274813840420) true).map Grid.toRows)
private def box21110_7_gram37_right : Option (Grid 12) := box21110_7_gram37_rightRows.map Grid.ofRows
private theorem box21110_7_gram37_right_eq : splitChild? row21110Orientation.signs box21110_7_gram37_run0 0 0 1 2 (74274813840420) true = box21110_7_gram37_right := by decide +kernel

private def box21110_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram37_left.bind (run row21110Orientation.signs 32 0x84b5b584b4628532b2818271b2616140541084b6b186b1a5b485b175b584a15484536052654285328432813286718271a451543142317621752153215021712042103210))).map Grid.toRows)
private def box21110_7_gram38_run0 : Option (Grid 12) := box21110_7_gram38_run0Rows.map Grid.ofRows
private theorem box21110_7_gram38_run0_eq : (box21110_7_gram37_left.bind (run row21110Orientation.signs 32 0x84b5b584b4628532b2818271b2616140541084b6b186b1a5b485b175b584a15484536052654285328432813286718271a451543142317621752153215021712042103210)) = box21110_7_gram38_run0 := by decide +kernel

private def box21110_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram38_run0.bind (run row21110Orientation.signs 2 0x84b5b584))).map Grid.toRows)
private def box21110_7_gram38_run32 : Option (Grid 12) := box21110_7_gram38_run32Rows.map Grid.ofRows
private theorem box21110_7_gram38_run32_eq : (box21110_7_gram38_run0.bind (run row21110Orientation.signs 2 0x84b5b584)) = box21110_7_gram38_run32 := by decide +kernel

private theorem box21110_7_gram38_run : box21110_7_gram37_left.bind (run row21110Orientation.signs 34 0x84b5b584b4628532b2818271b2616140541084b6b186b1a5b485b175b584a15484536052654285328432813286718271a451543142317621752153215021712042103210) = box21110_7_gram38_run32 :=
  run_from_eq row21110Orientation.signs 32 2 0x84b5b584b4628532b2818271b2616140541084b6b186b1a5b485b175b584a15484536052654285328432813286718271a451543142317621752153215021712042103210 box21110_7_gram38_run0_eq (box21110_7_gram38_run32_eq)

def box21110_7_gram38 : Tree 12 := .close 34 0x84b5b584b4628532b2818271b2616140541084b6b186b1a5b485b175b584a15484536052654285328432813286718271a451543142317621752153215021712042103210
private theorem box21110_7_gram38_checked : box21110_7_gram38.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram38_run (by decide +kernel)

private def box21110_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram37_right.bind (run row21110Orientation.signs 32 0x42b6b48585b4b283b352b3428532b2818271b261b460b1a5b48585b4b584b184b084a154b0548532843281328271a451b4605410b175b584b08460526542853275328432802150217320712042103210))).map Grid.toRows)
private def box21110_7_gram39_run0 : Option (Grid 12) := box21110_7_gram39_run0Rows.map Grid.ofRows
private theorem box21110_7_gram39_run0_eq : (box21110_7_gram37_right.bind (run row21110Orientation.signs 32 0x42b6b48585b4b283b352b3428532b2818271b261b460b1a5b48585b4b584b184b084a154b0548532843281328271a451b4605410b175b584b08460526542853275328432802150217320712042103210)) = box21110_7_gram39_run0 := by decide +kernel

private def box21110_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram39_run0.bind (run row21110Orientation.signs 8 0x42b6b48585b4b283b352b3428532b281))).map Grid.toRows)
private def box21110_7_gram39_run32 : Option (Grid 12) := box21110_7_gram39_run32Rows.map Grid.ofRows
private theorem box21110_7_gram39_run32_eq : (box21110_7_gram39_run0.bind (run row21110Orientation.signs 8 0x42b6b48585b4b283b352b3428532b281)) = box21110_7_gram39_run32 := by decide +kernel

private theorem box21110_7_gram39_run : box21110_7_gram37_right.bind (run row21110Orientation.signs 40 0x42b6b48585b4b283b352b3428532b2818271b261b460b1a5b48585b4b584b184b084a154b0548532843281328271a451b4605410b175b584b08460526542853275328432802150217320712042103210) = box21110_7_gram39_run32 :=
  run_from_eq row21110Orientation.signs 32 8 0x42b6b48585b4b283b352b3428532b2818271b261b460b1a5b48585b4b584b184b084a154b0548532843281328271a451b4605410b175b584b08460526542853275328432802150217320712042103210 box21110_7_gram39_run0_eq (box21110_7_gram39_run32_eq)

def box21110_7_gram39 : Tree 12 := .close 40 0x42b6b48585b4b283b352b3428532b2818271b261b460b1a5b48585b4b584b184b084a154b0548532843281328271a451b4605410b175b584b08460526542853275328432802150217320712042103210
private theorem box21110_7_gram39_checked : box21110_7_gram39.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box21110_7_gram39_run (by decide +kernel)

def box21110_7_gram37 : Tree 12 := .split 22 0xb064b48684328132867182717621614060528132827165438132827163406052813282716543813282717120 1 2 (74274813840420) box21110_7_gram38 box21110_7_gram39
private theorem box21110_7_gram37_checked : box21110_7_gram37.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram37_run box21110_7_gram37_left_eq box21110_7_gram37_right_eq box21110_7_gram38_checked box21110_7_gram39_checked

def box21110_7_gram33 : Tree 12 := .split 5 0x54104231532150213210 0 7 (196779821946317) box21110_7_gram34 box21110_7_gram37
private theorem box21110_7_gram33_checked : box21110_7_gram33.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram33_run box21110_7_gram33_left_eq box21110_7_gram33_right_eq box21110_7_gram34_checked box21110_7_gram37_checked

def box21110_7_gram31 : Tree 12 := .split 0 0x0 1 2 (66585502687715) box21110_7_gram32 box21110_7_gram33
private theorem box21110_7_gram31_checked : box21110_7_gram31.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram31_run box21110_7_gram31_left_eq box21110_7_gram31_right_eq box21110_7_gram32_checked box21110_7_gram33_checked

def box21110_7_gram21 : Tree 12 := .split 1 0x9253 0 7 (186816273498659) box21110_7_gram22 box21110_7_gram31
theorem box21110_7_gram21_checked : box21110_7_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box21110_7_gram21_run box21110_7_gram21_left_eq box21110_7_gram21_right_eq box21110_7_gram22_checked box21110_7_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
