module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

/-! # Gram checks for row 27970 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram49_right.bind (run row27970Orientation.signs 16 0xb39898b3b39898b3b39898b3b39898b3b39898b361b38593b09363b8b39898b3))).map Grid.toRows)
private def box27970_9_gram93_run0 : Option (Grid 12) := box27970_9_gram93_run0Rows.map Grid.ofRows
private theorem box27970_9_gram93_run0_eq : (box27970_9_gram49_right.bind (run row27970Orientation.signs 16 0xb39898b3b39898b3b39898b3b39898b3b39898b361b38593b09363b8b39898b3)) = box27970_9_gram93_run0 := by decide +kernel

private theorem box27970_9_gram93_run : box27970_9_gram49_right.bind (run row27970Orientation.signs 16 0xb39898b3b39898b3b39898b3b39898b3b39898b361b38593b09363b8b39898b3) = box27970_9_gram93_run0 :=
  box27970_9_gram93_run0_eq

private def box27970_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram93_run0 0 0 1 11 (68367291040059) false).map Grid.toRows)
private def box27970_9_gram93_left : Option (Grid 12) := box27970_9_gram93_leftRows.map Grid.ofRows
private theorem box27970_9_gram93_left_eq : splitChild? row27970Orientation.signs box27970_9_gram93_run0 0 0 1 11 (68367291040059) false = box27970_9_gram93_left := by decide +kernel

private def box27970_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram93_run0 0 0 1 11 (68367291040059) true).map Grid.toRows)
private def box27970_9_gram93_right : Option (Grid 12) := box27970_9_gram93_rightRows.map Grid.ofRows
private theorem box27970_9_gram93_right_eq : splitChild? row27970Orientation.signs box27970_9_gram93_run0 0 0 1 11 (68367291040059) true = box27970_9_gram93_right := by decide +kernel

private def box27970_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram93_left.bind (run row27970Orientation.signs 32 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b38193a182b78182712180a8b9a2b671b491b380b38193ba53b453b043b78182712180b39871b4b78182712180a39571b498b395b382b391b380b38193b45343b1b7813210b39898b391b38193b45343b12180b210b39898b382b391b380b38193b45343b1437121b0b210521091b8b39898b391b381b373b150b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram94_run0 : Option (Grid 12) := box27970_9_gram94_run0Rows.map Grid.ofRows
private theorem box27970_9_gram94_run0_eq : (box27970_9_gram93_left.bind (run row27970Orientation.signs 32 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b38193a182b78182712180a8b9a2b671b491b380b38193ba53b453b043b78182712180b39871b4b78182712180a39571b498b395b382b391b380b38193b45343b1b7813210b39898b391b38193b45343b12180b210b39898b382b391b380b38193b45343b1437121b0b210521091b8b39898b391b381b373b150b1b781b451b031)) = box27970_9_gram94_run0 := by decide +kernel

private def box27970_9_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram94_run0.bind (run row27970Orientation.signs 32 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b38193a182b78182712180a8b9a2b671b491b380b38193ba53b453b043b78182712180b39871b4b78182712180a39571b498b395b382b391b380b38193b45343b1))).map Grid.toRows)
private def box27970_9_gram94_run32 : Option (Grid 12) := box27970_9_gram94_run32Rows.map Grid.ofRows
private theorem box27970_9_gram94_run32_eq : (box27970_9_gram94_run0.bind (run row27970Orientation.signs 32 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b38193a182b78182712180a8b9a2b671b491b380b38193ba53b453b043b78182712180b39871b4b78182712180a39571b498b395b382b391b380b38193b45343b1)) = box27970_9_gram94_run32 := by decide +kernel

private def box27970_9_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram94_run32.bind (run row27970Orientation.signs 32 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b3))).map Grid.toRows)
private def box27970_9_gram94_run64 : Option (Grid 12) := box27970_9_gram94_run64Rows.map Grid.ofRows
private theorem box27970_9_gram94_run64_eq : (box27970_9_gram94_run32.bind (run row27970Orientation.signs 32 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b3)) = box27970_9_gram94_run64 := by decide +kernel

private def box27970_9_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram94_run64.bind (run row27970Orientation.signs 13 0x52b3b263635232b152818271b231213063203210b2a665b352a3))).map Grid.toRows)
private def box27970_9_gram94_run96 : Option (Grid 12) := box27970_9_gram94_run96Rows.map Grid.ofRows
private theorem box27970_9_gram94_run96_eq : (box27970_9_gram94_run64.bind (run row27970Orientation.signs 13 0x52b3b263635232b152818271b231213063203210b2a665b352a3)) = box27970_9_gram94_run96 := by decide +kernel

private theorem box27970_9_gram94_run : box27970_9_gram93_left.bind (run row27970Orientation.signs 109 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b38193a182b78182712180a8b9a2b671b491b380b38193ba53b453b043b78182712180b39871b4b78182712180a39571b498b395b382b391b380b38193b45343b1b7813210b39898b391b38193b45343b12180b210b39898b382b391b380b38193b45343b1437121b0b210521091b8b39898b391b381b373b150b1b781b451b031) = box27970_9_gram94_run96 :=
  run_from_eq row27970Orientation.signs 32 77 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b38193a182b78182712180a8b9a2b671b491b380b38193ba53b453b043b78182712180b39871b4b78182712180a39571b498b395b382b391b380b38193b45343b1b7813210b39898b391b38193b45343b12180b210b39898b382b391b380b38193b45343b1437121b0b210521091b8b39898b391b381b373b150b1b781b451b031 box27970_9_gram94_run0_eq (run_from_eq row27970Orientation.signs 32 45 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b38193a182b78182712180a8b9a2b671b491b380b38193ba53b453b043b78182712180b39871b4b78182712180a39571b498b395b382b391b380b38193b45343b1 box27970_9_gram94_run32_eq (run_from_eq row27970Orientation.signs 32 13 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b3 box27970_9_gram94_run64_eq (box27970_9_gram94_run96_eq)))

def box27970_9_gram94 : Tree 12 := .close 109 0x52b3b263635232b152818271b231213063203210b2a665b352a38193a28332b1213063203210a2b6b2a6a283ba5332b160818271b23161b021803210a8b9b2a6a39571b498b395b385b3b781a2818271218061a8b39871b498b38193a182b78182712180a8b9a2b671b491b380b38193ba53b453b043b78182712180b39871b4b78182712180a39571b498b395b382b391b380b38193b45343b1b7813210b39898b391b38193b45343b12180b210b39898b382b391b380b38193b45343b1437121b0b210521091b8b39898b391b381b373b150b1b781b451b031
private theorem box27970_9_gram94_checked : box27970_9_gram94.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram93_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram94_run (by decide +kernel)

private def box27970_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram93_right.bind (run row27970Orientation.signs 16 0xa8b991b8b39898b381b3ba53b398a39598b395b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27970_9_gram95_run0 : Option (Grid 12) := box27970_9_gram95_run0Rows.map Grid.ofRows
private theorem box27970_9_gram95_run0_eq : (box27970_9_gram93_right.bind (run row27970Orientation.signs 16 0xa8b991b8b39898b381b3ba53b398a39598b395b3b39898b3b39898b3b39898b3)) = box27970_9_gram95_run0 := by decide +kernel

private theorem box27970_9_gram95_run : box27970_9_gram93_right.bind (run row27970Orientation.signs 16 0xa8b991b8b39898b381b3ba53b398a39598b395b3b39898b3b39898b3b39898b3) = box27970_9_gram95_run0 :=
  box27970_9_gram95_run0_eq

private def box27970_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram95_run0 0 0 1 11 (90892233129131) false).map Grid.toRows)
private def box27970_9_gram95_left : Option (Grid 12) := box27970_9_gram95_leftRows.map Grid.ofRows
private theorem box27970_9_gram95_left_eq : splitChild? row27970Orientation.signs box27970_9_gram95_run0 0 0 1 11 (90892233129131) false = box27970_9_gram95_left := by decide +kernel

private def box27970_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram95_run0 0 0 1 11 (90892233129131) true).map Grid.toRows)
private def box27970_9_gram95_right : Option (Grid 12) := box27970_9_gram95_rightRows.map Grid.ofRows
private theorem box27970_9_gram95_right_eq : splitChild? row27970Orientation.signs box27970_9_gram95_run0 0 0 1 11 (90892233129131) true = box27970_9_gram95_right := by decide +kernel

private def box27970_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram95_left.bind (run row27970Orientation.signs 32 0x20a992b8a2b692b6a0b6b2a6ba43a0436072ba627091978196817681a2819281a08160818271b2618261903161b021b0b210a8b997b861a8ba95a39592b471b4a194b27495b394b391b381b380b3ba5353b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram96_run0 : Option (Grid 12) := box27970_9_gram96_run0Rows.map Grid.ofRows
private theorem box27970_9_gram96_run0_eq : (box27970_9_gram95_left.bind (run row27970Orientation.signs 32 0x20a992b8a2b692b6a0b6b2a6ba43a0436072ba627091978196817681a2819281a08160818271b2618261903161b021b0b210a8b997b861a8ba95a39592b471b4a194b27495b394b391b381b380b3ba5353b143b140b1b781b451b031)) = box27970_9_gram96_run0 := by decide +kernel

private def box27970_9_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram96_run0.bind (run row27970Orientation.signs 14 0x20a992b8a2b692b6a0b6b2a6ba43a0436072ba627091978196817681))).map Grid.toRows)
private def box27970_9_gram96_run32 : Option (Grid 12) := box27970_9_gram96_run32Rows.map Grid.ofRows
private theorem box27970_9_gram96_run32_eq : (box27970_9_gram96_run0.bind (run row27970Orientation.signs 14 0x20a992b8a2b692b6a0b6b2a6ba43a0436072ba627091978196817681)) = box27970_9_gram96_run32 := by decide +kernel

private theorem box27970_9_gram96_run : box27970_9_gram95_left.bind (run row27970Orientation.signs 46 0x20a992b8a2b692b6a0b6b2a6ba43a0436072ba627091978196817681a2819281a08160818271b2618261903161b021b0b210a8b997b861a8ba95a39592b471b4a194b27495b394b391b381b380b3ba5353b143b140b1b781b451b031) = box27970_9_gram96_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x20a992b8a2b692b6a0b6b2a6ba43a0436072ba627091978196817681a2819281a08160818271b2618261903161b021b0b210a8b997b861a8ba95a39592b471b4a194b27495b394b391b381b380b3ba5353b143b140b1b781b451b031 box27970_9_gram96_run0_eq (box27970_9_gram96_run32_eq)

def box27970_9_gram96 : Tree 12 := .close 46 0x20a992b8a2b692b6a0b6b2a6ba43a0436072ba627091978196817681a2819281a08160818271b2618261903161b021b0b210a8b997b861a8ba95a39592b471b4a194b27495b394b391b381b380b3ba5353b143b140b1b781b451b031
private theorem box27970_9_gram96_checked : box27970_9_gram96.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram96_run (by decide +kernel)

private def box27970_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram95_right.bind (run row27970Orientation.signs 32 0x52a992b852b85287a2b6b2a682a695b385b3ba6253b1b281a2819281827152b021b0a190ba40a8b9a0b6b2a692a682a6a195a095b15495b391b38193ba5353b160b140b150919681a2818271b451b031903161b021b0a8b961a8ba95a39571b4a184b274b15495b391b381b3ba5384b153b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram97_run0 : Option (Grid 12) := box27970_9_gram97_run0Rows.map Grid.ofRows
private theorem box27970_9_gram97_run0_eq : (box27970_9_gram95_right.bind (run row27970Orientation.signs 32 0x52a992b852b85287a2b6b2a682a695b385b3ba6253b1b281a2819281827152b021b0a190ba40a8b9a0b6b2a692a682a6a195a095b15495b391b38193ba5353b160b140b150919681a2818271b451b031903161b021b0a8b961a8ba95a39571b4a184b274b15495b391b381b3ba5384b153b1b781b451b031)) = box27970_9_gram97_run0 := by decide +kernel

private def box27970_9_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram97_run0.bind (run row27970Orientation.signs 28 0x52a992b852b85287a2b6b2a682a695b385b3ba6253b1b281a2819281827152b021b0a190ba40a8b9a0b6b2a692a682a6a195a095b15495b3))).map Grid.toRows)
private def box27970_9_gram97_run32 : Option (Grid 12) := box27970_9_gram97_run32Rows.map Grid.ofRows
private theorem box27970_9_gram97_run32_eq : (box27970_9_gram97_run0.bind (run row27970Orientation.signs 28 0x52a992b852b85287a2b6b2a682a695b385b3ba6253b1b281a2819281827152b021b0a190ba40a8b9a0b6b2a692a682a6a195a095b15495b3)) = box27970_9_gram97_run32 := by decide +kernel

private theorem box27970_9_gram97_run : box27970_9_gram95_right.bind (run row27970Orientation.signs 60 0x52a992b852b85287a2b6b2a682a695b385b3ba6253b1b281a2819281827152b021b0a190ba40a8b9a0b6b2a692a682a6a195a095b15495b391b38193ba5353b160b140b150919681a2818271b451b031903161b021b0a8b961a8ba95a39571b4a184b274b15495b391b381b3ba5384b153b1b781b451b031) = box27970_9_gram97_run32 :=
  run_from_eq row27970Orientation.signs 32 28 0x52a992b852b85287a2b6b2a682a695b385b3ba6253b1b281a2819281827152b021b0a190ba40a8b9a0b6b2a692a682a6a195a095b15495b391b38193ba5353b160b140b150919681a2818271b451b031903161b021b0a8b961a8ba95a39571b4a184b274b15495b391b381b3ba5384b153b1b781b451b031 box27970_9_gram97_run0_eq (box27970_9_gram97_run32_eq)

def box27970_9_gram97 : Tree 12 := .close 60 0x52a992b852b85287a2b6b2a682a695b385b3ba6253b1b281a2819281827152b021b0a190ba40a8b9a0b6b2a692a682a6a195a095b15495b391b38193ba5353b160b140b150919681a2818271b451b031903161b021b0a8b961a8ba95a39571b4a184b274b15495b391b381b3ba5384b153b1b781b451b031
private theorem box27970_9_gram97_checked : box27970_9_gram97.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram95_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram97_run (by decide +kernel)

def box27970_9_gram95 : Tree 12 := .split 16 0xa8b991b8b39898b381b3ba53b398a39598b395b3b39898b3b39898b3b39898b3 1 11 (90892233129131) box27970_9_gram96 box27970_9_gram97
private theorem box27970_9_gram95_checked : box27970_9_gram95.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram93_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram95_run box27970_9_gram95_left_eq box27970_9_gram95_right_eq box27970_9_gram96_checked box27970_9_gram97_checked

def box27970_9_gram93 : Tree 12 := .split 16 0xb39898b3b39898b3b39898b3b39898b3b39898b361b38593b09363b8b39898b3 1 11 (68367291040059) box27970_9_gram94 box27970_9_gram95
theorem box27970_9_gram93_checked : box27970_9_gram93.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram93_run box27970_9_gram93_left_eq box27970_9_gram93_right_eq box27970_9_gram94_checked box27970_9_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
