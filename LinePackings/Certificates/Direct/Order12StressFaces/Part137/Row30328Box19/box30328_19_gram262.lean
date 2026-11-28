module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram261_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150))).map Grid.toRows)
private def box30328_19_gram262_run0 : Option (Grid 12) := box30328_19_gram262_run0Rows.map Grid.ofRows
private theorem box30328_19_gram262_run0_eq : (box30328_19_gram261_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150)) = box30328_19_gram262_run0 := by decide +kernel

private theorem box30328_19_gram262_run : box30328_19_gram261_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150) = box30328_19_gram262_run0 :=
  box30328_19_gram262_run0_eq

private def box30328_19_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram262_run0 0 0 0 7 (46813935644152) false).map Grid.toRows)
private def box30328_19_gram262_left : Option (Grid 12) := box30328_19_gram262_leftRows.map Grid.ofRows
private theorem box30328_19_gram262_left_eq : splitChild? row30328Orientation.signs box30328_19_gram262_run0 0 0 0 7 (46813935644152) false = box30328_19_gram262_left := by decide +kernel

private def box30328_19_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram262_run0 0 0 0 7 (46813935644152) true).map Grid.toRows)
private def box30328_19_gram262_right : Option (Grid 12) := box30328_19_gram262_rightRows.map Grid.ofRows
private theorem box30328_19_gram262_right_eq : splitChild? row30328Orientation.signs box30328_19_gram262_run0 0 0 0 7 (46813935644152) true = box30328_19_gram262_right := by decide +kernel

private def box30328_19_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram262_left.bind (run row30328Orientation.signs 24 0x2170725071507520721072b571a5a172b2717120721072b571a5a172b2717120721072b5b27171a5a172721072a07120))).map Grid.toRows)
private def box30328_19_gram263_run0 : Option (Grid 12) := box30328_19_gram263_run0Rows.map Grid.ofRows
private theorem box30328_19_gram263_run0_eq : (box30328_19_gram262_left.bind (run row30328Orientation.signs 24 0x2170725071507520721072b571a5a172b2717120721072b571a5a172b2717120721072b5b27171a5a172721072a07120)) = box30328_19_gram263_run0 := by decide +kernel

private theorem box30328_19_gram263_run : box30328_19_gram262_left.bind (run row30328Orientation.signs 24 0x2170725071507520721072b571a5a172b2717120721072b571a5a172b2717120721072b5b27171a5a172721072a07120) = box30328_19_gram263_run0 :=
  box30328_19_gram263_run0_eq

def box30328_19_gram263 : Tree 12 := .close 24 0x2170725071507520721072b571a5a172b2717120721072b571a5a172b2717120721072b5b27171a5a172721072a07120
private theorem box30328_19_gram263_checked : box30328_19_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram262_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram263_run (by decide +kernel)

private theorem box30328_19_gram264_run : box30328_19_gram262_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram262_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram262_right

private def box30328_19_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram262_right 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram264_left : Option (Grid 12) := box30328_19_gram264_leftRows.map Grid.ofRows
private theorem box30328_19_gram264_left_eq : splitChild? row30328Orientation.signs box30328_19_gram262_right 0 0 5 7 (-143714477694947) false = box30328_19_gram264_left := by decide +kernel

private def box30328_19_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram262_right 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram264_right : Option (Grid 12) := box30328_19_gram264_rightRows.map Grid.ofRows
private theorem box30328_19_gram264_right_eq : splitChild? row30328Orientation.signs box30328_19_gram262_right 0 0 5 7 (-143714477694947) true = box30328_19_gram264_right := by decide +kernel

private def box30328_19_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram264_left.bind (run row30328Orientation.signs 32 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b071b072a0ba70b3706370b1702170b310421097a692a6a2b572b5b1a58765a67265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b17021706520721072b571a5a172a0726072b052b271b071a051a1b071b07120721072b571a5a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram265_run0 : Option (Grid 12) := box30328_19_gram265_run0Rows.map Grid.ofRows
private theorem box30328_19_gram265_run0_eq : (box30328_19_gram264_left.bind (run row30328Orientation.signs 32 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b071b072a0ba70b3706370b1702170b310421097a692a6a2b572b5b1a58765a67265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b17021706520721072b571a5a172a0726072b052b271b071a051a1b071b07120721072b571a5a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75)) = box30328_19_gram265_run0 := by decide +kernel

private def box30328_19_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram265_run0.bind (run row30328Orientation.signs 32 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b071b072a0ba70b3706370b1702170b310421097a692a6a2b572b5b1a58765a67265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b170))).map Grid.toRows)
private def box30328_19_gram265_run32 : Option (Grid 12) := box30328_19_gram265_run32Rows.map Grid.ofRows
private theorem box30328_19_gram265_run32_eq : (box30328_19_gram265_run0.bind (run row30328Orientation.signs 32 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b071b072a0ba70b3706370b1702170b310421097a692a6a2b572b5b1a58765a67265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b170)) = box30328_19_gram265_run32 := by decide +kernel

private def box30328_19_gram265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram265_run32.bind (run row30328Orientation.signs 32 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b0))).map Grid.toRows)
private def box30328_19_gram265_run64 : Option (Grid 12) := box30328_19_gram265_run64Rows.map Grid.ofRows
private theorem box30328_19_gram265_run64_eq : (box30328_19_gram265_run32.bind (run row30328Orientation.signs 32 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b0)) = box30328_19_gram265_run64 := by decide +kernel

private def box30328_19_gram265_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram265_run64.bind (run row30328Orientation.signs 1 0xa432))).map Grid.toRows)
private def box30328_19_gram265_run96 : Option (Grid 12) := box30328_19_gram265_run96Rows.map Grid.ofRows
private theorem box30328_19_gram265_run96_eq : (box30328_19_gram265_run64.bind (run row30328Orientation.signs 1 0xa432)) = box30328_19_gram265_run96 := by decide +kernel

private theorem box30328_19_gram265_run : box30328_19_gram264_left.bind (run row30328Orientation.signs 97 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b071b072a0ba70b3706370b1702170b310421097a692a6a2b572b5b1a58765a67265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b17021706520721072b571a5a172a0726072b052b271b071a051a1b071b07120721072b571a5a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75) = box30328_19_gram265_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b071b072a0ba70b3706370b1702170b310421097a692a6a2b572b5b1a58765a67265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b17021706520721072b571a5a172a0726072b052b271b071a051a1b071b07120721072b571a5a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75 box30328_19_gram265_run0_eq (run_from_eq row30328Orientation.signs 32 33 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b071b072a0ba70b3706370b1702170b310421097a692a6a2b572b5b1a58765a67265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b170 box30328_19_gram265_run32_eq (run_from_eq row30328Orientation.signs 32 1 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b0 box30328_19_gram265_run64_eq (box30328_19_gram265_run96_eq)))

def box30328_19_gram265 : Tree 12 := .close 97 0xa432a461436163416431a6b0a1b0ba7031606310321064a961a963b843b831b742968673a672a372a17291726172a0726072b052b271b071a451a051a6b076b0a1b071b072a0ba70b3706370b1702170b310421097a692a6a2b572b5b1a58765a67265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b17021706520721072b571a5a172a0726072b052b271b071a051a1b071b07120721072b571a5a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75
private theorem box30328_19_gram265_checked : box30328_19_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram264_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram265_run (by decide +kernel)

private def box30328_19_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram264_right.bind (run row30328Orientation.signs 21 0x207570a2a051502121707250a120a0b772b5b052b271721071a5a1b7a05172a0712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram266_run0 : Option (Grid 12) := box30328_19_gram266_run0Rows.map Grid.ofRows
private theorem box30328_19_gram266_run0_eq : (box30328_19_gram264_right.bind (run row30328Orientation.signs 21 0x207570a2a051502121707250a120a0b772b5b052b271721071a5a1b7a05172a0712072b5a1b5b2a5ba75)) = box30328_19_gram266_run0 := by decide +kernel

private theorem box30328_19_gram266_run : box30328_19_gram264_right.bind (run row30328Orientation.signs 21 0x207570a2a051502121707250a120a0b772b5b052b271721071a5a1b7a05172a0712072b5a1b5b2a5ba75) = box30328_19_gram266_run0 :=
  box30328_19_gram266_run0_eq

def box30328_19_gram266 : Tree 12 := .close 21 0x207570a2a051502121707250a120a0b772b5b052b271721071a5a1b7a05172a0712072b5a1b5b2a5ba75
private theorem box30328_19_gram266_checked : box30328_19_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram264_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram266_run (by decide +kernel)

def box30328_19_gram264 : Tree 12 := .split 0 0x0 5 7 (-143714477694947) box30328_19_gram265 box30328_19_gram266
private theorem box30328_19_gram264_checked : box30328_19_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram262_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram264_run box30328_19_gram264_left_eq box30328_19_gram264_right_eq box30328_19_gram265_checked box30328_19_gram266_checked

def box30328_19_gram262 : Tree 12 := .split 6 0xa05172b571a5a152b2512150 0 7 (46813935644152) box30328_19_gram263 box30328_19_gram264
theorem box30328_19_gram262_checked : box30328_19_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram261_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram262_run box30328_19_gram262_left_eq box30328_19_gram262_right_eq box30328_19_gram263_checked box30328_19_gram264_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
