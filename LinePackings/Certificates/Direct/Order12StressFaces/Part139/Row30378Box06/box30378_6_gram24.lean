module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06.Bounds

/-! # Gram checks for row 30378 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram8_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_6_gram24_run0 : Option (Grid 12) := box30378_6_gram24_run0Rows.map Grid.ofRows
private theorem box30378_6_gram24_run0_eq : (box30378_6_gram8_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_6_gram24_run0 := by decide +kernel

private theorem box30378_6_gram24_run : box30378_6_gram8_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_6_gram24_run0 :=
  box30378_6_gram24_run0_eq

private def box30378_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram24_run0 0 0 7 11 (43819517588906) false).map Grid.toRows)
private def box30378_6_gram24_left : Option (Grid 12) := box30378_6_gram24_leftRows.map Grid.ofRows
private theorem box30378_6_gram24_left_eq : splitChild? row30378Orientation.signs box30378_6_gram24_run0 0 0 7 11 (43819517588906) false = box30378_6_gram24_left := by decide +kernel

private def box30378_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram24_run0 0 0 7 11 (43819517588906) true).map Grid.toRows)
private def box30378_6_gram24_right : Option (Grid 12) := box30378_6_gram24_rightRows.map Grid.ofRows
private theorem box30378_6_gram24_right_eq : splitChild? row30378Orientation.signs box30378_6_gram24_run0 0 0 7 11 (43819517588906) true = box30378_6_gram24_right := by decide +kernel

private def box30378_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram24_left.bind (run row30378Orientation.signs 2 0x75b8a9b7))).map Grid.toRows)
private def box30378_6_gram25_run0 : Option (Grid 12) := box30378_6_gram25_run0Rows.map Grid.ofRows
private theorem box30378_6_gram25_run0_eq : (box30378_6_gram24_left.bind (run row30378Orientation.signs 2 0x75b8a9b7)) = box30378_6_gram25_run0 := by decide +kernel

private theorem box30378_6_gram25_run : box30378_6_gram24_left.bind (run row30378Orientation.signs 2 0x75b8a9b7) = box30378_6_gram25_run0 :=
  box30378_6_gram25_run0_eq

private def box30378_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram25_run0 0 0 7 8 (185297873773637) false).map Grid.toRows)
private def box30378_6_gram25_left : Option (Grid 12) := box30378_6_gram25_leftRows.map Grid.ofRows
private theorem box30378_6_gram25_left_eq : splitChild? row30378Orientation.signs box30378_6_gram25_run0 0 0 7 8 (185297873773637) false = box30378_6_gram25_left := by decide +kernel

private def box30378_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram25_run0 0 0 7 8 (185297873773637) true).map Grid.toRows)
private def box30378_6_gram25_right : Option (Grid 12) := box30378_6_gram25_rightRows.map Grid.ofRows
private theorem box30378_6_gram25_right_eq : splitChild? row30378Orientation.signs box30378_6_gram25_run0 0 0 7 8 (185297873773637) true = box30378_6_gram25_right := by decide +kernel

private def box30378_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram25_left.bind (run row30378Orientation.signs 15 0x975375a8a5b79086a08375b853b875a8b3a896b798a7b3a7a597a3879783))).map Grid.toRows)
private def box30378_6_gram26_run0 : Option (Grid 12) := box30378_6_gram26_run0Rows.map Grid.ofRows
private theorem box30378_6_gram26_run0_eq : (box30378_6_gram25_left.bind (run row30378Orientation.signs 15 0x975375a8a5b79086a08375b853b875a8b3a896b798a7b3a7a597a3879783)) = box30378_6_gram26_run0 := by decide +kernel

private theorem box30378_6_gram26_run : box30378_6_gram25_left.bind (run row30378Orientation.signs 15 0x975375a8a5b79086a08375b853b875a8b3a896b798a7b3a7a597a3879783) = box30378_6_gram26_run0 :=
  box30378_6_gram26_run0_eq

private def box30378_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram26_run0 0 0 7 11 (31941812837442) false).map Grid.toRows)
private def box30378_6_gram26_left : Option (Grid 12) := box30378_6_gram26_leftRows.map Grid.ofRows
private theorem box30378_6_gram26_left_eq : splitChild? row30378Orientation.signs box30378_6_gram26_run0 0 0 7 11 (31941812837442) false = box30378_6_gram26_left := by decide +kernel

private def box30378_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram26_run0 0 0 7 11 (31941812837442) true).map Grid.toRows)
private def box30378_6_gram26_right : Option (Grid 12) := box30378_6_gram26_rightRows.map Grid.ofRows
private theorem box30378_6_gram26_right_eq : splitChild? row30378Orientation.signs box30378_6_gram26_run0 0 0 7 11 (31941812837442) true = box30378_6_gram26_right := by decide +kernel

private def box30378_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram26_left.bind (run row30378Orientation.signs 15 0x809371536082312098a78093975321533260608298a763a775b8a6b786b7))).map Grid.toRows)
private def box30378_6_gram27_run0 : Option (Grid 12) := box30378_6_gram27_run0Rows.map Grid.ofRows
private theorem box30378_6_gram27_run0_eq : (box30378_6_gram26_left.bind (run row30378Orientation.signs 15 0x809371536082312098a78093975321533260608298a763a775b8a6b786b7)) = box30378_6_gram27_run0 := by decide +kernel

private theorem box30378_6_gram27_run : box30378_6_gram26_left.bind (run row30378Orientation.signs 15 0x809371536082312098a78093975321533260608298a763a775b8a6b786b7) = box30378_6_gram27_run0 :=
  box30378_6_gram27_run0_eq

private def box30378_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram27_run0 0 0 7 8 (174759843416934) false).map Grid.toRows)
private def box30378_6_gram27_left : Option (Grid 12) := box30378_6_gram27_leftRows.map Grid.ofRows
private theorem box30378_6_gram27_left_eq : splitChild? row30378Orientation.signs box30378_6_gram27_run0 0 0 7 8 (174759843416934) false = box30378_6_gram27_left := by decide +kernel

private def box30378_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram27_run0 0 0 7 8 (174759843416934) true).map Grid.toRows)
private def box30378_6_gram27_right : Option (Grid 12) := box30378_6_gram27_rightRows.map Grid.ofRows
private theorem box30378_6_gram27_right_eq : splitChild? row30378Orientation.signs box30378_6_gram27_run0 0 0 7 8 (174759843416934) true = box30378_6_gram27_right := by decide +kernel

private def box30378_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram27_left.bind (run row30378Orientation.signs 32 0x751071ba70b850b8b076b175a19480736082705171b071ba50b8a1b7b0877086b07691758073705171baa1b771b071867086b0768093509370839753715360826130312095b763b798a79086b093809397832153326053b875a8b3a896b786b798a763a7b387a3879783))).map Grid.toRows)
private def box30378_6_gram28_run0 : Option (Grid 12) := box30378_6_gram28_run0Rows.map Grid.ofRows
private theorem box30378_6_gram28_run0_eq : (box30378_6_gram27_left.bind (run row30378Orientation.signs 32 0x751071ba70b850b8b076b175a19480736082705171b071ba50b8a1b7b0877086b07691758073705171baa1b771b071867086b0768093509370839753715360826130312095b763b798a79086b093809397832153326053b875a8b3a896b786b798a763a7b387a3879783)) = box30378_6_gram28_run0 := by decide +kernel

private def box30378_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram28_run0.bind (run row30378Orientation.signs 21 0x751071ba70b850b8b076b175a19480736082705171b071ba50b8a1b7b0877086b07691758073705171ba))).map Grid.toRows)
private def box30378_6_gram28_run32 : Option (Grid 12) := box30378_6_gram28_run32Rows.map Grid.ofRows
private theorem box30378_6_gram28_run32_eq : (box30378_6_gram28_run0.bind (run row30378Orientation.signs 21 0x751071ba70b850b8b076b175a19480736082705171b071ba50b8a1b7b0877086b07691758073705171ba)) = box30378_6_gram28_run32 := by decide +kernel

private theorem box30378_6_gram28_run : box30378_6_gram27_left.bind (run row30378Orientation.signs 53 0x751071ba70b850b8b076b175a19480736082705171b071ba50b8a1b7b0877086b07691758073705171baa1b771b071867086b0768093509370839753715360826130312095b763b798a79086b093809397832153326053b875a8b3a896b786b798a763a7b387a3879783) = box30378_6_gram28_run32 :=
  run_from_eq row30378Orientation.signs 32 21 0x751071ba70b850b8b076b175a19480736082705171b071ba50b8a1b7b0877086b07691758073705171baa1b771b071867086b0768093509370839753715360826130312095b763b798a79086b093809397832153326053b875a8b3a896b786b798a763a7b387a3879783 box30378_6_gram28_run0_eq (box30378_6_gram28_run32_eq)

def box30378_6_gram28 : Tree 12 := .close 53 0x751071ba70b850b8b076b175a19480736082705171b071ba50b8a1b7b0877086b07691758073705171baa1b771b071867086b0768093509370839753715360826130312095b763b798a79086b093809397832153326053b875a8b3a896b786b798a763a7b387a3879783
private theorem box30378_6_gram28_checked : box30378_6_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box30378_6_gram28_run (by decide +kernel)

private def box30378_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram27_right.bind (run row30378Orientation.signs 32 0x631031ba61a9a9b898b796b7a1b791b731b791a6a186718681a59783975371536153608263b1613031baa5b8a3b853b875a8b3a8a9b798b786b7a1b763a7ba87a6876587b387a387638771866130))).map Grid.toRows)
private def box30378_6_gram29_run0 : Option (Grid 12) := box30378_6_gram29_run0Rows.map Grid.ofRows
private theorem box30378_6_gram29_run0_eq : (box30378_6_gram27_right.bind (run row30378Orientation.signs 32 0x631031ba61a9a9b898b796b7a1b791b731b791a6a186718681a59783975371536153608263b1613031baa5b8a3b853b875a8b3a8a9b798b786b7a1b763a7ba87a6876587b387a387638771866130)) = box30378_6_gram29_run0 := by decide +kernel

private def box30378_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram29_run0.bind (run row30378Orientation.signs 7 0x631031ba61a9a9b898b796b7a1b7))).map Grid.toRows)
private def box30378_6_gram29_run32 : Option (Grid 12) := box30378_6_gram29_run32Rows.map Grid.ofRows
private theorem box30378_6_gram29_run32_eq : (box30378_6_gram29_run0.bind (run row30378Orientation.signs 7 0x631031ba61a9a9b898b796b7a1b7)) = box30378_6_gram29_run32 := by decide +kernel

private theorem box30378_6_gram29_run : box30378_6_gram27_right.bind (run row30378Orientation.signs 39 0x631031ba61a9a9b898b796b7a1b791b731b791a6a186718681a59783975371536153608263b1613031baa5b8a3b853b875a8b3a8a9b798b786b7a1b763a7ba87a6876587b387a387638771866130) = box30378_6_gram29_run32 :=
  run_from_eq row30378Orientation.signs 32 7 0x631031ba61a9a9b898b796b7a1b791b731b791a6a186718681a59783975371536153608263b1613031baa5b8a3b853b875a8b3a8a9b798b786b7a1b763a7ba87a6876587b387a387638771866130 box30378_6_gram29_run0_eq (box30378_6_gram29_run32_eq)

def box30378_6_gram29 : Tree 12 := .close 39 0x631031ba61a9a9b898b796b7a1b791b731b791a6a186718681a59783975371536153608263b1613031baa5b8a3b853b875a8b3a8a9b798b786b7a1b763a7ba87a6876587b387a387638771866130
private theorem box30378_6_gram29_checked : box30378_6_gram29.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box30378_6_gram29_run (by decide +kernel)

def box30378_6_gram27 : Tree 12 := .split 15 0x809371536082312098a78093975321533260608298a763a775b8a6b786b7 7 8 (174759843416934) box30378_6_gram28 box30378_6_gram29
private theorem box30378_6_gram27_checked : box30378_6_gram27.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box30378_6_gram27_run box30378_6_gram27_left_eq box30378_6_gram27_right_eq box30378_6_gram28_checked box30378_6_gram29_checked

private def box30378_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram26_right.bind (run row30378Orientation.signs 32 0xba10b0a9a1b7a0969086b076a185a09470848093715360524051504171b074a9a9b796b7a5b754b798a76597b49770a68496a096a08690864086b076b0935093978397536082648074ba84b964b9b4a974a975b853b871b8a9b798b7a6b796b786b795b7b497ba87b387))).map Grid.toRows)
private def box30378_6_gram30_run0 : Option (Grid 12) := box30378_6_gram30_run0Rows.map Grid.ofRows
private theorem box30378_6_gram30_run0_eq : (box30378_6_gram26_right.bind (run row30378Orientation.signs 32 0xba10b0a9a1b7a0969086b076a185a09470848093715360524051504171b074a9a9b796b7a5b754b798a76597b49770a68496a096a08690864086b076b0935093978397536082648074ba84b964b9b4a974a975b853b871b8a9b798b7a6b796b786b795b7b497ba87b387)) = box30378_6_gram30_run0 := by decide +kernel

private def box30378_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram30_run0.bind (run row30378Orientation.signs 21 0xba10b0a9a1b7a0969086b076a185a09470848093715360524051504171b074a9a9b796b7a5b754b798a7))).map Grid.toRows)
private def box30378_6_gram30_run32 : Option (Grid 12) := box30378_6_gram30_run32Rows.map Grid.ofRows
private theorem box30378_6_gram30_run32_eq : (box30378_6_gram30_run0.bind (run row30378Orientation.signs 21 0xba10b0a9a1b7a0969086b076a185a09470848093715360524051504171b074a9a9b796b7a5b754b798a7)) = box30378_6_gram30_run32 := by decide +kernel

private theorem box30378_6_gram30_run : box30378_6_gram26_right.bind (run row30378Orientation.signs 53 0xba10b0a9a1b7a0969086b076a185a09470848093715360524051504171b074a9a9b796b7a5b754b798a76597b49770a68496a096a08690864086b076b0935093978397536082648074ba84b964b9b4a974a975b853b871b8a9b798b7a6b796b786b795b7b497ba87b387) = box30378_6_gram30_run32 :=
  run_from_eq row30378Orientation.signs 32 21 0xba10b0a9a1b7a0969086b076a185a09470848093715360524051504171b074a9a9b796b7a5b754b798a76597b49770a68496a096a08690864086b076b0935093978397536082648074ba84b964b9b4a974a975b853b871b8a9b798b7a6b796b786b795b7b497ba87b387 box30378_6_gram30_run0_eq (box30378_6_gram30_run32_eq)

def box30378_6_gram30 : Tree 12 := .close 53 0xba10b0a9a1b7a0969086b076a185a09470848093715360524051504171b074a9a9b796b7a5b754b798a76597b49770a68496a096a08690864086b076b0935093978397536082648074ba84b964b9b4a974a975b853b871b8a9b798b7a6b796b786b795b7b497ba87b387
private theorem box30378_6_gram30_checked : box30378_6_gram30.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box30378_6_gram30_run (by decide +kernel)

def box30378_6_gram26 : Tree 12 := .split 15 0x975375a8a5b79086a08375b853b875a8b3a896b798a7b3a7a597a3879783 7 11 (31941812837442) box30378_6_gram27 box30378_6_gram30
private theorem box30378_6_gram26_checked : box30378_6_gram26.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box30378_6_gram26_run box30378_6_gram26_left_eq box30378_6_gram26_right_eq box30378_6_gram27_checked box30378_6_gram30_checked

private def box30378_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram25_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_6_gram31_run0 : Option (Grid 12) := box30378_6_gram31_run0Rows.map Grid.ofRows
private theorem box30378_6_gram31_run0_eq : (box30378_6_gram25_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_6_gram31_run0 := by decide +kernel

private theorem box30378_6_gram31_run : box30378_6_gram25_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_6_gram31_run0 :=
  box30378_6_gram31_run0_eq

def box30378_6_gram31 : Tree 12 := .close 1 0x8076
private theorem box30378_6_gram31_checked : box30378_6_gram31.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box30378_6_gram31_run (by decide +kernel)

def box30378_6_gram25 : Tree 12 := .split 2 0x75b8a9b7 7 8 (185297873773637) box30378_6_gram26 box30378_6_gram31
private theorem box30378_6_gram25_checked : box30378_6_gram25.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box30378_6_gram25_run box30378_6_gram25_left_eq box30378_6_gram25_right_eq box30378_6_gram26_checked box30378_6_gram31_checked

private def box30378_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram24_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_6_gram32_run0 : Option (Grid 12) := box30378_6_gram32_run0Rows.map Grid.ofRows
private theorem box30378_6_gram32_run0_eq : (box30378_6_gram24_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_6_gram32_run0 := by decide +kernel

private theorem box30378_6_gram32_run : box30378_6_gram24_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_6_gram32_run0 :=
  box30378_6_gram32_run0_eq

def box30378_6_gram32 : Tree 12 := .close 1 0xb087
private theorem box30378_6_gram32_checked : box30378_6_gram32.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box30378_6_gram32_run (by decide +kernel)

def box30378_6_gram24 : Tree 12 := .split 1 0x98b7 7 11 (43819517588906) box30378_6_gram25 box30378_6_gram32
theorem box30378_6_gram24_checked : box30378_6_gram24.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box30378_6_gram24_run box30378_6_gram24_left_eq box30378_6_gram24_right_eq box30378_6_gram25_checked box30378_6_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
