module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram23_run : box27686_17_gram22_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram22_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram22_left

private def box27686_17_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram22_left 0 0 3 7 (-31351079561916) false).map Grid.toRows)
private def box27686_17_gram23_left : Option (Grid 12) := box27686_17_gram23_leftRows.map Grid.ofRows
private theorem box27686_17_gram23_left_eq : splitChild? row27686Orientation.signs box27686_17_gram22_left 0 0 3 7 (-31351079561916) false = box27686_17_gram23_left := by decide +kernel

private def box27686_17_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram22_left 0 0 3 7 (-31351079561916) true).map Grid.toRows)
private def box27686_17_gram23_right : Option (Grid 12) := box27686_17_gram23_rightRows.map Grid.ofRows
private theorem box27686_17_gram23_right_eq : splitChild? row27686Orientation.signs box27686_17_gram22_left 0 0 3 7 (-31351079561916) true = box27686_17_gram23_right := by decide +kernel

private theorem box27686_17_gram24_run : box27686_17_gram23_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram23_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram23_left

private def box27686_17_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram23_left 0 0 1 7 (-161028099272604) false).map Grid.toRows)
private def box27686_17_gram24_left : Option (Grid 12) := box27686_17_gram24_leftRows.map Grid.ofRows
private theorem box27686_17_gram24_left_eq : splitChild? row27686Orientation.signs box27686_17_gram23_left 0 0 1 7 (-161028099272604) false = box27686_17_gram24_left := by decide +kernel

private def box27686_17_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram23_left 0 0 1 7 (-161028099272604) true).map Grid.toRows)
private def box27686_17_gram24_right : Option (Grid 12) := box27686_17_gram24_rightRows.map Grid.ofRows
private theorem box27686_17_gram24_right_eq : splitChild? row27686Orientation.signs box27686_17_gram23_left 0 0 1 7 (-161028099272604) true = box27686_17_gram24_right := by decide +kernel

private def box27686_17_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram24_left.bind (run row27686Orientation.signs 10 0x43919174547195412170974075a1547175417041))).map Grid.toRows)
private def box27686_17_gram25_run0 : Option (Grid 12) := box27686_17_gram25_run0Rows.map Grid.ofRows
private theorem box27686_17_gram25_run0_eq : (box27686_17_gram24_left.bind (run row27686Orientation.signs 10 0x43919174547195412170974075a1547175417041)) = box27686_17_gram25_run0 := by decide +kernel

private theorem box27686_17_gram25_run : box27686_17_gram24_left.bind (run row27686Orientation.signs 10 0x43919174547195412170974075a1547175417041) = box27686_17_gram25_run0 :=
  box27686_17_gram25_run0_eq

private def box27686_17_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram25_run0 0 0 1 10 (68858685215994) false).map Grid.toRows)
private def box27686_17_gram25_left : Option (Grid 12) := box27686_17_gram25_leftRows.map Grid.ofRows
private theorem box27686_17_gram25_left_eq : splitChild? row27686Orientation.signs box27686_17_gram25_run0 0 0 1 10 (68858685215994) false = box27686_17_gram25_left := by decide +kernel

private def box27686_17_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram25_run0 0 0 1 10 (68858685215994) true).map Grid.toRows)
private def box27686_17_gram25_right : Option (Grid 12) := box27686_17_gram25_rightRows.map Grid.ofRows
private theorem box27686_17_gram25_right_eq : splitChild? row27686Orientation.signs box27686_17_gram25_run0 0 0 1 10 (68858685215994) true = box27686_17_gram25_right := by decide +kernel

private def box27686_17_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram25_left.bind (run row27686Orientation.signs 32 0x987387a2985282a1a271a2517341923195218521437092709740321082a752a721a7437571a4a15254a1a471a271a2517521702121a771a4a152a271a251a47052a721a792b671a4a174a07275a1a471a271a071a2517031967021a771a4a1747652a471a25121a771a4a174a471a25121a771a4a174527375a1a451a251))).map Grid.toRows)
private def box27686_17_gram26_run0 : Option (Grid 12) := box27686_17_gram26_run0Rows.map Grid.ofRows
private theorem box27686_17_gram26_run0_eq : (box27686_17_gram25_left.bind (run row27686Orientation.signs 32 0x987387a2985282a1a271a2517341923195218521437092709740321082a752a721a7437571a4a15254a1a471a271a2517521702121a771a4a152a271a251a47052a721a792b671a4a174a07275a1a471a271a071a2517031967021a771a4a1747652a471a25121a771a4a174a471a25121a771a4a174527375a1a451a251)) = box27686_17_gram26_run0 := by decide +kernel

private def box27686_17_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram26_run0.bind (run row27686Orientation.signs 31 0x987387a2985282a1a271a2517341923195218521437092709740321082a752a721a7437571a4a15254a1a471a271a2517521702121a771a4a152a271a251))).map Grid.toRows)
private def box27686_17_gram26_run32 : Option (Grid 12) := box27686_17_gram26_run32Rows.map Grid.ofRows
private theorem box27686_17_gram26_run32_eq : (box27686_17_gram26_run0.bind (run row27686Orientation.signs 31 0x987387a2985282a1a271a2517341923195218521437092709740321082a752a721a7437571a4a15254a1a471a271a2517521702121a771a4a152a271a251)) = box27686_17_gram26_run32 := by decide +kernel

private theorem box27686_17_gram26_run : box27686_17_gram25_left.bind (run row27686Orientation.signs 63 0x987387a2985282a1a271a2517341923195218521437092709740321082a752a721a7437571a4a15254a1a471a271a2517521702121a771a4a152a271a251a47052a721a792b671a4a174a07275a1a471a271a071a2517031967021a771a4a1747652a471a25121a771a4a174a471a25121a771a4a174527375a1a451a251) = box27686_17_gram26_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x987387a2985282a1a271a2517341923195218521437092709740321082a752a721a7437571a4a15254a1a471a271a2517521702121a771a4a152a271a251a47052a721a792b671a4a174a07275a1a471a271a071a2517031967021a771a4a1747652a471a25121a771a4a174a471a25121a771a4a174527375a1a451a251 box27686_17_gram26_run0_eq (box27686_17_gram26_run32_eq)

def box27686_17_gram26 : Tree 12 := .close 63 0x987387a2985282a1a271a2517341923195218521437092709740321082a752a721a7437571a4a15254a1a471a271a2517521702121a771a4a152a271a251a47052a721a792b671a4a174a07275a1a471a271a071a2517031967021a771a4a1747652a471a25121a771a4a174a471a25121a771a4a174527375a1a451a251
private theorem box27686_17_gram26_checked : box27686_17_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram26_run (by decide +kernel)

private def box27686_17_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram25_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_17_gram27_run0 : Option (Grid 12) := box27686_17_gram27_run0Rows.map Grid.ofRows
private theorem box27686_17_gram27_run0_eq : (box27686_17_gram25_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_17_gram27_run0 := by decide +kernel

private theorem box27686_17_gram27_run : box27686_17_gram25_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_17_gram27_run0 :=
  box27686_17_gram27_run0_eq

private def box27686_17_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram27_run0 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram27_left : Option (Grid 12) := box27686_17_gram27_leftRows.map Grid.ofRows
private theorem box27686_17_gram27_left_eq : splitChild? row27686Orientation.signs box27686_17_gram27_run0 0 0 3 7 (-55197468148198) false = box27686_17_gram27_left := by decide +kernel

private def box27686_17_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram27_run0 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram27_right : Option (Grid 12) := box27686_17_gram27_rightRows.map Grid.ofRows
private theorem box27686_17_gram27_right_eq : splitChild? row27686Orientation.signs box27686_17_gram27_run0 0 0 3 7 (-55197468148198) true = box27686_17_gram27_right := by decide +kernel

private def box27686_17_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram27_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130))).map Grid.toRows)
private def box27686_17_gram28_run0 : Option (Grid 12) := box27686_17_gram28_run0Rows.map Grid.ofRows
private theorem box27686_17_gram28_run0_eq : (box27686_17_gram27_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130)) = box27686_17_gram28_run0 := by decide +kernel

private theorem box27686_17_gram28_run : box27686_17_gram27_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130) = box27686_17_gram28_run0 :=
  box27686_17_gram28_run0_eq

def box27686_17_gram28 : Tree 12 := .close 12 0x73a88793a341734198319173a47143709740713070317130
private theorem box27686_17_gram28_checked : box27686_17_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram28_run (by decide +kernel)

private def box27686_17_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram27_right.bind (run row27686Orientation.signs 22 0x80919740914091739073a471403197407130437170314031713090734371a071703197407130703143707130))).map Grid.toRows)
private def box27686_17_gram29_run0 : Option (Grid 12) := box27686_17_gram29_run0Rows.map Grid.ofRows
private theorem box27686_17_gram29_run0_eq : (box27686_17_gram27_right.bind (run row27686Orientation.signs 22 0x80919740914091739073a471403197407130437170314031713090734371a071703197407130703143707130)) = box27686_17_gram29_run0 := by decide +kernel

private theorem box27686_17_gram29_run : box27686_17_gram27_right.bind (run row27686Orientation.signs 22 0x80919740914091739073a471403197407130437170314031713090734371a071703197407130703143707130) = box27686_17_gram29_run0 :=
  box27686_17_gram29_run0_eq

private def box27686_17_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram29_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram29_left : Option (Grid 12) := box27686_17_gram29_leftRows.map Grid.ofRows
private theorem box27686_17_gram29_left_eq : splitChild? row27686Orientation.signs box27686_17_gram29_run0 0 0 1 10 (91901038730146) false = box27686_17_gram29_left := by decide +kernel

private def box27686_17_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram29_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram29_right : Option (Grid 12) := box27686_17_gram29_rightRows.map Grid.ofRows
private theorem box27686_17_gram29_right_eq : splitChild? row27686Orientation.signs box27686_17_gram29_run0 0 0 1 10 (91901038730146) true = box27686_17_gram29_right := by decide +kernel

private def box27686_17_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram29_left.bind (run row27686Orientation.signs 7 0x73a88793a341987087a3a471a341))).map Grid.toRows)
private def box27686_17_gram30_run0 : Option (Grid 12) := box27686_17_gram30_run0Rows.map Grid.ofRows
private theorem box27686_17_gram30_run0_eq : (box27686_17_gram29_left.bind (run row27686Orientation.signs 7 0x73a88793a341987087a3a471a341)) = box27686_17_gram30_run0 := by decide +kernel

private theorem box27686_17_gram30_run : box27686_17_gram29_left.bind (run row27686Orientation.signs 7 0x73a88793a341987087a3a471a341) = box27686_17_gram30_run0 :=
  box27686_17_gram30_run0_eq

def box27686_17_gram30 : Tree 12 := .close 7 0x73a88793a341987087a3a471a341
private theorem box27686_17_gram30_checked : box27686_17_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram30_run (by decide +kernel)

private def box27686_17_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram29_right.bind (run row27686Orientation.signs 18 0xa983a341a4909870a370a940a09787a3a983a341a041a970987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_17_gram31_run0 : Option (Grid 12) := box27686_17_gram31_run0Rows.map Grid.ofRows
private theorem box27686_17_gram31_run0_eq : (box27686_17_gram29_right.bind (run row27686Orientation.signs 18 0xa983a341a4909870a370a940a09787a3a983a341a041a970987087a380a3a471a341a041)) = box27686_17_gram31_run0 := by decide +kernel

private theorem box27686_17_gram31_run : box27686_17_gram29_right.bind (run row27686Orientation.signs 18 0xa983a341a4909870a370a940a09787a3a983a341a041a970987087a380a3a471a341a041) = box27686_17_gram31_run0 :=
  box27686_17_gram31_run0_eq

def box27686_17_gram31 : Tree 12 := .close 18 0xa983a341a4909870a370a940a09787a3a983a341a041a970987087a380a3a471a341a041
private theorem box27686_17_gram31_checked : box27686_17_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram29_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram31_run (by decide +kernel)

def box27686_17_gram29 : Tree 12 := .split 22 0x80919740914091739073a471403197407130437170314031713090734371a071703197407130703143707130 1 10 (91901038730146) box27686_17_gram30 box27686_17_gram31
private theorem box27686_17_gram29_checked : box27686_17_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram29_run box27686_17_gram29_left_eq box27686_17_gram29_right_eq box27686_17_gram30_checked box27686_17_gram31_checked

def box27686_17_gram27 : Tree 12 := .split 1 0xa974 3 7 (-55197468148198) box27686_17_gram28 box27686_17_gram29
private theorem box27686_17_gram27_checked : box27686_17_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram27_run box27686_17_gram27_left_eq box27686_17_gram27_right_eq box27686_17_gram28_checked box27686_17_gram29_checked

def box27686_17_gram25 : Tree 12 := .split 10 0x43919174547195412170974075a1547175417041 1 10 (68858685215994) box27686_17_gram26 box27686_17_gram27
private theorem box27686_17_gram25_checked : box27686_17_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram25_run box27686_17_gram25_left_eq box27686_17_gram25_right_eq box27686_17_gram26_checked box27686_17_gram27_checked

private def box27686_17_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram24_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_17_gram32_run0 : Option (Grid 12) := box27686_17_gram32_run0Rows.map Grid.ofRows
private theorem box27686_17_gram32_run0_eq : (box27686_17_gram24_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_17_gram32_run0 := by decide +kernel

private theorem box27686_17_gram32_run : box27686_17_gram24_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_17_gram32_run0 :=
  box27686_17_gram32_run0_eq

private def box27686_17_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram32_run0 0 0 1 10 (68858685215994) false).map Grid.toRows)
private def box27686_17_gram32_left : Option (Grid 12) := box27686_17_gram32_leftRows.map Grid.ofRows
private theorem box27686_17_gram32_left_eq : splitChild? row27686Orientation.signs box27686_17_gram32_run0 0 0 1 10 (68858685215994) false = box27686_17_gram32_left := by decide +kernel

private def box27686_17_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram32_run0 0 0 1 10 (68858685215994) true).map Grid.toRows)
private def box27686_17_gram32_right : Option (Grid 12) := box27686_17_gram32_rightRows.map Grid.ofRows
private theorem box27686_17_gram32_right_eq : splitChild? row27686Orientation.signs box27686_17_gram32_run0 0 0 1 10 (68858685215994) true = box27686_17_gram32_right := by decide +kernel

private def box27686_17_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_17_gram33_run0 : Option (Grid 12) := box27686_17_gram33_run0Rows.map Grid.ofRows
private theorem box27686_17_gram33_run0_eq : (box27686_17_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_17_gram33_run0 := by decide +kernel

private theorem box27686_17_gram33_run : box27686_17_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_17_gram33_run0 :=
  box27686_17_gram33_run0_eq

private def box27686_17_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram33_run0 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram33_left : Option (Grid 12) := box27686_17_gram33_leftRows.map Grid.ofRows
private theorem box27686_17_gram33_left_eq : splitChild? row27686Orientation.signs box27686_17_gram33_run0 0 0 3 7 (-55197468148198) false = box27686_17_gram33_left := by decide +kernel

private def box27686_17_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram33_run0 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram33_right : Option (Grid 12) := box27686_17_gram33_rightRows.map Grid.ofRows
private theorem box27686_17_gram33_right_eq : splitChild? row27686Orientation.signs box27686_17_gram33_run0 0 0 3 7 (-55197468148198) true = box27686_17_gram33_right := by decide +kernel

private def box27686_17_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram33_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_17_gram34_run0 : Option (Grid 12) := box27686_17_gram34_run0Rows.map Grid.ofRows
private theorem box27686_17_gram34_run0_eq : (box27686_17_gram33_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_17_gram34_run0 := by decide +kernel

private theorem box27686_17_gram34_run : box27686_17_gram33_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_17_gram34_run0 :=
  box27686_17_gram34_run0_eq

private def box27686_17_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram34_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram34_left : Option (Grid 12) := box27686_17_gram34_leftRows.map Grid.ofRows
private theorem box27686_17_gram34_left_eq : splitChild? row27686Orientation.signs box27686_17_gram34_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram34_left := by decide +kernel

private def box27686_17_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram34_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram34_right : Option (Grid 12) := box27686_17_gram34_rightRows.map Grid.ofRows
private theorem box27686_17_gram34_right_eq : splitChild? row27686Orientation.signs box27686_17_gram34_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram34_right := by decide +kernel

private def box27686_17_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram34_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_17_gram35_run0 : Option (Grid 12) := box27686_17_gram35_run0Rows.map Grid.ofRows
private theorem box27686_17_gram35_run0_eq : (box27686_17_gram34_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_17_gram35_run0 := by decide +kernel

private theorem box27686_17_gram35_run : box27686_17_gram34_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_17_gram35_run0 :=
  box27686_17_gram35_run0_eq

def box27686_17_gram35 : Tree 12 := .close 3 0x714343717341
private theorem box27686_17_gram35_checked : box27686_17_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram34_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram35_run (by decide +kernel)

private def box27686_17_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram34_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371))).map Grid.toRows)
private def box27686_17_gram36_run0 : Option (Grid 12) := box27686_17_gram36_run0Rows.map Grid.ofRows
private theorem box27686_17_gram36_run0_eq : (box27686_17_gram34_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371)) = box27686_17_gram36_run0 := by decide +kernel

private theorem box27686_17_gram36_run : box27686_17_gram34_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371) = box27686_17_gram36_run0 :=
  box27686_17_gram36_run0_eq

def box27686_17_gram36 : Tree 12 := .close 4 0x734143a7a471a371
private theorem box27686_17_gram36_checked : box27686_17_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram34_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram36_run (by decide +kernel)

def box27686_17_gram34 : Tree 12 := .split 1 0x4375 1 7 (-137985745758452) box27686_17_gram35 box27686_17_gram36
private theorem box27686_17_gram34_checked : box27686_17_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram33_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram34_run box27686_17_gram34_left_eq box27686_17_gram34_right_eq box27686_17_gram35_checked box27686_17_gram36_checked

private theorem box27686_17_gram37_run : box27686_17_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram33_right

private def box27686_17_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram33_right 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram37_left : Option (Grid 12) := box27686_17_gram37_leftRows.map Grid.ofRows
private theorem box27686_17_gram37_left_eq : splitChild? row27686Orientation.signs box27686_17_gram33_right 0 0 1 7 (-137985745758452) false = box27686_17_gram37_left := by decide +kernel

private def box27686_17_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram33_right 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram37_right : Option (Grid 12) := box27686_17_gram37_rightRows.map Grid.ofRows
private theorem box27686_17_gram37_right_eq : splitChild? row27686Orientation.signs box27686_17_gram33_right 0 0 1 7 (-137985745758452) true = box27686_17_gram37_right := by decide +kernel

private def box27686_17_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram37_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_17_gram38_run0 : Option (Grid 12) := box27686_17_gram38_run0Rows.map Grid.ofRows
private theorem box27686_17_gram38_run0_eq : (box27686_17_gram37_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_17_gram38_run0 := by decide +kernel

private theorem box27686_17_gram38_run : box27686_17_gram37_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_17_gram38_run0 :=
  box27686_17_gram38_run0_eq

def box27686_17_gram38 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_17_gram38_checked : box27686_17_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram38_run (by decide +kernel)

private def box27686_17_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram37_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031))).map Grid.toRows)
private def box27686_17_gram39_run0 : Option (Grid 12) := box27686_17_gram39_run0Rows.map Grid.ofRows
private theorem box27686_17_gram39_run0_eq : (box27686_17_gram37_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031)) = box27686_17_gram39_run0 := by decide +kernel

private theorem box27686_17_gram39_run : box27686_17_gram37_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031) = box27686_17_gram39_run0 :=
  box27686_17_gram39_run0_eq

def box27686_17_gram39 : Tree 12 := .close 10 0x73a8879398319173974097419173a37197417031
private theorem box27686_17_gram39_checked : box27686_17_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram39_run (by decide +kernel)

def box27686_17_gram37 : Tree 12 := .split 0 0x0 1 7 (-137985745758452) box27686_17_gram38 box27686_17_gram39
private theorem box27686_17_gram37_checked : box27686_17_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram37_run box27686_17_gram37_left_eq box27686_17_gram37_right_eq box27686_17_gram38_checked box27686_17_gram39_checked

def box27686_17_gram33 : Tree 12 := .split 2 0x75a154a1 3 7 (-55197468148198) box27686_17_gram34 box27686_17_gram37
private theorem box27686_17_gram33_checked : box27686_17_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram33_run box27686_17_gram33_left_eq box27686_17_gram33_right_eq box27686_17_gram34_checked box27686_17_gram37_checked

private def box27686_17_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_17_gram40_run0 : Option (Grid 12) := box27686_17_gram40_run0Rows.map Grid.ofRows
private theorem box27686_17_gram40_run0_eq : (box27686_17_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_17_gram40_run0 := by decide +kernel

private theorem box27686_17_gram40_run : box27686_17_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_17_gram40_run0 :=
  box27686_17_gram40_run0_eq

private def box27686_17_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram40_run0 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram40_left : Option (Grid 12) := box27686_17_gram40_leftRows.map Grid.ofRows
private theorem box27686_17_gram40_left_eq : splitChild? row27686Orientation.signs box27686_17_gram40_run0 0 0 3 7 (-55197468148198) false = box27686_17_gram40_left := by decide +kernel

private def box27686_17_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram40_run0 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram40_right : Option (Grid 12) := box27686_17_gram40_rightRows.map Grid.ofRows
private theorem box27686_17_gram40_right_eq : splitChild? row27686Orientation.signs box27686_17_gram40_run0 0 0 3 7 (-55197468148198) true = box27686_17_gram40_right := by decide +kernel

private def box27686_17_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram40_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_17_gram41_run0 : Option (Grid 12) := box27686_17_gram41_run0Rows.map Grid.ofRows
private theorem box27686_17_gram41_run0_eq : (box27686_17_gram40_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_17_gram41_run0 := by decide +kernel

private theorem box27686_17_gram41_run : box27686_17_gram40_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_17_gram41_run0 :=
  box27686_17_gram41_run0_eq

private def box27686_17_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram41_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram41_left : Option (Grid 12) := box27686_17_gram41_leftRows.map Grid.ofRows
private theorem box27686_17_gram41_left_eq : splitChild? row27686Orientation.signs box27686_17_gram41_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram41_left := by decide +kernel

private def box27686_17_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram41_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram41_right : Option (Grid 12) := box27686_17_gram41_rightRows.map Grid.ofRows
private theorem box27686_17_gram41_right_eq : splitChild? row27686Orientation.signs box27686_17_gram41_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram41_right := by decide +kernel

private def box27686_17_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram41_left.bind (run row27686Orientation.signs 5 0x714343717341437575a1))).map Grid.toRows)
private def box27686_17_gram42_run0 : Option (Grid 12) := box27686_17_gram42_run0Rows.map Grid.ofRows
private theorem box27686_17_gram42_run0_eq : (box27686_17_gram41_left.bind (run row27686Orientation.signs 5 0x714343717341437575a1)) = box27686_17_gram42_run0 := by decide +kernel

private theorem box27686_17_gram42_run : box27686_17_gram41_left.bind (run row27686Orientation.signs 5 0x714343717341437575a1) = box27686_17_gram42_run0 :=
  box27686_17_gram42_run0_eq

def box27686_17_gram42 : Tree 12 := .close 5 0x714343717341437575a1
private theorem box27686_17_gram42_checked : box27686_17_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram41_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram42_run (by decide +kernel)

private def box27686_17_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram41_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341))).map Grid.toRows)
private def box27686_17_gram43_run0 : Option (Grid 12) := box27686_17_gram43_run0Rows.map Grid.ofRows
private theorem box27686_17_gram43_run0_eq : (box27686_17_gram41_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341)) = box27686_17_gram43_run0 := by decide +kernel

private theorem box27686_17_gram43_run : box27686_17_gram41_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341) = box27686_17_gram43_run0 :=
  box27686_17_gram43_run0_eq

def box27686_17_gram43 : Tree 12 := .close 6 0x7431437575a154a1a4717341
private theorem box27686_17_gram43_checked : box27686_17_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram41_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram43_run (by decide +kernel)

def box27686_17_gram41 : Tree 12 := .split 1 0x4375 1 7 (-137985745758452) box27686_17_gram42 box27686_17_gram43
private theorem box27686_17_gram41_checked : box27686_17_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram40_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram41_run box27686_17_gram41_left_eq box27686_17_gram41_right_eq box27686_17_gram42_checked box27686_17_gram43_checked

private theorem box27686_17_gram44_run : box27686_17_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram40_right

private def box27686_17_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram40_right 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram44_left : Option (Grid 12) := box27686_17_gram44_leftRows.map Grid.ofRows
private theorem box27686_17_gram44_left_eq : splitChild? row27686Orientation.signs box27686_17_gram40_right 0 0 1 7 (-137985745758452) false = box27686_17_gram44_left := by decide +kernel

private def box27686_17_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram40_right 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram44_right : Option (Grid 12) := box27686_17_gram44_rightRows.map Grid.ofRows
private theorem box27686_17_gram44_right_eq : splitChild? row27686Orientation.signs box27686_17_gram40_right 0 0 1 7 (-137985745758452) true = box27686_17_gram44_right := by decide +kernel

private def box27686_17_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram44_left.bind (run row27686Orientation.signs 13 0x73a88793a34173419831917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_17_gram45_run0 : Option (Grid 12) := box27686_17_gram45_run0Rows.map Grid.ofRows
private theorem box27686_17_gram45_run0_eq : (box27686_17_gram44_left.bind (run row27686Orientation.signs 13 0x73a88793a34173419831917343714351974054a1a47197417031)) = box27686_17_gram45_run0 := by decide +kernel

private theorem box27686_17_gram45_run : box27686_17_gram44_left.bind (run row27686Orientation.signs 13 0x73a88793a34173419831917343714351974054a1a47197417031) = box27686_17_gram45_run0 :=
  box27686_17_gram45_run0_eq

def box27686_17_gram45 : Tree 12 := .close 13 0x73a88793a34173419831917343714351974054a1a47197417031
private theorem box27686_17_gram45_checked : box27686_17_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram45_run (by decide +kernel)

private def box27686_17_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram44_right.bind (run row27686Orientation.signs 15 0x73a887939743a3717341983197409143437197414375917375a197417031))).map Grid.toRows)
private def box27686_17_gram46_run0 : Option (Grid 12) := box27686_17_gram46_run0Rows.map Grid.ofRows
private theorem box27686_17_gram46_run0_eq : (box27686_17_gram44_right.bind (run row27686Orientation.signs 15 0x73a887939743a3717341983197409143437197414375917375a197417031)) = box27686_17_gram46_run0 := by decide +kernel

private theorem box27686_17_gram46_run : box27686_17_gram44_right.bind (run row27686Orientation.signs 15 0x73a887939743a3717341983197409143437197414375917375a197417031) = box27686_17_gram46_run0 :=
  box27686_17_gram46_run0_eq

def box27686_17_gram46 : Tree 12 := .close 15 0x73a887939743a3717341983197409143437197414375917375a197417031
private theorem box27686_17_gram46_checked : box27686_17_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram46_run (by decide +kernel)

def box27686_17_gram44 : Tree 12 := .split 0 0x0 1 7 (-137985745758452) box27686_17_gram45 box27686_17_gram46
private theorem box27686_17_gram44_checked : box27686_17_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram44_run box27686_17_gram44_left_eq box27686_17_gram44_right_eq box27686_17_gram45_checked box27686_17_gram46_checked

def box27686_17_gram40 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-55197468148198) box27686_17_gram41 box27686_17_gram44
private theorem box27686_17_gram40_checked : box27686_17_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram32_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram40_run box27686_17_gram40_left_eq box27686_17_gram40_right_eq box27686_17_gram41_checked box27686_17_gram44_checked

def box27686_17_gram32 : Tree 12 := .split 1 0x5471 1 10 (68858685215994) box27686_17_gram33 box27686_17_gram40
private theorem box27686_17_gram32_checked : box27686_17_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram32_run box27686_17_gram32_left_eq box27686_17_gram32_right_eq box27686_17_gram33_checked box27686_17_gram40_checked

def box27686_17_gram24 : Tree 12 := .split 0 0x0 1 7 (-161028099272604) box27686_17_gram25 box27686_17_gram32
private theorem box27686_17_gram24_checked : box27686_17_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram23_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram24_run box27686_17_gram24_left_eq box27686_17_gram24_right_eq box27686_17_gram25_checked box27686_17_gram32_checked

private theorem box27686_17_gram47_run : box27686_17_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram23_right

private def box27686_17_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram23_right 0 0 1 7 (-161028099272604) false).map Grid.toRows)
private def box27686_17_gram47_left : Option (Grid 12) := box27686_17_gram47_leftRows.map Grid.ofRows
private theorem box27686_17_gram47_left_eq : splitChild? row27686Orientation.signs box27686_17_gram23_right 0 0 1 7 (-161028099272604) false = box27686_17_gram47_left := by decide +kernel

private def box27686_17_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram23_right 0 0 1 7 (-161028099272604) true).map Grid.toRows)
private def box27686_17_gram47_right : Option (Grid 12) := box27686_17_gram47_rightRows.map Grid.ofRows
private theorem box27686_17_gram47_right_eq : splitChild? row27686Orientation.signs box27686_17_gram23_right 0 0 1 7 (-161028099272604) true = box27686_17_gram47_right := by decide +kernel

private def box27686_17_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram47_left.bind (run row27686Orientation.signs 23 0x907370317321502171302130321070317321713021303210a9749541974092302130321021a75471327170417531))).map Grid.toRows)
private def box27686_17_gram48_run0 : Option (Grid 12) := box27686_17_gram48_run0Rows.map Grid.ofRows
private theorem box27686_17_gram48_run0_eq : (box27686_17_gram47_left.bind (run row27686Orientation.signs 23 0x907370317321502171302130321070317321713021303210a9749541974092302130321021a75471327170417531)) = box27686_17_gram48_run0 := by decide +kernel

private theorem box27686_17_gram48_run : box27686_17_gram47_left.bind (run row27686Orientation.signs 23 0x907370317321502171302130321070317321713021303210a9749541974092302130321021a75471327170417531) = box27686_17_gram48_run0 :=
  box27686_17_gram48_run0_eq

private def box27686_17_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram48_run0 0 0 1 10 (69554972014606) false).map Grid.toRows)
private def box27686_17_gram48_left : Option (Grid 12) := box27686_17_gram48_leftRows.map Grid.ofRows
private theorem box27686_17_gram48_left_eq : splitChild? row27686Orientation.signs box27686_17_gram48_run0 0 0 1 10 (69554972014606) false = box27686_17_gram48_left := by decide +kernel

private def box27686_17_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram48_run0 0 0 1 10 (69554972014606) true).map Grid.toRows)
private def box27686_17_gram48_right : Option (Grid 12) := box27686_17_gram48_rightRows.map Grid.ofRows
private theorem box27686_17_gram48_right_eq : splitChild? row27686Orientation.signs box27686_17_gram48_run0 0 0 1 10 (69554972014606) true = box27686_17_gram48_right := by decide +kernel

private def box27686_17_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram48_left.bind (run row27686Orientation.signs 18 0x98739852873282a1a25185217321321052a721a795739273a15275a152a1a271a2519740))).map Grid.toRows)
private def box27686_17_gram49_run0 : Option (Grid 12) := box27686_17_gram49_run0Rows.map Grid.ofRows
private theorem box27686_17_gram49_run0_eq : (box27686_17_gram48_left.bind (run row27686Orientation.signs 18 0x98739852873282a1a25185217321321052a721a795739273a15275a152a1a271a2519740)) = box27686_17_gram49_run0 := by decide +kernel

private theorem box27686_17_gram49_run : box27686_17_gram48_left.bind (run row27686Orientation.signs 18 0x98739852873282a1a25185217321321052a721a795739273a15275a152a1a271a2519740) = box27686_17_gram49_run0 :=
  box27686_17_gram49_run0_eq

def box27686_17_gram49 : Tree 12 := .close 18 0x98739852873282a1a25185217321321052a721a795739273a15275a152a1a271a2519740
private theorem box27686_17_gram49_checked : box27686_17_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram49_run (by decide +kernel)

private def box27686_17_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram48_right.bind (run row27686Orientation.signs 3 0xa47143709740))).map Grid.toRows)
private def box27686_17_gram50_run0 : Option (Grid 12) := box27686_17_gram50_run0Rows.map Grid.ofRows
private theorem box27686_17_gram50_run0_eq : (box27686_17_gram48_right.bind (run row27686Orientation.signs 3 0xa47143709740)) = box27686_17_gram50_run0 := by decide +kernel

private theorem box27686_17_gram50_run : box27686_17_gram48_right.bind (run row27686Orientation.signs 3 0xa47143709740) = box27686_17_gram50_run0 :=
  box27686_17_gram50_run0_eq

private def box27686_17_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram50_run0 0 0 1 10 (92249182129452) false).map Grid.toRows)
private def box27686_17_gram50_left : Option (Grid 12) := box27686_17_gram50_leftRows.map Grid.ofRows
private theorem box27686_17_gram50_left_eq : splitChild? row27686Orientation.signs box27686_17_gram50_run0 0 0 1 10 (92249182129452) false = box27686_17_gram50_left := by decide +kernel

private def box27686_17_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram50_run0 0 0 1 10 (92249182129452) true).map Grid.toRows)
private def box27686_17_gram50_right : Option (Grid 12) := box27686_17_gram50_rightRows.map Grid.ofRows
private theorem box27686_17_gram50_right_eq : splitChild? row27686Orientation.signs box27686_17_gram50_run0 0 0 1 10 (92249182129452) true = box27686_17_gram50_right := by decide +kernel

private def box27686_17_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram50_left.bind (run row27686Orientation.signs 13 0xa097a094a983a341a041a970987087a380a3a471a071a051a341))).map Grid.toRows)
private def box27686_17_gram51_run0 : Option (Grid 12) := box27686_17_gram51_run0Rows.map Grid.ofRows
private theorem box27686_17_gram51_run0_eq : (box27686_17_gram50_left.bind (run row27686Orientation.signs 13 0xa097a094a983a341a041a970987087a380a3a471a071a051a341)) = box27686_17_gram51_run0 := by decide +kernel

private theorem box27686_17_gram51_run : box27686_17_gram50_left.bind (run row27686Orientation.signs 13 0xa097a094a983a341a041a970987087a380a3a471a071a051a341) = box27686_17_gram51_run0 :=
  box27686_17_gram51_run0_eq

def box27686_17_gram51 : Tree 12 := .close 13 0xa097a094a983a341a041a970987087a380a3a471a071a051a341
private theorem box27686_17_gram51_checked : box27686_17_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram50_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram51_run (by decide +kernel)

private def box27686_17_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram50_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_17_gram52_run0 : Option (Grid 12) := box27686_17_gram52_run0Rows.map Grid.ofRows
private theorem box27686_17_gram52_run0_eq : (box27686_17_gram50_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_17_gram52_run0 := by decide +kernel

private theorem box27686_17_gram52_run : box27686_17_gram50_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_17_gram52_run0 :=
  box27686_17_gram52_run0_eq

private def box27686_17_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram52_run0 0 0 3 7 (-13845776830975) false).map Grid.toRows)
private def box27686_17_gram52_left : Option (Grid 12) := box27686_17_gram52_leftRows.map Grid.ofRows
private theorem box27686_17_gram52_left_eq : splitChild? row27686Orientation.signs box27686_17_gram52_run0 0 0 3 7 (-13845776830975) false = box27686_17_gram52_left := by decide +kernel

private def box27686_17_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram52_run0 0 0 3 7 (-13845776830975) true).map Grid.toRows)
private def box27686_17_gram52_right : Option (Grid 12) := box27686_17_gram52_rightRows.map Grid.ofRows
private theorem box27686_17_gram52_right_eq : splitChild? row27686Orientation.signs box27686_17_gram52_run0 0 0 3 7 (-13845776830975) true = box27686_17_gram52_right := by decide +kernel

private def box27686_17_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram52_left.bind (run row27686Orientation.signs 16 0xa097a094a9839073a471a97098709740713087a380a3a341a041703140314370))).map Grid.toRows)
private def box27686_17_gram53_run0 : Option (Grid 12) := box27686_17_gram53_run0Rows.map Grid.ofRows
private theorem box27686_17_gram53_run0_eq : (box27686_17_gram52_left.bind (run row27686Orientation.signs 16 0xa097a094a9839073a471a97098709740713087a380a3a341a041703140314370)) = box27686_17_gram53_run0 := by decide +kernel

private theorem box27686_17_gram53_run : box27686_17_gram52_left.bind (run row27686Orientation.signs 16 0xa097a094a9839073a471a97098709740713087a380a3a341a041703140314370) = box27686_17_gram53_run0 :=
  box27686_17_gram53_run0_eq

def box27686_17_gram53 : Tree 12 := .close 16 0xa097a094a9839073a471a97098709740713087a380a3a341a041703140314370
private theorem box27686_17_gram53_checked : box27686_17_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram52_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram53_run (by decide +kernel)

private def box27686_17_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram52_right.bind (run row27686Orientation.signs 15 0xa983a372a271a970987097407130213087a380a3a07390733271a3417031))).map Grid.toRows)
private def box27686_17_gram54_run0 : Option (Grid 12) := box27686_17_gram54_run0Rows.map Grid.ofRows
private theorem box27686_17_gram54_run0_eq : (box27686_17_gram52_right.bind (run row27686Orientation.signs 15 0xa983a372a271a970987097407130213087a380a3a07390733271a3417031)) = box27686_17_gram54_run0 := by decide +kernel

private theorem box27686_17_gram54_run : box27686_17_gram52_right.bind (run row27686Orientation.signs 15 0xa983a372a271a970987097407130213087a380a3a07390733271a3417031) = box27686_17_gram54_run0 :=
  box27686_17_gram54_run0_eq

def box27686_17_gram54 : Tree 12 := .close 15 0xa983a372a271a970987097407130213087a380a3a07390733271a3417031
private theorem box27686_17_gram54_checked : box27686_17_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram54_run (by decide +kernel)

def box27686_17_gram52 : Tree 12 := .split 1 0xa051 3 7 (-13845776830975) box27686_17_gram53 box27686_17_gram54
private theorem box27686_17_gram52_checked : box27686_17_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram52_run box27686_17_gram52_left_eq box27686_17_gram52_right_eq box27686_17_gram53_checked box27686_17_gram54_checked

def box27686_17_gram50 : Tree 12 := .split 3 0xa47143709740 1 10 (92249182129452) box27686_17_gram51 box27686_17_gram52
private theorem box27686_17_gram50_checked : box27686_17_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram50_run box27686_17_gram50_left_eq box27686_17_gram50_right_eq box27686_17_gram51_checked box27686_17_gram52_checked

def box27686_17_gram48 : Tree 12 := .split 23 0x907370317321502171302130321070317321713021303210a9749541974092302130321021a75471327170417531 1 10 (69554972014606) box27686_17_gram49 box27686_17_gram50
private theorem box27686_17_gram48_checked : box27686_17_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram47_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram48_run box27686_17_gram48_left_eq box27686_17_gram48_right_eq box27686_17_gram49_checked box27686_17_gram50_checked

private theorem box27686_17_gram55_run : box27686_17_gram47_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram47_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram47_right

private def box27686_17_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram47_right 0 0 1 10 (68858685215994) false).map Grid.toRows)
private def box27686_17_gram55_left : Option (Grid 12) := box27686_17_gram55_leftRows.map Grid.ofRows
private theorem box27686_17_gram55_left_eq : splitChild? row27686Orientation.signs box27686_17_gram47_right 0 0 1 10 (68858685215994) false = box27686_17_gram55_left := by decide +kernel

private def box27686_17_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram47_right 0 0 1 10 (68858685215994) true).map Grid.toRows)
private def box27686_17_gram55_right : Option (Grid 12) := box27686_17_gram55_rightRows.map Grid.ofRows
private theorem box27686_17_gram55_right_eq : splitChild? row27686Orientation.signs box27686_17_gram47_right 0 0 1 10 (68858685215994) true = box27686_17_gram55_right := by decide +kernel

private def box27686_17_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram55_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_17_gram56_run0 : Option (Grid 12) := box27686_17_gram56_run0Rows.map Grid.ofRows
private theorem box27686_17_gram56_run0_eq : (box27686_17_gram55_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_17_gram56_run0 := by decide +kernel

private theorem box27686_17_gram56_run : box27686_17_gram55_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_17_gram56_run0 :=
  box27686_17_gram56_run0_eq

private def box27686_17_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram56_run0 0 0 3 7 (-7504690975634) false).map Grid.toRows)
private def box27686_17_gram56_left : Option (Grid 12) := box27686_17_gram56_leftRows.map Grid.ofRows
private theorem box27686_17_gram56_left_eq : splitChild? row27686Orientation.signs box27686_17_gram56_run0 0 0 3 7 (-7504690975634) false = box27686_17_gram56_left := by decide +kernel

private def box27686_17_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram56_run0 0 0 3 7 (-7504690975634) true).map Grid.toRows)
private def box27686_17_gram56_right : Option (Grid 12) := box27686_17_gram56_rightRows.map Grid.ofRows
private theorem box27686_17_gram56_right_eq : splitChild? row27686Orientation.signs box27686_17_gram56_run0 0 0 3 7 (-7504690975634) true = box27686_17_gram56_right := by decide +kernel

private theorem box27686_17_gram57_run : box27686_17_gram56_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram56_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram56_left

private def box27686_17_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram56_left 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram57_left : Option (Grid 12) := box27686_17_gram57_leftRows.map Grid.ofRows
private theorem box27686_17_gram57_left_eq : splitChild? row27686Orientation.signs box27686_17_gram56_left 0 0 1 7 (-137985745758452) false = box27686_17_gram57_left := by decide +kernel

private def box27686_17_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram56_left 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram57_right : Option (Grid 12) := box27686_17_gram57_rightRows.map Grid.ofRows
private theorem box27686_17_gram57_right_eq : splitChild? row27686Orientation.signs box27686_17_gram56_left 0 0 1 7 (-137985745758452) true = box27686_17_gram57_right := by decide +kernel

private def box27686_17_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram57_left.bind (run row27686Orientation.signs 16 0x8091983140319173437143709740914090734351a9419740a471547197417031))).map Grid.toRows)
private def box27686_17_gram58_run0 : Option (Grid 12) := box27686_17_gram58_run0Rows.map Grid.ofRows
private theorem box27686_17_gram58_run0_eq : (box27686_17_gram57_left.bind (run row27686Orientation.signs 16 0x8091983140319173437143709740914090734351a9419740a471547197417031)) = box27686_17_gram58_run0 := by decide +kernel

private theorem box27686_17_gram58_run : box27686_17_gram57_left.bind (run row27686Orientation.signs 16 0x8091983140319173437143709740914090734351a9419740a471547197417031) = box27686_17_gram58_run0 :=
  box27686_17_gram58_run0_eq

private def box27686_17_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram58_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram58_left : Option (Grid 12) := box27686_17_gram58_leftRows.map Grid.ofRows
private theorem box27686_17_gram58_left_eq : splitChild? row27686Orientation.signs box27686_17_gram58_run0 0 0 1 10 (45816331701842) false = box27686_17_gram58_left := by decide +kernel

private def box27686_17_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram58_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram58_right : Option (Grid 12) := box27686_17_gram58_rightRows.map Grid.ofRows
private theorem box27686_17_gram58_right_eq : splitChild? row27686Orientation.signs box27686_17_gram58_run0 0 0 1 10 (45816331701842) true = box27686_17_gram58_right := by decide +kernel

private def box27686_17_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram58_left.bind (run row27686Orientation.signs 14 0x10a5a094a98398a1987087a380a3a983a083a341a0415041a971a471))).map Grid.toRows)
private def box27686_17_gram59_run0 : Option (Grid 12) := box27686_17_gram59_run0Rows.map Grid.ofRows
private theorem box27686_17_gram59_run0_eq : (box27686_17_gram58_left.bind (run row27686Orientation.signs 14 0x10a5a094a98398a1987087a380a3a983a083a341a0415041a971a471)) = box27686_17_gram59_run0 := by decide +kernel

private theorem box27686_17_gram59_run : box27686_17_gram58_left.bind (run row27686Orientation.signs 14 0x10a5a094a98398a1987087a380a3a983a083a341a0415041a971a471) = box27686_17_gram59_run0 :=
  box27686_17_gram59_run0_eq

def box27686_17_gram59 : Tree 12 := .close 14 0x10a5a094a98398a1987087a380a3a983a083a341a0415041a971a471
private theorem box27686_17_gram59_checked : box27686_17_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram58_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram59_run (by decide +kernel)

private def box27686_17_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram58_right.bind (run row27686Orientation.signs 12 0xa094a98398a1a940981091a480a3a983a083a341a041a471))).map Grid.toRows)
private def box27686_17_gram60_run0 : Option (Grid 12) := box27686_17_gram60_run0Rows.map Grid.ofRows
private theorem box27686_17_gram60_run0_eq : (box27686_17_gram58_right.bind (run row27686Orientation.signs 12 0xa094a98398a1a940981091a480a3a983a083a341a041a471)) = box27686_17_gram60_run0 := by decide +kernel

private theorem box27686_17_gram60_run : box27686_17_gram58_right.bind (run row27686Orientation.signs 12 0xa094a98398a1a940981091a480a3a983a083a341a041a471) = box27686_17_gram60_run0 :=
  box27686_17_gram60_run0_eq

def box27686_17_gram60 : Tree 12 := .close 12 0xa094a98398a1a940981091a480a3a983a083a341a041a471
private theorem box27686_17_gram60_checked : box27686_17_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram58_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram60_run (by decide +kernel)

def box27686_17_gram58 : Tree 12 := .split 16 0x8091983140319173437143709740914090734351a9419740a471547197417031 1 10 (45816331701842) box27686_17_gram59 box27686_17_gram60
private theorem box27686_17_gram58_checked : box27686_17_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram58_run box27686_17_gram58_left_eq box27686_17_gram58_right_eq box27686_17_gram59_checked box27686_17_gram60_checked

private def box27686_17_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram57_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_17_gram61_run0 : Option (Grid 12) := box27686_17_gram61_run0Rows.map Grid.ofRows
private theorem box27686_17_gram61_run0_eq : (box27686_17_gram57_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_17_gram61_run0 := by decide +kernel

private theorem box27686_17_gram61_run : box27686_17_gram57_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_17_gram61_run0 :=
  box27686_17_gram61_run0_eq

private def box27686_17_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram61_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram61_left : Option (Grid 12) := box27686_17_gram61_leftRows.map Grid.ofRows
private theorem box27686_17_gram61_left_eq : splitChild? row27686Orientation.signs box27686_17_gram61_run0 0 0 1 10 (45816331701842) false = box27686_17_gram61_left := by decide +kernel

private def box27686_17_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram61_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram61_right : Option (Grid 12) := box27686_17_gram61_rightRows.map Grid.ofRows
private theorem box27686_17_gram61_right_eq : splitChild? row27686Orientation.signs box27686_17_gram61_run0 0 0 1 10 (45816331701842) true = box27686_17_gram61_right := by decide +kernel

private def box27686_17_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram62_run0 : Option (Grid 12) := box27686_17_gram62_run0Rows.map Grid.ofRows
private theorem box27686_17_gram62_run0_eq : (box27686_17_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471)) = box27686_17_gram62_run0 := by decide +kernel

private theorem box27686_17_gram62_run : box27686_17_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471) = box27686_17_gram62_run0 :=
  box27686_17_gram62_run0_eq

def box27686_17_gram62 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471
private theorem box27686_17_gram62_checked : box27686_17_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram62_run (by decide +kernel)

private def box27686_17_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram61_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram63_run0 : Option (Grid 12) := box27686_17_gram63_run0Rows.map Grid.ofRows
private theorem box27686_17_gram63_run0_eq : (box27686_17_gram61_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471)) = box27686_17_gram63_run0 := by decide +kernel

private theorem box27686_17_gram63_run : box27686_17_gram61_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471) = box27686_17_gram63_run0 :=
  box27686_17_gram63_run0_eq

def box27686_17_gram63 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471
private theorem box27686_17_gram63_checked : box27686_17_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram63_run (by decide +kernel)

def box27686_17_gram61 : Tree 12 := .split 1 0x7031 1 10 (45816331701842) box27686_17_gram62 box27686_17_gram63
private theorem box27686_17_gram61_checked : box27686_17_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram61_run box27686_17_gram61_left_eq box27686_17_gram61_right_eq box27686_17_gram62_checked box27686_17_gram63_checked

def box27686_17_gram57 : Tree 12 := .split 0 0x0 1 7 (-137985745758452) box27686_17_gram58 box27686_17_gram61
private theorem box27686_17_gram57_checked : box27686_17_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram57_run box27686_17_gram57_left_eq box27686_17_gram57_right_eq box27686_17_gram58_checked box27686_17_gram61_checked

private def box27686_17_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram56_right.bind (run row27686Orientation.signs 2 0x91737653))).map Grid.toRows)
private def box27686_17_gram64_run0 : Option (Grid 12) := box27686_17_gram64_run0Rows.map Grid.ofRows
private theorem box27686_17_gram64_run0_eq : (box27686_17_gram56_right.bind (run row27686Orientation.signs 2 0x91737653)) = box27686_17_gram64_run0 := by decide +kernel

private theorem box27686_17_gram64_run : box27686_17_gram56_right.bind (run row27686Orientation.signs 2 0x91737653) = box27686_17_gram64_run0 :=
  box27686_17_gram64_run0_eq

private def box27686_17_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram64_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram64_left : Option (Grid 12) := box27686_17_gram64_leftRows.map Grid.ofRows
private theorem box27686_17_gram64_left_eq : splitChild? row27686Orientation.signs box27686_17_gram64_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram64_left := by decide +kernel

private def box27686_17_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram64_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram64_right : Option (Grid 12) := box27686_17_gram64_rightRows.map Grid.ofRows
private theorem box27686_17_gram64_right_eq : splitChild? row27686Orientation.signs box27686_17_gram64_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram64_right := by decide +kernel

private def box27686_17_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram64_left.bind (run row27686Orientation.signs 24 0x756363976173637296706370974090737653637243716370437097406320321021a77653607275a1a471327197417031))).map Grid.toRows)
private def box27686_17_gram65_run0 : Option (Grid 12) := box27686_17_gram65_run0Rows.map Grid.ofRows
private theorem box27686_17_gram65_run0_eq : (box27686_17_gram64_left.bind (run row27686Orientation.signs 24 0x756363976173637296706370974090737653637243716370437097406320321021a77653607275a1a471327197417031)) = box27686_17_gram65_run0 := by decide +kernel

private theorem box27686_17_gram65_run : box27686_17_gram64_left.bind (run row27686Orientation.signs 24 0x756363976173637296706370974090737653637243716370437097406320321021a77653607275a1a471327197417031) = box27686_17_gram65_run0 :=
  box27686_17_gram65_run0_eq

private def box27686_17_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram65_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram65_left : Option (Grid 12) := box27686_17_gram65_leftRows.map Grid.ofRows
private theorem box27686_17_gram65_left_eq : splitChild? row27686Orientation.signs box27686_17_gram65_run0 0 0 1 10 (45816331701842) false = box27686_17_gram65_left := by decide +kernel

private def box27686_17_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram65_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram65_right : Option (Grid 12) := box27686_17_gram65_rightRows.map Grid.ofRows
private theorem box27686_17_gram65_right_eq : splitChild? row27686Orientation.signs box27686_17_gram65_run0 0 0 1 10 (45816331701842) true = box27686_17_gram65_right := by decide +kernel

private def box27686_17_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram65_left.bind (run row27686Orientation.signs 23 0x21a882a721a7827687a38793986386a1a271a651a251a341637021a761a5a6756375a27596735273765375a1a471))).map Grid.toRows)
private def box27686_17_gram66_run0 : Option (Grid 12) := box27686_17_gram66_run0Rows.map Grid.ofRows
private theorem box27686_17_gram66_run0_eq : (box27686_17_gram65_left.bind (run row27686Orientation.signs 23 0x21a882a721a7827687a38793986386a1a271a651a251a341637021a761a5a6756375a27596735273765375a1a471)) = box27686_17_gram66_run0 := by decide +kernel

private theorem box27686_17_gram66_run : box27686_17_gram65_left.bind (run row27686Orientation.signs 23 0x21a882a721a7827687a38793986386a1a271a651a251a341637021a761a5a6756375a27596735273765375a1a471) = box27686_17_gram66_run0 :=
  box27686_17_gram66_run0_eq

def box27686_17_gram66 : Tree 12 := .close 23 0x21a882a721a7827687a38793986386a1a271a651a251a341637021a761a5a6756375a27596735273765375a1a471
private theorem box27686_17_gram66_checked : box27686_17_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram66_run (by decide +kernel)

private def box27686_17_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram65_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_17_gram67_run0 : Option (Grid 12) := box27686_17_gram67_run0Rows.map Grid.ofRows
private theorem box27686_17_gram67_run0_eq : (box27686_17_gram65_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_17_gram67_run0 := by decide +kernel

private theorem box27686_17_gram67_run : box27686_17_gram65_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_17_gram67_run0 :=
  box27686_17_gram67_run0_eq

def box27686_17_gram67 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_17_gram67_checked : box27686_17_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram67_run (by decide +kernel)

def box27686_17_gram65 : Tree 12 := .split 24 0x756363976173637296706370974090737653637243716370437097406320321021a77653607275a1a471327197417031 1 10 (45816331701842) box27686_17_gram66 box27686_17_gram67
private theorem box27686_17_gram65_checked : box27686_17_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram65_run box27686_17_gram65_left_eq box27686_17_gram65_right_eq box27686_17_gram66_checked box27686_17_gram67_checked

private def box27686_17_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram64_right.bind (run row27686Orientation.signs 5 0x91739740547197417031))).map Grid.toRows)
private def box27686_17_gram68_run0 : Option (Grid 12) := box27686_17_gram68_run0Rows.map Grid.ofRows
private theorem box27686_17_gram68_run0_eq : (box27686_17_gram64_right.bind (run row27686Orientation.signs 5 0x91739740547197417031)) = box27686_17_gram68_run0 := by decide +kernel

private theorem box27686_17_gram68_run : box27686_17_gram64_right.bind (run row27686Orientation.signs 5 0x91739740547197417031) = box27686_17_gram68_run0 :=
  box27686_17_gram68_run0_eq

private def box27686_17_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram68_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram68_left : Option (Grid 12) := box27686_17_gram68_leftRows.map Grid.ofRows
private theorem box27686_17_gram68_left_eq : splitChild? row27686Orientation.signs box27686_17_gram68_run0 0 0 1 10 (45816331701842) false = box27686_17_gram68_left := by decide +kernel

private def box27686_17_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram68_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram68_right : Option (Grid 12) := box27686_17_gram68_rightRows.map Grid.ofRows
private theorem box27686_17_gram68_right_eq : splitChild? row27686Orientation.signs box27686_17_gram68_run0 0 0 1 10 (45816331701842) true = box27686_17_gram68_right := by decide +kernel

private def box27686_17_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_17_gram69_run0 : Option (Grid 12) := box27686_17_gram69_run0Rows.map Grid.ofRows
private theorem box27686_17_gram69_run0_eq : (box27686_17_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_17_gram69_run0 := by decide +kernel

private theorem box27686_17_gram69_run : box27686_17_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_17_gram69_run0 :=
  box27686_17_gram69_run0_eq

private def box27686_17_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram69_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram69_left : Option (Grid 12) := box27686_17_gram69_leftRows.map Grid.ofRows
private theorem box27686_17_gram69_left_eq : splitChild? row27686Orientation.signs box27686_17_gram69_run0 0 0 3 7 (4418503317507) false = box27686_17_gram69_left := by decide +kernel

private def box27686_17_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram69_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram69_right : Option (Grid 12) := box27686_17_gram69_rightRows.map Grid.ofRows
private theorem box27686_17_gram69_right_eq : splitChild? row27686Orientation.signs box27686_17_gram69_run0 0 0 3 7 (4418503317507) true = box27686_17_gram69_right := by decide +kernel

private def box27686_17_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram69_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a341917343714375a371))).map Grid.toRows)
private def box27686_17_gram70_run0 : Option (Grid 12) := box27686_17_gram70_run0Rows.map Grid.ofRows
private theorem box27686_17_gram70_run0_eq : (box27686_17_gram69_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a341917343714375a371)) = box27686_17_gram70_run0 := by decide +kernel

private theorem box27686_17_gram70_run : box27686_17_gram69_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a341917343714375a371) = box27686_17_gram70_run0 :=
  box27686_17_gram70_run0_eq

def box27686_17_gram70 : Tree 12 := .close 9 0x987387a1987187a3a341917343714375a371
private theorem box27686_17_gram70_checked : box27686_17_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram70_run (by decide +kernel)

private def box27686_17_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram69_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031))).map Grid.toRows)
private def box27686_17_gram71_run0 : Option (Grid 12) := box27686_17_gram71_run0Rows.map Grid.ofRows
private theorem box27686_17_gram71_run0_eq : (box27686_17_gram69_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031)) = box27686_17_gram71_run0 := by decide +kernel

private theorem box27686_17_gram71_run : box27686_17_gram69_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031) = box27686_17_gram71_run0 :=
  box27686_17_gram71_run0_eq

def box27686_17_gram71 : Tree 12 := .close 10 0x987387a19871974087a3a34143714370a3717031
private theorem box27686_17_gram71_checked : box27686_17_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram71_run (by decide +kernel)

def box27686_17_gram69 : Tree 12 := .split 3 0x437575a154a1 3 7 (4418503317507) box27686_17_gram70 box27686_17_gram71
private theorem box27686_17_gram69_checked : box27686_17_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram69_run box27686_17_gram69_left_eq box27686_17_gram69_right_eq box27686_17_gram70_checked box27686_17_gram71_checked

private def box27686_17_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram68_right.bind (run row27686Orientation.signs 12 0x981091749783807387a1987187a3a3414371435154a1a471))).map Grid.toRows)
private def box27686_17_gram72_run0 : Option (Grid 12) := box27686_17_gram72_run0Rows.map Grid.ofRows
private theorem box27686_17_gram72_run0_eq : (box27686_17_gram68_right.bind (run row27686Orientation.signs 12 0x981091749783807387a1987187a3a3414371435154a1a471)) = box27686_17_gram72_run0 := by decide +kernel

private theorem box27686_17_gram72_run : box27686_17_gram68_right.bind (run row27686Orientation.signs 12 0x981091749783807387a1987187a3a3414371435154a1a471) = box27686_17_gram72_run0 :=
  box27686_17_gram72_run0_eq

def box27686_17_gram72 : Tree 12 := .close 12 0x981091749783807387a1987187a3a3414371435154a1a471
private theorem box27686_17_gram72_checked : box27686_17_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram68_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram72_run (by decide +kernel)

def box27686_17_gram68 : Tree 12 := .split 5 0x91739740547197417031 1 10 (45816331701842) box27686_17_gram69 box27686_17_gram72
private theorem box27686_17_gram68_checked : box27686_17_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram68_run box27686_17_gram68_left_eq box27686_17_gram68_right_eq box27686_17_gram69_checked box27686_17_gram72_checked

def box27686_17_gram64 : Tree 12 := .split 2 0x91737653 1 7 (-137985745758452) box27686_17_gram65 box27686_17_gram68
private theorem box27686_17_gram64_checked : box27686_17_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram64_run box27686_17_gram64_left_eq box27686_17_gram64_right_eq box27686_17_gram65_checked box27686_17_gram68_checked

def box27686_17_gram56 : Tree 12 := .split 1 0x75a1 3 7 (-7504690975634) box27686_17_gram57 box27686_17_gram64
private theorem box27686_17_gram56_checked : box27686_17_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram55_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram56_run box27686_17_gram56_left_eq box27686_17_gram56_right_eq box27686_17_gram57_checked box27686_17_gram64_checked

private theorem box27686_17_gram73_run : box27686_17_gram55_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram55_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram55_right

private def box27686_17_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram55_right 0 0 3 7 (-7504690975634) false).map Grid.toRows)
private def box27686_17_gram73_left : Option (Grid 12) := box27686_17_gram73_leftRows.map Grid.ofRows
private theorem box27686_17_gram73_left_eq : splitChild? row27686Orientation.signs box27686_17_gram55_right 0 0 3 7 (-7504690975634) false = box27686_17_gram73_left := by decide +kernel

private def box27686_17_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram55_right 0 0 3 7 (-7504690975634) true).map Grid.toRows)
private def box27686_17_gram73_right : Option (Grid 12) := box27686_17_gram73_rightRows.map Grid.ofRows
private theorem box27686_17_gram73_right_eq : splitChild? row27686Orientation.signs box27686_17_gram55_right 0 0 3 7 (-7504690975634) true = box27686_17_gram73_right := by decide +kernel

private theorem box27686_17_gram74_run : box27686_17_gram73_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram73_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram73_left

private def box27686_17_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram73_left 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram74_left : Option (Grid 12) := box27686_17_gram74_leftRows.map Grid.ofRows
private theorem box27686_17_gram74_left_eq : splitChild? row27686Orientation.signs box27686_17_gram73_left 0 0 1 7 (-137985745758452) false = box27686_17_gram74_left := by decide +kernel

private def box27686_17_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram73_left 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram74_right : Option (Grid 12) := box27686_17_gram74_rightRows.map Grid.ofRows
private theorem box27686_17_gram74_right_eq : splitChild? row27686Orientation.signs box27686_17_gram73_left 0 0 1 7 (-137985745758452) true = box27686_17_gram74_right := by decide +kernel

private def box27686_17_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram74_left.bind (run row27686Orientation.signs 18 0x809198319173907397409140907340319740a974907343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_17_gram75_run0 : Option (Grid 12) := box27686_17_gram75_run0Rows.map Grid.ofRows
private theorem box27686_17_gram75_run0_eq : (box27686_17_gram74_left.bind (run row27686Orientation.signs 18 0x809198319173907397409140907340319740a974907343714351974054a1a47197417031)) = box27686_17_gram75_run0 := by decide +kernel

private theorem box27686_17_gram75_run : box27686_17_gram74_left.bind (run row27686Orientation.signs 18 0x809198319173907397409140907340319740a974907343714351974054a1a47197417031) = box27686_17_gram75_run0 :=
  box27686_17_gram75_run0_eq

private def box27686_17_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram75_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram75_left : Option (Grid 12) := box27686_17_gram75_leftRows.map Grid.ofRows
private theorem box27686_17_gram75_left_eq : splitChild? row27686Orientation.signs box27686_17_gram75_run0 0 0 1 10 (91901038730146) false = box27686_17_gram75_left := by decide +kernel

private def box27686_17_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram75_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram75_right : Option (Grid 12) := box27686_17_gram75_rightRows.map Grid.ofRows
private theorem box27686_17_gram75_right_eq : splitChild? row27686Orientation.signs box27686_17_gram75_run0 0 0 1 10 (91901038730146) true = box27686_17_gram75_right := by decide +kernel

private def box27686_17_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram75_left.bind (run row27686Orientation.signs 11 0xa19791a4a983a341987087a380a3a083a471a341a041))).map Grid.toRows)
private def box27686_17_gram76_run0 : Option (Grid 12) := box27686_17_gram76_run0Rows.map Grid.ofRows
private theorem box27686_17_gram76_run0_eq : (box27686_17_gram75_left.bind (run row27686Orientation.signs 11 0xa19791a4a983a341987087a380a3a083a471a341a041)) = box27686_17_gram76_run0 := by decide +kernel

private theorem box27686_17_gram76_run : box27686_17_gram75_left.bind (run row27686Orientation.signs 11 0xa19791a4a983a341987087a380a3a083a471a341a041) = box27686_17_gram76_run0 :=
  box27686_17_gram76_run0_eq

def box27686_17_gram76 : Tree 12 := .close 11 0xa19791a4a983a341987087a380a3a083a471a341a041
private theorem box27686_17_gram76_checked : box27686_17_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram76_run (by decide +kernel)

private def box27686_17_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram75_right.bind (run row27686Orientation.signs 28 0xa983a34198a0a4909870a940a09487a3a983a341a490987087a380a3a983a341a4909870a94087a380a3a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_17_gram77_run0 : Option (Grid 12) := box27686_17_gram77_run0Rows.map Grid.ofRows
private theorem box27686_17_gram77_run0_eq : (box27686_17_gram75_right.bind (run row27686Orientation.signs 28 0xa983a34198a0a4909870a940a09487a3a983a341a490987087a380a3a983a341a4909870a94087a380a3a983a051a341a041504154a1a471)) = box27686_17_gram77_run0 := by decide +kernel

private theorem box27686_17_gram77_run : box27686_17_gram75_right.bind (run row27686Orientation.signs 28 0xa983a34198a0a4909870a940a09487a3a983a341a490987087a380a3a983a341a4909870a94087a380a3a983a051a341a041504154a1a471) = box27686_17_gram77_run0 :=
  box27686_17_gram77_run0_eq

def box27686_17_gram77 : Tree 12 := .close 28 0xa983a34198a0a4909870a940a09487a3a983a341a490987087a380a3a983a341a4909870a94087a380a3a983a051a341a041504154a1a471
private theorem box27686_17_gram77_checked : box27686_17_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram77_run (by decide +kernel)

def box27686_17_gram75 : Tree 12 := .split 18 0x809198319173907397409140907340319740a974907343714351974054a1a47197417031 1 10 (91901038730146) box27686_17_gram76 box27686_17_gram77
private theorem box27686_17_gram75_checked : box27686_17_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram74_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram75_run box27686_17_gram75_left_eq box27686_17_gram75_right_eq box27686_17_gram76_checked box27686_17_gram77_checked

private def box27686_17_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram74_right.bind (run row27686Orientation.signs 10 0x403191434371a941437575a154a1a47197417031))).map Grid.toRows)
private def box27686_17_gram78_run0 : Option (Grid 12) := box27686_17_gram78_run0Rows.map Grid.ofRows
private theorem box27686_17_gram78_run0_eq : (box27686_17_gram74_right.bind (run row27686Orientation.signs 10 0x403191434371a941437575a154a1a47197417031)) = box27686_17_gram78_run0 := by decide +kernel

private theorem box27686_17_gram78_run : box27686_17_gram74_right.bind (run row27686Orientation.signs 10 0x403191434371a941437575a154a1a47197417031) = box27686_17_gram78_run0 :=
  box27686_17_gram78_run0_eq

private def box27686_17_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram78_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram78_left : Option (Grid 12) := box27686_17_gram78_leftRows.map Grid.ofRows
private theorem box27686_17_gram78_left_eq : splitChild? row27686Orientation.signs box27686_17_gram78_run0 0 0 1 10 (91901038730146) false = box27686_17_gram78_left := by decide +kernel

private def box27686_17_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram78_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram78_right : Option (Grid 12) := box27686_17_gram78_rightRows.map Grid.ofRows
private theorem box27686_17_gram78_right_eq : splitChild? row27686Orientation.signs box27686_17_gram78_run0 0 0 1 10 (91901038730146) true = box27686_17_gram78_right := by decide +kernel

private def box27686_17_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram78_left.bind (run row27686Orientation.signs 7 0x907497839810807387a187a3a341))).map Grid.toRows)
private def box27686_17_gram79_run0 : Option (Grid 12) := box27686_17_gram79_run0Rows.map Grid.ofRows
private theorem box27686_17_gram79_run0_eq : (box27686_17_gram78_left.bind (run row27686Orientation.signs 7 0x907497839810807387a187a3a341)) = box27686_17_gram79_run0 := by decide +kernel

private theorem box27686_17_gram79_run : box27686_17_gram78_left.bind (run row27686Orientation.signs 7 0x907497839810807387a187a3a341) = box27686_17_gram79_run0 :=
  box27686_17_gram79_run0_eq

def box27686_17_gram79 : Tree 12 := .close 7 0x907497839810807387a187a3a341
private theorem box27686_17_gram79_checked : box27686_17_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram78_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram79_run (by decide +kernel)

private def box27686_17_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram78_right.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_17_gram80_run0 : Option (Grid 12) := box27686_17_gram80_run0Rows.map Grid.ofRows
private theorem box27686_17_gram80_run0_eq : (box27686_17_gram78_right.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_17_gram80_run0 := by decide +kernel

private theorem box27686_17_gram80_run : box27686_17_gram78_right.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_17_gram80_run0 :=
  box27686_17_gram80_run0_eq

private def box27686_17_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram80_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram80_left : Option (Grid 12) := box27686_17_gram80_leftRows.map Grid.ofRows
private theorem box27686_17_gram80_left_eq : splitChild? row27686Orientation.signs box27686_17_gram80_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram80_left := by decide +kernel

private def box27686_17_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram80_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram80_right : Option (Grid 12) := box27686_17_gram80_rightRows.map Grid.ofRows
private theorem box27686_17_gram80_right_eq : splitChild? row27686Orientation.signs box27686_17_gram80_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram80_right := by decide +kernel

private def box27686_17_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram80_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831974091734031974043717031))).map Grid.toRows)
private def box27686_17_gram81_run0 : Option (Grid 12) := box27686_17_gram81_run0Rows.map Grid.ofRows
private theorem box27686_17_gram81_run0_eq : (box27686_17_gram80_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831974091734031974043717031)) = box27686_17_gram81_run0 := by decide +kernel

private theorem box27686_17_gram81_run : box27686_17_gram80_left.bind (run row27686Orientation.signs 10 0x73a88793a3419831974091734031974043717031) = box27686_17_gram81_run0 :=
  box27686_17_gram81_run0_eq

def box27686_17_gram81 : Tree 12 := .close 10 0x73a88793a3419831974091734031974043717031
private theorem box27686_17_gram81_checked : box27686_17_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram81_run (by decide +kernel)

private def box27686_17_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram80_right.bind (run row27686Orientation.signs 32 0x87a3a341a490a9839871a341a49087a3a983a341a490a9839871a341a49087a3a983a341a490a9839871a94087a3a08380919740914091739073a341974090739740a3717031))).map Grid.toRows)
private def box27686_17_gram82_run0 : Option (Grid 12) := box27686_17_gram82_run0Rows.map Grid.ofRows
private theorem box27686_17_gram82_run0_eq : (box27686_17_gram80_right.bind (run row27686Orientation.signs 32 0x87a3a341a490a9839871a341a49087a3a983a341a490a9839871a341a49087a3a983a341a490a9839871a94087a3a08380919740914091739073a341974090739740a3717031)) = box27686_17_gram82_run0 := by decide +kernel

private def box27686_17_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram82_run0.bind (run row27686Orientation.signs 3 0x87a3a341a490))).map Grid.toRows)
private def box27686_17_gram82_run32 : Option (Grid 12) := box27686_17_gram82_run32Rows.map Grid.ofRows
private theorem box27686_17_gram82_run32_eq : (box27686_17_gram82_run0.bind (run row27686Orientation.signs 3 0x87a3a341a490)) = box27686_17_gram82_run32 := by decide +kernel

private theorem box27686_17_gram82_run : box27686_17_gram80_right.bind (run row27686Orientation.signs 35 0x87a3a341a490a9839871a341a49087a3a983a341a490a9839871a341a49087a3a983a341a490a9839871a94087a3a08380919740914091739073a341974090739740a3717031) = box27686_17_gram82_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a3a341a490a9839871a341a49087a3a983a341a490a9839871a341a49087a3a983a341a490a9839871a94087a3a08380919740914091739073a341974090739740a3717031 box27686_17_gram82_run0_eq (box27686_17_gram82_run32_eq)

private def box27686_17_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram82_run32 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram82_left : Option (Grid 12) := box27686_17_gram82_leftRows.map Grid.ofRows
private theorem box27686_17_gram82_left_eq : splitChild? row27686Orientation.signs box27686_17_gram82_run32 0 0 1 7 (-126464569001376) false = box27686_17_gram82_left := by decide +kernel

private def box27686_17_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram82_run32 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram82_right : Option (Grid 12) := box27686_17_gram82_rightRows.map Grid.ofRows
private theorem box27686_17_gram82_right_eq : splitChild? row27686Orientation.signs box27686_17_gram82_run32 0 0 1 7 (-126464569001376) true = box27686_17_gram82_right := by decide +kernel

private def box27686_17_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram82_left.bind (run row27686Orientation.signs 13 0x30a880a7a09487a380a38793a983a08390739871a471a3717031))).map Grid.toRows)
private def box27686_17_gram83_run0 : Option (Grid 12) := box27686_17_gram83_run0Rows.map Grid.ofRows
private theorem box27686_17_gram83_run0_eq : (box27686_17_gram82_left.bind (run row27686Orientation.signs 13 0x30a880a7a09487a380a38793a983a08390739871a471a3717031)) = box27686_17_gram83_run0 := by decide +kernel

private theorem box27686_17_gram83_run : box27686_17_gram82_left.bind (run row27686Orientation.signs 13 0x30a880a7a09487a380a38793a983a08390739871a471a3717031) = box27686_17_gram83_run0 :=
  box27686_17_gram83_run0_eq

def box27686_17_gram83 : Tree 12 := .close 13 0x30a880a7a09487a380a38793a983a08390739871a471a3717031
private theorem box27686_17_gram83_checked : box27686_17_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram83_run (by decide +kernel)

private def box27686_17_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram82_right.bind (run row27686Orientation.signs 7 0xa09790a4a094a9839871a471a371))).map Grid.toRows)
private def box27686_17_gram84_run0 : Option (Grid 12) := box27686_17_gram84_run0Rows.map Grid.ofRows
private theorem box27686_17_gram84_run0_eq : (box27686_17_gram82_right.bind (run row27686Orientation.signs 7 0xa09790a4a094a9839871a471a371)) = box27686_17_gram84_run0 := by decide +kernel

private theorem box27686_17_gram84_run : box27686_17_gram82_right.bind (run row27686Orientation.signs 7 0xa09790a4a094a9839871a471a371) = box27686_17_gram84_run0 :=
  box27686_17_gram84_run0_eq

def box27686_17_gram84 : Tree 12 := .close 7 0xa09790a4a094a9839871a471a371
private theorem box27686_17_gram84_checked : box27686_17_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram84_run (by decide +kernel)

def box27686_17_gram82 : Tree 12 := .split 35 0x87a3a341a490a9839871a341a49087a3a983a341a490a9839871a341a49087a3a983a341a490a9839871a94087a3a08380919740914091739073a341974090739740a3717031 1 7 (-126464569001376) box27686_17_gram83 box27686_17_gram84
private theorem box27686_17_gram82_checked : box27686_17_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram82_run box27686_17_gram82_left_eq box27686_17_gram82_right_eq box27686_17_gram83_checked box27686_17_gram84_checked

def box27686_17_gram80 : Tree 12 := .split 2 0xa041a471 3 7 (-19427885268775) box27686_17_gram81 box27686_17_gram82
private theorem box27686_17_gram80_checked : box27686_17_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram80_run box27686_17_gram80_left_eq box27686_17_gram80_right_eq box27686_17_gram81_checked box27686_17_gram82_checked

def box27686_17_gram78 : Tree 12 := .split 10 0x403191434371a941437575a154a1a47197417031 1 10 (91901038730146) box27686_17_gram79 box27686_17_gram80
private theorem box27686_17_gram78_checked : box27686_17_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram74_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram78_run box27686_17_gram78_left_eq box27686_17_gram78_right_eq box27686_17_gram79_checked box27686_17_gram80_checked

def box27686_17_gram74 : Tree 12 := .split 0 0x0 1 7 (-137985745758452) box27686_17_gram75 box27686_17_gram78
private theorem box27686_17_gram74_checked : box27686_17_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram74_run box27686_17_gram74_left_eq box27686_17_gram74_right_eq box27686_17_gram75_checked box27686_17_gram78_checked

private def box27686_17_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram73_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_17_gram85_run0 : Option (Grid 12) := box27686_17_gram85_run0Rows.map Grid.ofRows
private theorem box27686_17_gram85_run0_eq : (box27686_17_gram73_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_17_gram85_run0 := by decide +kernel

private theorem box27686_17_gram85_run : box27686_17_gram73_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_17_gram85_run0 :=
  box27686_17_gram85_run0_eq

private def box27686_17_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram85_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram85_left : Option (Grid 12) := box27686_17_gram85_leftRows.map Grid.ofRows
private theorem box27686_17_gram85_left_eq : splitChild? row27686Orientation.signs box27686_17_gram85_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram85_left := by decide +kernel

private def box27686_17_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram85_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram85_right : Option (Grid 12) := box27686_17_gram85_rightRows.map Grid.ofRows
private theorem box27686_17_gram85_right_eq : splitChild? row27686Orientation.signs box27686_17_gram85_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram85_right := by decide +kernel

private def box27686_17_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram85_left.bind (run row27686Orientation.signs 14 0x9073974090734371a9414370974091749173507375a1a47197417031))).map Grid.toRows)
private def box27686_17_gram86_run0 : Option (Grid 12) := box27686_17_gram86_run0Rows.map Grid.ofRows
private theorem box27686_17_gram86_run0_eq : (box27686_17_gram85_left.bind (run row27686Orientation.signs 14 0x9073974090734371a9414370974091749173507375a1a47197417031)) = box27686_17_gram86_run0 := by decide +kernel

private theorem box27686_17_gram86_run : box27686_17_gram85_left.bind (run row27686Orientation.signs 14 0x9073974090734371a9414370974091749173507375a1a47197417031) = box27686_17_gram86_run0 :=
  box27686_17_gram86_run0_eq

private def box27686_17_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram86_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram86_left : Option (Grid 12) := box27686_17_gram86_leftRows.map Grid.ofRows
private theorem box27686_17_gram86_left_eq : splitChild? row27686Orientation.signs box27686_17_gram86_run0 0 0 1 10 (91901038730146) false = box27686_17_gram86_left := by decide +kernel

private def box27686_17_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram86_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram86_right : Option (Grid 12) := box27686_17_gram86_rightRows.map Grid.ofRows
private theorem box27686_17_gram86_right_eq : splitChild? row27686Orientation.signs box27686_17_gram86_run0 0 0 1 10 (91901038730146) true = box27686_17_gram86_right := by decide +kernel

private def box27686_17_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram86_left.bind (run row27686Orientation.signs 22 0xa741a490a9809870a94090a880a7a0948793a98380739871a051a3415041a94087a3a07354a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram87_run0 : Option (Grid 12) := box27686_17_gram87_run0Rows.map Grid.ofRows
private theorem box27686_17_gram87_run0_eq : (box27686_17_gram86_left.bind (run row27686Orientation.signs 22 0xa741a490a9809870a94090a880a7a0948793a98380739871a051a3415041a94087a3a07354a1a471a051a341)) = box27686_17_gram87_run0 := by decide +kernel

private theorem box27686_17_gram87_run : box27686_17_gram86_left.bind (run row27686Orientation.signs 22 0xa741a490a9809870a94090a880a7a0948793a98380739871a051a3415041a94087a3a07354a1a471a051a341) = box27686_17_gram87_run0 :=
  box27686_17_gram87_run0_eq

def box27686_17_gram87 : Tree 12 := .close 22 0xa741a490a9809870a94090a880a7a0948793a98380739871a051a3415041a94087a3a07354a1a471a051a341
private theorem box27686_17_gram87_checked : box27686_17_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram87_run (by decide +kernel)

private def box27686_17_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram86_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341))).map Grid.toRows)
private def box27686_17_gram88_run0 : Option (Grid 12) := box27686_17_gram88_run0Rows.map Grid.ofRows
private theorem box27686_17_gram88_run0_eq : (box27686_17_gram86_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341)) = box27686_17_gram88_run0 := by decide +kernel

private theorem box27686_17_gram88_run : box27686_17_gram86_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341) = box27686_17_gram88_run0 :=
  box27686_17_gram88_run0_eq

private def box27686_17_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram88_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram88_left : Option (Grid 12) := box27686_17_gram88_leftRows.map Grid.ofRows
private theorem box27686_17_gram88_left_eq : splitChild? row27686Orientation.signs box27686_17_gram88_run0 0 0 3 7 (4418503317507) false = box27686_17_gram88_left := by decide +kernel

private def box27686_17_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram88_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram88_right : Option (Grid 12) := box27686_17_gram88_rightRows.map Grid.ofRows
private theorem box27686_17_gram88_right_eq : splitChild? row27686Orientation.signs box27686_17_gram88_run0 0 0 3 7 (4418503317507) true = box27686_17_gram88_right := by decide +kernel

private def box27686_17_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram88_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a4909870a94087a38793a98390738073a341a0419870974087a39073807343717031))).map Grid.toRows)
private def box27686_17_gram89_run0 : Option (Grid 12) := box27686_17_gram89_run0Rows.map Grid.ofRows
private theorem box27686_17_gram89_run0_eq : (box27686_17_gram88_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a4909870a94087a38793a98390738073a341a0419870974087a39073807343717031)) = box27686_17_gram89_run0 := by decide +kernel

private theorem box27686_17_gram89_run : box27686_17_gram88_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a4909870a94087a38793a98390738073a341a0419870974087a39073807343717031) = box27686_17_gram89_run0 :=
  box27686_17_gram89_run0_eq

def box27686_17_gram89 : Tree 12 := .close 21 0xa094a983a073a341a4909870a94087a38793a98390738073a341a0419870974087a39073807343717031
private theorem box27686_17_gram89_checked : box27686_17_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram88_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram89_run (by decide +kernel)

private def box27686_17_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram88_right.bind (run row27686Orientation.signs 10 0xa097a094a983a073a34198709740807343717031))).map Grid.toRows)
private def box27686_17_gram90_run0 : Option (Grid 12) := box27686_17_gram90_run0Rows.map Grid.ofRows
private theorem box27686_17_gram90_run0_eq : (box27686_17_gram88_right.bind (run row27686Orientation.signs 10 0xa097a094a983a073a34198709740807343717031)) = box27686_17_gram90_run0 := by decide +kernel

private theorem box27686_17_gram90_run : box27686_17_gram88_right.bind (run row27686Orientation.signs 10 0xa097a094a983a073a34198709740807343717031) = box27686_17_gram90_run0 :=
  box27686_17_gram90_run0_eq

def box27686_17_gram90 : Tree 12 := .close 10 0xa097a094a983a073a34198709740807343717031
private theorem box27686_17_gram90_checked : box27686_17_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram88_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram90_run (by decide +kernel)

def box27686_17_gram88 : Tree 12 := .split 6 0xa05187a3507375a1a471a341 3 7 (4418503317507) box27686_17_gram89 box27686_17_gram90
private theorem box27686_17_gram88_checked : box27686_17_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram86_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram88_run box27686_17_gram88_left_eq box27686_17_gram88_right_eq box27686_17_gram89_checked box27686_17_gram90_checked

def box27686_17_gram86 : Tree 12 := .split 14 0x9073974090734371a9414370974091749173507375a1a47197417031 1 10 (91901038730146) box27686_17_gram87 box27686_17_gram88
private theorem box27686_17_gram86_checked : box27686_17_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram85_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram86_run box27686_17_gram86_left_eq box27686_17_gram86_right_eq box27686_17_gram87_checked box27686_17_gram88_checked

private def box27686_17_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram85_right.bind (run row27686Orientation.signs 9 0x917343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_17_gram91_run0 : Option (Grid 12) := box27686_17_gram91_run0Rows.map Grid.ofRows
private theorem box27686_17_gram91_run0_eq : (box27686_17_gram85_right.bind (run row27686Orientation.signs 9 0x917343714351a941974054a1a47197417031)) = box27686_17_gram91_run0 := by decide +kernel

private theorem box27686_17_gram91_run : box27686_17_gram85_right.bind (run row27686Orientation.signs 9 0x917343714351a941974054a1a47197417031) = box27686_17_gram91_run0 :=
  box27686_17_gram91_run0_eq

private def box27686_17_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram91_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram91_left : Option (Grid 12) := box27686_17_gram91_leftRows.map Grid.ofRows
private theorem box27686_17_gram91_left_eq : splitChild? row27686Orientation.signs box27686_17_gram91_run0 0 0 1 10 (91901038730146) false = box27686_17_gram91_left := by decide +kernel

private def box27686_17_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram91_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram91_right : Option (Grid 12) := box27686_17_gram91_rightRows.map Grid.ofRows
private theorem box27686_17_gram91_right_eq : splitChild? row27686Orientation.signs box27686_17_gram91_run0 0 0 1 10 (91901038730146) true = box27686_17_gram91_right := by decide +kernel

private def box27686_17_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram91_left.bind (run row27686Orientation.signs 12 0x874184908190981091749783807387a1987187a3a341a471))).map Grid.toRows)
private def box27686_17_gram92_run0 : Option (Grid 12) := box27686_17_gram92_run0Rows.map Grid.ofRows
private theorem box27686_17_gram92_run0_eq : (box27686_17_gram91_left.bind (run row27686Orientation.signs 12 0x874184908190981091749783807387a1987187a3a341a471)) = box27686_17_gram92_run0 := by decide +kernel

private theorem box27686_17_gram92_run : box27686_17_gram91_left.bind (run row27686Orientation.signs 12 0x874184908190981091749783807387a1987187a3a341a471) = box27686_17_gram92_run0 :=
  box27686_17_gram92_run0_eq

def box27686_17_gram92 : Tree 12 := .close 12 0x874184908190981091749783807387a1987187a3a341a471
private theorem box27686_17_gram92_checked : box27686_17_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram92_run (by decide +kernel)

private theorem box27686_17_gram93_run : box27686_17_gram91_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram91_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram91_right

private def box27686_17_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram91_right 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram93_left : Option (Grid 12) := box27686_17_gram93_leftRows.map Grid.ofRows
private theorem box27686_17_gram93_left_eq : splitChild? row27686Orientation.signs box27686_17_gram91_right 0 0 3 7 (4418503317507) false = box27686_17_gram93_left := by decide +kernel

private def box27686_17_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram91_right 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram93_right : Option (Grid 12) := box27686_17_gram93_rightRows.map Grid.ofRows
private theorem box27686_17_gram93_right_eq : splitChild? row27686Orientation.signs box27686_17_gram91_right 0 0 3 7 (4418503317507) true = box27686_17_gram93_right := by decide +kernel

private def box27686_17_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram93_left.bind (run row27686Orientation.signs 8 0x974087a39173a3414031a37143717031))).map Grid.toRows)
private def box27686_17_gram94_run0 : Option (Grid 12) := box27686_17_gram94_run0Rows.map Grid.ofRows
private theorem box27686_17_gram94_run0_eq : (box27686_17_gram93_left.bind (run row27686Orientation.signs 8 0x974087a39173a3414031a37143717031)) = box27686_17_gram94_run0 := by decide +kernel

private theorem box27686_17_gram94_run : box27686_17_gram93_left.bind (run row27686Orientation.signs 8 0x974087a39173a3414031a37143717031) = box27686_17_gram94_run0 :=
  box27686_17_gram94_run0_eq

private def box27686_17_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram94_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram94_left : Option (Grid 12) := box27686_17_gram94_leftRows.map Grid.ofRows
private theorem box27686_17_gram94_left_eq : splitChild? row27686Orientation.signs box27686_17_gram94_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram94_left := by decide +kernel

private def box27686_17_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram94_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram94_right : Option (Grid 12) := box27686_17_gram94_rightRows.map Grid.ofRows
private theorem box27686_17_gram94_right_eq : splitChild? row27686Orientation.signs box27686_17_gram94_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram94_right := by decide +kernel

private def box27686_17_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram94_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031))).map Grid.toRows)
private def box27686_17_gram95_run0 : Option (Grid 12) := box27686_17_gram95_run0Rows.map Grid.ofRows
private theorem box27686_17_gram95_run0_eq : (box27686_17_gram94_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031)) = box27686_17_gram95_run0 := by decide +kernel

private theorem box27686_17_gram95_run : box27686_17_gram94_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031) = box27686_17_gram95_run0 :=
  box27686_17_gram95_run0_eq

def box27686_17_gram95 : Tree 12 := .close 7 0x987387a19870974087a3a3717031
private theorem box27686_17_gram95_checked : box27686_17_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram94_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram95_run (by decide +kernel)

private def box27686_17_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram94_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a094a983a073907380739871a471a37143717031))).map Grid.toRows)
private def box27686_17_gram96_run0 : Option (Grid 12) := box27686_17_gram96_run0Rows.map Grid.ofRows
private theorem box27686_17_gram96_run0_eq : (box27686_17_gram94_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a094a983a073907380739871a471a37143717031)) = box27686_17_gram96_run0 := by decide +kernel

private theorem box27686_17_gram96_run : box27686_17_gram94_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a094a983a073907380739871a471a37143717031) = box27686_17_gram96_run0 :=
  box27686_17_gram96_run0_eq

def box27686_17_gram96 : Tree 12 := .close 15 0xa983a34198a0a490a940a094a983a073907380739871a471a37143717031
private theorem box27686_17_gram96_checked : box27686_17_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram94_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram96_run (by decide +kernel)

def box27686_17_gram94 : Tree 12 := .split 8 0x974087a39173a3414031a37143717031 1 7 (-126464569001376) box27686_17_gram95 box27686_17_gram96
private theorem box27686_17_gram94_checked : box27686_17_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram93_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram94_run box27686_17_gram94_left_eq box27686_17_gram94_right_eq box27686_17_gram95_checked box27686_17_gram96_checked

private theorem box27686_17_gram97_run : box27686_17_gram93_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram93_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram93_right

private def box27686_17_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram93_right 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram97_left : Option (Grid 12) := box27686_17_gram97_leftRows.map Grid.ofRows
private theorem box27686_17_gram97_left_eq : splitChild? row27686Orientation.signs box27686_17_gram93_right 0 0 1 7 (-126464569001376) false = box27686_17_gram97_left := by decide +kernel

private def box27686_17_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram93_right 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram97_right : Option (Grid 12) := box27686_17_gram97_rightRows.map Grid.ofRows
private theorem box27686_17_gram97_right_eq : splitChild? row27686Orientation.signs box27686_17_gram93_right 0 0 1 7 (-126464569001376) true = box27686_17_gram97_right := by decide +kernel

private def box27686_17_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram97_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031))).map Grid.toRows)
private def box27686_17_gram98_run0 : Option (Grid 12) := box27686_17_gram98_run0Rows.map Grid.ofRows
private theorem box27686_17_gram98_run0_eq : (box27686_17_gram97_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031)) = box27686_17_gram98_run0 := by decide +kernel

private theorem box27686_17_gram98_run : box27686_17_gram97_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031) = box27686_17_gram98_run0 :=
  box27686_17_gram98_run0_eq

def box27686_17_gram98 : Tree 12 := .close 7 0x987387a19870974087a3a3717031
private theorem box27686_17_gram98_checked : box27686_17_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram97_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram98_run (by decide +kernel)

private def box27686_17_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram97_right.bind (run row27686Orientation.signs 9 0x9074978387a19871403187a3a37143717031))).map Grid.toRows)
private def box27686_17_gram99_run0 : Option (Grid 12) := box27686_17_gram99_run0Rows.map Grid.ofRows
private theorem box27686_17_gram99_run0_eq : (box27686_17_gram97_right.bind (run row27686Orientation.signs 9 0x9074978387a19871403187a3a37143717031)) = box27686_17_gram99_run0 := by decide +kernel

private theorem box27686_17_gram99_run : box27686_17_gram97_right.bind (run row27686Orientation.signs 9 0x9074978387a19871403187a3a37143717031) = box27686_17_gram99_run0 :=
  box27686_17_gram99_run0_eq

def box27686_17_gram99 : Tree 12 := .close 9 0x9074978387a19871403187a3a37143717031
private theorem box27686_17_gram99_checked : box27686_17_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram97_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram99_run (by decide +kernel)

def box27686_17_gram97 : Tree 12 := .split 0 0x0 1 7 (-126464569001376) box27686_17_gram98 box27686_17_gram99
private theorem box27686_17_gram97_checked : box27686_17_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram97_run box27686_17_gram97_left_eq box27686_17_gram97_right_eq box27686_17_gram98_checked box27686_17_gram99_checked

def box27686_17_gram93 : Tree 12 := .split 0 0x0 3 7 (4418503317507) box27686_17_gram94 box27686_17_gram97
private theorem box27686_17_gram93_checked : box27686_17_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram93_run box27686_17_gram93_left_eq box27686_17_gram93_right_eq box27686_17_gram94_checked box27686_17_gram97_checked

def box27686_17_gram91 : Tree 12 := .split 9 0x917343714351a941974054a1a47197417031 1 10 (91901038730146) box27686_17_gram92 box27686_17_gram93
private theorem box27686_17_gram91_checked : box27686_17_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram91_run box27686_17_gram91_left_eq box27686_17_gram91_right_eq box27686_17_gram92_checked box27686_17_gram93_checked

def box27686_17_gram85 : Tree 12 := .split 1 0x9173 1 7 (-137985745758452) box27686_17_gram86 box27686_17_gram91
private theorem box27686_17_gram85_checked : box27686_17_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram85_run box27686_17_gram85_left_eq box27686_17_gram85_right_eq box27686_17_gram86_checked box27686_17_gram91_checked

def box27686_17_gram73 : Tree 12 := .split 0 0x0 3 7 (-7504690975634) box27686_17_gram74 box27686_17_gram85
private theorem box27686_17_gram73_checked : box27686_17_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram73_run box27686_17_gram73_left_eq box27686_17_gram73_right_eq box27686_17_gram74_checked box27686_17_gram85_checked

def box27686_17_gram55 : Tree 12 := .split 0 0x0 1 10 (68858685215994) box27686_17_gram56 box27686_17_gram73
private theorem box27686_17_gram55_checked : box27686_17_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram47_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram55_run box27686_17_gram55_left_eq box27686_17_gram55_right_eq box27686_17_gram56_checked box27686_17_gram73_checked

def box27686_17_gram47 : Tree 12 := .split 0 0x0 1 7 (-161028099272604) box27686_17_gram48 box27686_17_gram55
private theorem box27686_17_gram47_checked : box27686_17_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram47_run box27686_17_gram47_left_eq box27686_17_gram47_right_eq box27686_17_gram48_checked box27686_17_gram55_checked

def box27686_17_gram23 : Tree 12 := .split 0 0x0 3 7 (-31351079561916) box27686_17_gram24 box27686_17_gram47
theorem box27686_17_gram23_checked : box27686_17_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram23_run box27686_17_gram23_left_eq box27686_17_gram23_right_eq box27686_17_gram24_checked box27686_17_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
