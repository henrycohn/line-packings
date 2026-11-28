module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram28_run : box27686_19_gram27_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram27_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram27_left

private def box27686_19_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram27_left 0 0 1 7 (-161577011761073) false).map Grid.toRows)
private def box27686_19_gram28_left : Option (Grid 12) := box27686_19_gram28_leftRows.map Grid.ofRows
private theorem box27686_19_gram28_left_eq : splitChild? row27686Orientation.signs box27686_19_gram27_left 0 0 1 7 (-161577011761073) false = box27686_19_gram28_left := by decide +kernel

private def box27686_19_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram27_left 0 0 1 7 (-161577011761073) true).map Grid.toRows)
private def box27686_19_gram28_right : Option (Grid 12) := box27686_19_gram28_rightRows.map Grid.ofRows
private theorem box27686_19_gram28_right_eq : splitChild? row27686Orientation.signs box27686_19_gram27_left 0 0 1 7 (-161577011761073) true = box27686_19_gram28_right := by decide +kernel

private def box27686_19_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram28_left.bind (run row27686Orientation.signs 8 0x43919174954121709740547175417041))).map Grid.toRows)
private def box27686_19_gram29_run0 : Option (Grid 12) := box27686_19_gram29_run0Rows.map Grid.ofRows
private theorem box27686_19_gram29_run0_eq : (box27686_19_gram28_left.bind (run row27686Orientation.signs 8 0x43919174954121709740547175417041)) = box27686_19_gram29_run0 := by decide +kernel

private theorem box27686_19_gram29_run : box27686_19_gram28_left.bind (run row27686Orientation.signs 8 0x43919174954121709740547175417041) = box27686_19_gram29_run0 :=
  box27686_19_gram29_run0_eq

private def box27686_19_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram29_run0 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram29_left : Option (Grid 12) := box27686_19_gram29_leftRows.map Grid.ofRows
private theorem box27686_19_gram29_left_eq : splitChild? row27686Orientation.signs box27686_19_gram29_run0 0 0 1 10 (69766550867536) false = box27686_19_gram29_left := by decide +kernel

private def box27686_19_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram29_run0 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram29_right : Option (Grid 12) := box27686_19_gram29_rightRows.map Grid.ofRows
private theorem box27686_19_gram29_right_eq : splitChild? row27686Orientation.signs box27686_19_gram29_run0 0 0 1 10 (69766550867536) true = box27686_19_gram29_right := by decide +kernel

private def box27686_19_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram29_left.bind (run row27686Orientation.signs 32 0x987387a2985282a1a271a251734192319521852143709270321082a752a721a7437571a475a154a1a471a271a2517521532121a771a4a152a271a451a2517031321052a721a771a4a174a4715471a271a2519230321021a771a475a1a451a251))).map Grid.toRows)
private def box27686_19_gram30_run0 : Option (Grid 12) := box27686_19_gram30_run0Rows.map Grid.ofRows
private theorem box27686_19_gram30_run0_eq : (box27686_19_gram29_left.bind (run row27686Orientation.signs 32 0x987387a2985282a1a271a251734192319521852143709270321082a752a721a7437571a475a154a1a471a271a2517521532121a771a4a152a271a451a2517031321052a721a771a4a174a4715471a271a2519230321021a771a475a1a451a251)) = box27686_19_gram30_run0 := by decide +kernel

private def box27686_19_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram30_run0.bind (run row27686Orientation.signs 16 0x987387a2985282a1a271a251734192319521852143709270321082a752a721a7))).map Grid.toRows)
private def box27686_19_gram30_run32 : Option (Grid 12) := box27686_19_gram30_run32Rows.map Grid.ofRows
private theorem box27686_19_gram30_run32_eq : (box27686_19_gram30_run0.bind (run row27686Orientation.signs 16 0x987387a2985282a1a271a251734192319521852143709270321082a752a721a7)) = box27686_19_gram30_run32 := by decide +kernel

private theorem box27686_19_gram30_run : box27686_19_gram29_left.bind (run row27686Orientation.signs 48 0x987387a2985282a1a271a251734192319521852143709270321082a752a721a7437571a475a154a1a471a271a2517521532121a771a4a152a271a451a2517031321052a721a771a4a174a4715471a271a2519230321021a771a475a1a451a251) = box27686_19_gram30_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x987387a2985282a1a271a251734192319521852143709270321082a752a721a7437571a475a154a1a471a271a2517521532121a771a4a152a271a451a2517031321052a721a771a4a174a4715471a271a2519230321021a771a475a1a451a251 box27686_19_gram30_run0_eq (box27686_19_gram30_run32_eq)

def box27686_19_gram30 : Tree 12 := .close 48 0x987387a2985282a1a271a251734192319521852143709270321082a752a721a7437571a475a154a1a471a271a2517521532121a771a4a152a271a451a2517031321052a721a771a4a174a4715471a271a2519230321021a771a475a1a451a251
private theorem box27686_19_gram30_checked : box27686_19_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram30_run (by decide +kernel)

private def box27686_19_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram29_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_19_gram31_run0 : Option (Grid 12) := box27686_19_gram31_run0Rows.map Grid.ofRows
private theorem box27686_19_gram31_run0_eq : (box27686_19_gram29_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_19_gram31_run0 := by decide +kernel

private theorem box27686_19_gram31_run : box27686_19_gram29_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_19_gram31_run0 :=
  box27686_19_gram31_run0_eq

private def box27686_19_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram31_run0 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram31_left : Option (Grid 12) := box27686_19_gram31_leftRows.map Grid.ofRows
private theorem box27686_19_gram31_left_eq : splitChild? row27686Orientation.signs box27686_19_gram31_run0 0 0 3 7 (-54195792629854) false = box27686_19_gram31_left := by decide +kernel

private def box27686_19_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram31_run0 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram31_right : Option (Grid 12) := box27686_19_gram31_rightRows.map Grid.ofRows
private theorem box27686_19_gram31_right_eq : splitChild? row27686Orientation.signs box27686_19_gram31_run0 0 0 3 7 (-54195792629854) true = box27686_19_gram31_right := by decide +kernel

private def box27686_19_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram31_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130))).map Grid.toRows)
private def box27686_19_gram32_run0 : Option (Grid 12) := box27686_19_gram32_run0Rows.map Grid.ofRows
private theorem box27686_19_gram32_run0_eq : (box27686_19_gram31_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130)) = box27686_19_gram32_run0 := by decide +kernel

private theorem box27686_19_gram32_run : box27686_19_gram31_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130) = box27686_19_gram32_run0 :=
  box27686_19_gram32_run0_eq

def box27686_19_gram32 : Tree 12 := .close 12 0x73a88793a341734198319173a47143709740713070317130
private theorem box27686_19_gram32_checked : box27686_19_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram32_run (by decide +kernel)

private def box27686_19_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram31_right.bind (run row27686Orientation.signs 29 0x809191734031974091409073a471437197407130a0417031403171309073a4714371a07170319740713070317130907370317130703143707130))).map Grid.toRows)
private def box27686_19_gram33_run0 : Option (Grid 12) := box27686_19_gram33_run0Rows.map Grid.ofRows
private theorem box27686_19_gram33_run0_eq : (box27686_19_gram31_right.bind (run row27686Orientation.signs 29 0x809191734031974091409073a471437197407130a0417031403171309073a4714371a07170319740713070317130907370317130703143707130)) = box27686_19_gram33_run0 := by decide +kernel

private theorem box27686_19_gram33_run : box27686_19_gram31_right.bind (run row27686Orientation.signs 29 0x809191734031974091409073a471437197407130a0417031403171309073a4714371a07170319740713070317130907370317130703143707130) = box27686_19_gram33_run0 :=
  box27686_19_gram33_run0_eq

private def box27686_19_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram33_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram33_left : Option (Grid 12) := box27686_19_gram33_leftRows.map Grid.ofRows
private theorem box27686_19_gram33_left_eq : splitChild? row27686Orientation.signs box27686_19_gram33_run0 0 0 1 10 (92719166090920) false = box27686_19_gram33_left := by decide +kernel

private def box27686_19_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram33_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram33_right : Option (Grid 12) := box27686_19_gram33_rightRows.map Grid.ofRows
private theorem box27686_19_gram33_right_eq : splitChild? row27686Orientation.signs box27686_19_gram33_run0 0 0 1 10 (92719166090920) true = box27686_19_gram33_right := by decide +kernel

private def box27686_19_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram33_left.bind (run row27686Orientation.signs 10 0xa097a983a041a970987087a380a3a083a471a341))).map Grid.toRows)
private def box27686_19_gram34_run0 : Option (Grid 12) := box27686_19_gram34_run0Rows.map Grid.ofRows
private theorem box27686_19_gram34_run0_eq : (box27686_19_gram33_left.bind (run row27686Orientation.signs 10 0xa097a983a041a970987087a380a3a083a471a341)) = box27686_19_gram34_run0 := by decide +kernel

private theorem box27686_19_gram34_run : box27686_19_gram33_left.bind (run row27686Orientation.signs 10 0xa097a983a041a970987087a380a3a083a471a341) = box27686_19_gram34_run0 :=
  box27686_19_gram34_run0_eq

def box27686_19_gram34 : Tree 12 := .close 10 0xa097a983a041a970987087a380a3a083a471a341
private theorem box27686_19_gram34_checked : box27686_19_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram34_run (by decide +kernel)

private def box27686_19_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram33_right.bind (run row27686Orientation.signs 12 0xa097a094a983a083a341a970987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_19_gram35_run0 : Option (Grid 12) := box27686_19_gram35_run0Rows.map Grid.ofRows
private theorem box27686_19_gram35_run0_eq : (box27686_19_gram33_right.bind (run row27686Orientation.signs 12 0xa097a094a983a083a341a970987087a380a3a471a341a041)) = box27686_19_gram35_run0 := by decide +kernel

private theorem box27686_19_gram35_run : box27686_19_gram33_right.bind (run row27686Orientation.signs 12 0xa097a094a983a083a341a970987087a380a3a471a341a041) = box27686_19_gram35_run0 :=
  box27686_19_gram35_run0_eq

def box27686_19_gram35 : Tree 12 := .close 12 0xa097a094a983a083a341a970987087a380a3a471a341a041
private theorem box27686_19_gram35_checked : box27686_19_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram33_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram35_run (by decide +kernel)

def box27686_19_gram33 : Tree 12 := .split 29 0x809191734031974091409073a471437197407130a0417031403171309073a4714371a07170319740713070317130907370317130703143707130 1 10 (92719166090920) box27686_19_gram34 box27686_19_gram35
private theorem box27686_19_gram33_checked : box27686_19_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram31_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram33_run box27686_19_gram33_left_eq box27686_19_gram33_right_eq box27686_19_gram34_checked box27686_19_gram35_checked

def box27686_19_gram31 : Tree 12 := .split 1 0xa974 3 7 (-54195792629854) box27686_19_gram32 box27686_19_gram33
private theorem box27686_19_gram31_checked : box27686_19_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram29_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram31_run box27686_19_gram31_left_eq box27686_19_gram31_right_eq box27686_19_gram32_checked box27686_19_gram33_checked

def box27686_19_gram29 : Tree 12 := .split 8 0x43919174954121709740547175417041 1 10 (69766550867536) box27686_19_gram30 box27686_19_gram31
private theorem box27686_19_gram29_checked : box27686_19_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram28_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram29_run box27686_19_gram29_left_eq box27686_19_gram29_right_eq box27686_19_gram30_checked box27686_19_gram31_checked

private def box27686_19_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram28_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_19_gram36_run0 : Option (Grid 12) := box27686_19_gram36_run0Rows.map Grid.ofRows
private theorem box27686_19_gram36_run0_eq : (box27686_19_gram28_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_19_gram36_run0 := by decide +kernel

private theorem box27686_19_gram36_run : box27686_19_gram28_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_19_gram36_run0 :=
  box27686_19_gram36_run0_eq

private def box27686_19_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram36_run0 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram36_left : Option (Grid 12) := box27686_19_gram36_leftRows.map Grid.ofRows
private theorem box27686_19_gram36_left_eq : splitChild? row27686Orientation.signs box27686_19_gram36_run0 0 0 1 10 (69766550867536) false = box27686_19_gram36_left := by decide +kernel

private def box27686_19_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram36_run0 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram36_right : Option (Grid 12) := box27686_19_gram36_rightRows.map Grid.ofRows
private theorem box27686_19_gram36_right_eq : splitChild? row27686Orientation.signs box27686_19_gram36_run0 0 0 1 10 (69766550867536) true = box27686_19_gram36_right := by decide +kernel

private def box27686_19_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram36_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_19_gram37_run0 : Option (Grid 12) := box27686_19_gram37_run0Rows.map Grid.ofRows
private theorem box27686_19_gram37_run0_eq : (box27686_19_gram36_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_19_gram37_run0 := by decide +kernel

private theorem box27686_19_gram37_run : box27686_19_gram36_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_19_gram37_run0 :=
  box27686_19_gram37_run0_eq

private def box27686_19_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram37_run0 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram37_left : Option (Grid 12) := box27686_19_gram37_leftRows.map Grid.ofRows
private theorem box27686_19_gram37_left_eq : splitChild? row27686Orientation.signs box27686_19_gram37_run0 0 0 3 7 (-54195792629854) false = box27686_19_gram37_left := by decide +kernel

private def box27686_19_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram37_run0 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram37_right : Option (Grid 12) := box27686_19_gram37_rightRows.map Grid.ofRows
private theorem box27686_19_gram37_right_eq : splitChild? row27686Orientation.signs box27686_19_gram37_run0 0 0 3 7 (-54195792629854) true = box27686_19_gram37_right := by decide +kernel

private def box27686_19_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram37_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_19_gram38_run0 : Option (Grid 12) := box27686_19_gram38_run0Rows.map Grid.ofRows
private theorem box27686_19_gram38_run0_eq : (box27686_19_gram37_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_19_gram38_run0 := by decide +kernel

private theorem box27686_19_gram38_run : box27686_19_gram37_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_19_gram38_run0 :=
  box27686_19_gram38_run0_eq

private def box27686_19_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram38_run0 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram38_left : Option (Grid 12) := box27686_19_gram38_leftRows.map Grid.ofRows
private theorem box27686_19_gram38_left_eq : splitChild? row27686Orientation.signs box27686_19_gram38_run0 0 0 1 7 (-138624396537689) false = box27686_19_gram38_left := by decide +kernel

private def box27686_19_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram38_run0 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram38_right : Option (Grid 12) := box27686_19_gram38_rightRows.map Grid.ofRows
private theorem box27686_19_gram38_right_eq : splitChild? row27686Orientation.signs box27686_19_gram38_run0 0 0 1 7 (-138624396537689) true = box27686_19_gram38_right := by decide +kernel

private def box27686_19_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram38_left.bind (run row27686Orientation.signs 5 0x734143a7a471a3717341))).map Grid.toRows)
private def box27686_19_gram39_run0 : Option (Grid 12) := box27686_19_gram39_run0Rows.map Grid.ofRows
private theorem box27686_19_gram39_run0_eq : (box27686_19_gram38_left.bind (run row27686Orientation.signs 5 0x734143a7a471a3717341)) = box27686_19_gram39_run0 := by decide +kernel

private theorem box27686_19_gram39_run : box27686_19_gram38_left.bind (run row27686Orientation.signs 5 0x734143a7a471a3717341) = box27686_19_gram39_run0 :=
  box27686_19_gram39_run0_eq

def box27686_19_gram39 : Tree 12 := .close 5 0x734143a7a471a3717341
private theorem box27686_19_gram39_checked : box27686_19_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram39_run (by decide +kernel)

private def box27686_19_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram38_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371))).map Grid.toRows)
private def box27686_19_gram40_run0 : Option (Grid 12) := box27686_19_gram40_run0Rows.map Grid.ofRows
private theorem box27686_19_gram40_run0_eq : (box27686_19_gram38_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371)) = box27686_19_gram40_run0 := by decide +kernel

private theorem box27686_19_gram40_run : box27686_19_gram38_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371) = box27686_19_gram40_run0 :=
  box27686_19_gram40_run0_eq

def box27686_19_gram40 : Tree 12 := .close 4 0x734143a7a471a371
private theorem box27686_19_gram40_checked : box27686_19_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram38_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram40_run (by decide +kernel)

def box27686_19_gram38 : Tree 12 := .split 1 0x4375 1 7 (-138624396537689) box27686_19_gram39 box27686_19_gram40
private theorem box27686_19_gram38_checked : box27686_19_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram37_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram38_run box27686_19_gram38_left_eq box27686_19_gram38_right_eq box27686_19_gram39_checked box27686_19_gram40_checked

private theorem box27686_19_gram41_run : box27686_19_gram37_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram37_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram37_right

private def box27686_19_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram37_right 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram41_left : Option (Grid 12) := box27686_19_gram41_leftRows.map Grid.ofRows
private theorem box27686_19_gram41_left_eq : splitChild? row27686Orientation.signs box27686_19_gram37_right 0 0 1 7 (-138624396537689) false = box27686_19_gram41_left := by decide +kernel

private def box27686_19_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram37_right 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram41_right : Option (Grid 12) := box27686_19_gram41_rightRows.map Grid.ofRows
private theorem box27686_19_gram41_right_eq : splitChild? row27686Orientation.signs box27686_19_gram37_right 0 0 1 7 (-138624396537689) true = box27686_19_gram41_right := by decide +kernel

private def box27686_19_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram41_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_19_gram42_run0 : Option (Grid 12) := box27686_19_gram42_run0Rows.map Grid.ofRows
private theorem box27686_19_gram42_run0_eq : (box27686_19_gram41_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_19_gram42_run0 := by decide +kernel

private theorem box27686_19_gram42_run : box27686_19_gram41_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_19_gram42_run0 :=
  box27686_19_gram42_run0_eq

def box27686_19_gram42 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_19_gram42_checked : box27686_19_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram41_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram42_run (by decide +kernel)

private def box27686_19_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram41_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031))).map Grid.toRows)
private def box27686_19_gram43_run0 : Option (Grid 12) := box27686_19_gram43_run0Rows.map Grid.ofRows
private theorem box27686_19_gram43_run0_eq : (box27686_19_gram41_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031)) = box27686_19_gram43_run0 := by decide +kernel

private theorem box27686_19_gram43_run : box27686_19_gram41_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031) = box27686_19_gram43_run0 :=
  box27686_19_gram43_run0_eq

def box27686_19_gram43 : Tree 12 := .close 10 0x73a8879398319173974097419173a37197417031
private theorem box27686_19_gram43_checked : box27686_19_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram41_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram43_run (by decide +kernel)

def box27686_19_gram41 : Tree 12 := .split 0 0x0 1 7 (-138624396537689) box27686_19_gram42 box27686_19_gram43
private theorem box27686_19_gram41_checked : box27686_19_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram41_run box27686_19_gram41_left_eq box27686_19_gram41_right_eq box27686_19_gram42_checked box27686_19_gram43_checked

def box27686_19_gram37 : Tree 12 := .split 2 0x75a154a1 3 7 (-54195792629854) box27686_19_gram38 box27686_19_gram41
private theorem box27686_19_gram37_checked : box27686_19_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram36_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram37_run box27686_19_gram37_left_eq box27686_19_gram37_right_eq box27686_19_gram38_checked box27686_19_gram41_checked

private theorem box27686_19_gram44_run : box27686_19_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram36_right

private def box27686_19_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram36_right 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram44_left : Option (Grid 12) := box27686_19_gram44_leftRows.map Grid.ofRows
private theorem box27686_19_gram44_left_eq : splitChild? row27686Orientation.signs box27686_19_gram36_right 0 0 3 7 (-54195792629854) false = box27686_19_gram44_left := by decide +kernel

private def box27686_19_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram36_right 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram44_right : Option (Grid 12) := box27686_19_gram44_rightRows.map Grid.ofRows
private theorem box27686_19_gram44_right_eq : splitChild? row27686Orientation.signs box27686_19_gram36_right 0 0 3 7 (-54195792629854) true = box27686_19_gram44_right := by decide +kernel

private theorem box27686_19_gram45_run : box27686_19_gram44_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram44_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram44_left

private def box27686_19_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram44_left 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram45_left : Option (Grid 12) := box27686_19_gram45_leftRows.map Grid.ofRows
private theorem box27686_19_gram45_left_eq : splitChild? row27686Orientation.signs box27686_19_gram44_left 0 0 1 7 (-138624396537689) false = box27686_19_gram45_left := by decide +kernel

private def box27686_19_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram44_left 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram45_right : Option (Grid 12) := box27686_19_gram45_rightRows.map Grid.ofRows
private theorem box27686_19_gram45_right_eq : splitChild? row27686Orientation.signs box27686_19_gram44_left 0 0 1 7 (-138624396537689) true = box27686_19_gram45_right := by decide +kernel

private def box27686_19_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram45_left.bind (run row27686Orientation.signs 5 0x71434371734143a7a471))).map Grid.toRows)
private def box27686_19_gram46_run0 : Option (Grid 12) := box27686_19_gram46_run0Rows.map Grid.ofRows
private theorem box27686_19_gram46_run0_eq : (box27686_19_gram45_left.bind (run row27686Orientation.signs 5 0x71434371734143a7a471)) = box27686_19_gram46_run0 := by decide +kernel

private theorem box27686_19_gram46_run : box27686_19_gram45_left.bind (run row27686Orientation.signs 5 0x71434371734143a7a471) = box27686_19_gram46_run0 :=
  box27686_19_gram46_run0_eq

def box27686_19_gram46 : Tree 12 := .close 5 0x71434371734143a7a471
private theorem box27686_19_gram46_checked : box27686_19_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram45_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram46_run (by decide +kernel)

private def box27686_19_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram45_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram47_run0 : Option (Grid 12) := box27686_19_gram47_run0Rows.map Grid.ofRows
private theorem box27686_19_gram47_run0_eq : (box27686_19_gram45_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_19_gram47_run0 := by decide +kernel

private theorem box27686_19_gram47_run : box27686_19_gram45_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_19_gram47_run0 :=
  box27686_19_gram47_run0_eq

def box27686_19_gram47 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_19_gram47_checked : box27686_19_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram45_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram47_run (by decide +kernel)

def box27686_19_gram45 : Tree 12 := .split 0 0x0 1 7 (-138624396537689) box27686_19_gram46 box27686_19_gram47
private theorem box27686_19_gram45_checked : box27686_19_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram44_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram45_run box27686_19_gram45_left_eq box27686_19_gram45_right_eq box27686_19_gram46_checked box27686_19_gram47_checked

private theorem box27686_19_gram48_run : box27686_19_gram44_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram44_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram44_right

private def box27686_19_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram44_right 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram48_left : Option (Grid 12) := box27686_19_gram48_leftRows.map Grid.ofRows
private theorem box27686_19_gram48_left_eq : splitChild? row27686Orientation.signs box27686_19_gram44_right 0 0 1 7 (-138624396537689) false = box27686_19_gram48_left := by decide +kernel

private def box27686_19_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram44_right 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram48_right : Option (Grid 12) := box27686_19_gram48_rightRows.map Grid.ofRows
private theorem box27686_19_gram48_right_eq : splitChild? row27686Orientation.signs box27686_19_gram44_right 0 0 1 7 (-138624396537689) true = box27686_19_gram48_right := by decide +kernel

private def box27686_19_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram48_left.bind (run row27686Orientation.signs 17 0x73a88793983173a887939173a34173419831917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_19_gram49_run0 : Option (Grid 12) := box27686_19_gram49_run0Rows.map Grid.ofRows
private theorem box27686_19_gram49_run0_eq : (box27686_19_gram48_left.bind (run row27686Orientation.signs 17 0x73a88793983173a887939173a34173419831917343714351974054a1a47197417031)) = box27686_19_gram49_run0 := by decide +kernel

private theorem box27686_19_gram49_run : box27686_19_gram48_left.bind (run row27686Orientation.signs 17 0x73a88793983173a887939173a34173419831917343714351974054a1a47197417031) = box27686_19_gram49_run0 :=
  box27686_19_gram49_run0_eq

def box27686_19_gram49 : Tree 12 := .close 17 0x73a88793983173a887939173a34173419831917343714351974054a1a47197417031
private theorem box27686_19_gram49_checked : box27686_19_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram49_run (by decide +kernel)

private def box27686_19_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram48_right.bind (run row27686Orientation.signs 17 0x73a88793983191739743a37173419740437197414375917375a154a1a47197417031))).map Grid.toRows)
private def box27686_19_gram50_run0 : Option (Grid 12) := box27686_19_gram50_run0Rows.map Grid.ofRows
private theorem box27686_19_gram50_run0_eq : (box27686_19_gram48_right.bind (run row27686Orientation.signs 17 0x73a88793983191739743a37173419740437197414375917375a154a1a47197417031)) = box27686_19_gram50_run0 := by decide +kernel

private theorem box27686_19_gram50_run : box27686_19_gram48_right.bind (run row27686Orientation.signs 17 0x73a88793983191739743a37173419740437197414375917375a154a1a47197417031) = box27686_19_gram50_run0 :=
  box27686_19_gram50_run0_eq

def box27686_19_gram50 : Tree 12 := .close 17 0x73a88793983191739743a37173419740437197414375917375a154a1a47197417031
private theorem box27686_19_gram50_checked : box27686_19_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram48_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram50_run (by decide +kernel)

def box27686_19_gram48 : Tree 12 := .split 0 0x0 1 7 (-138624396537689) box27686_19_gram49 box27686_19_gram50
private theorem box27686_19_gram48_checked : box27686_19_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram44_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram48_run box27686_19_gram48_left_eq box27686_19_gram48_right_eq box27686_19_gram49_checked box27686_19_gram50_checked

def box27686_19_gram44 : Tree 12 := .split 0 0x0 3 7 (-54195792629854) box27686_19_gram45 box27686_19_gram48
private theorem box27686_19_gram44_checked : box27686_19_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram44_run box27686_19_gram44_left_eq box27686_19_gram44_right_eq box27686_19_gram45_checked box27686_19_gram48_checked

def box27686_19_gram36 : Tree 12 := .split 1 0x5471 1 10 (69766550867536) box27686_19_gram37 box27686_19_gram44
private theorem box27686_19_gram36_checked : box27686_19_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram28_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram36_run box27686_19_gram36_left_eq box27686_19_gram36_right_eq box27686_19_gram37_checked box27686_19_gram44_checked

def box27686_19_gram28 : Tree 12 := .split 0 0x0 1 7 (-161577011761073) box27686_19_gram29 box27686_19_gram36
theorem box27686_19_gram28_checked : box27686_19_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram27_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram28_run box27686_19_gram28_left_eq box27686_19_gram28_right_eq box27686_19_gram29_checked box27686_19_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
