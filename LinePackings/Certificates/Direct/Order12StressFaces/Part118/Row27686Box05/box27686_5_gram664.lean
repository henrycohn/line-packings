module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram663_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_5_gram664_run0 : Option (Grid 12) := box27686_5_gram664_run0Rows.map Grid.ofRows
private theorem box27686_5_gram664_run0_eq : (box27686_5_gram663_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_5_gram664_run0 := by decide +kernel

private theorem box27686_5_gram664_run : box27686_5_gram663_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_5_gram664_run0 :=
  box27686_5_gram664_run0_eq

private def box27686_5_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram664_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram664_left : Option (Grid 12) := box27686_5_gram664_leftRows.map Grid.ofRows
private theorem box27686_5_gram664_left_eq : splitChild? row27686Orientation.signs box27686_5_gram664_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram664_left := by decide +kernel

private def box27686_5_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram664_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram664_right : Option (Grid 12) := box27686_5_gram664_rightRows.map Grid.ofRows
private theorem box27686_5_gram664_right_eq : splitChild? row27686Orientation.signs box27686_5_gram664_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram664_right := by decide +kernel

private def box27686_5_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram664_left.bind (run row27686Orientation.signs 4 0x9230a93191434371))).map Grid.toRows)
private def box27686_5_gram665_run0 : Option (Grid 12) := box27686_5_gram665_run0Rows.map Grid.ofRows
private theorem box27686_5_gram665_run0_eq : (box27686_5_gram664_left.bind (run row27686Orientation.signs 4 0x9230a93191434371)) = box27686_5_gram665_run0 := by decide +kernel

private theorem box27686_5_gram665_run : box27686_5_gram664_left.bind (run row27686Orientation.signs 4 0x9230a93191434371) = box27686_5_gram665_run0 :=
  box27686_5_gram665_run0_eq

private def box27686_5_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram665_run0 0 0 1 10 (181320498889141) false).map Grid.toRows)
private def box27686_5_gram665_left : Option (Grid 12) := box27686_5_gram665_leftRows.map Grid.ofRows
private theorem box27686_5_gram665_left_eq : splitChild? row27686Orientation.signs box27686_5_gram665_run0 0 0 1 10 (181320498889141) false = box27686_5_gram665_left := by decide +kernel

private def box27686_5_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram665_run0 0 0 1 10 (181320498889141) true).map Grid.toRows)
private def box27686_5_gram665_right : Option (Grid 12) := box27686_5_gram665_rightRows.map Grid.ofRows
private theorem box27686_5_gram665_right_eq : splitChild? row27686Orientation.signs box27686_5_gram665_run0 0 0 1 10 (181320498889141) true = box27686_5_gram665_right := by decide +kernel

private def box27686_5_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram665_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_5_gram666_run0 : Option (Grid 12) := box27686_5_gram666_run0Rows.map Grid.ofRows
private theorem box27686_5_gram666_run0_eq : (box27686_5_gram665_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_5_gram666_run0 := by decide +kernel

private theorem box27686_5_gram666_run : box27686_5_gram665_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_5_gram666_run0 :=
  box27686_5_gram666_run0_eq

private def box27686_5_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram666_run0 0 0 3 7 (23545753902577) false).map Grid.toRows)
private def box27686_5_gram666_left : Option (Grid 12) := box27686_5_gram666_leftRows.map Grid.ofRows
private theorem box27686_5_gram666_left_eq : splitChild? row27686Orientation.signs box27686_5_gram666_run0 0 0 3 7 (23545753902577) false = box27686_5_gram666_left := by decide +kernel

private def box27686_5_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram666_run0 0 0 3 7 (23545753902577) true).map Grid.toRows)
private def box27686_5_gram666_right : Option (Grid 12) := box27686_5_gram666_rightRows.map Grid.ofRows
private theorem box27686_5_gram666_right_eq : splitChild? row27686Orientation.signs box27686_5_gram666_run0 0 0 3 7 (23545753902577) true = box27686_5_gram666_right := by decide +kernel

private def box27686_5_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram666_left.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_5_gram667_run0 : Option (Grid 12) := box27686_5_gram667_run0Rows.map Grid.ofRows
private theorem box27686_5_gram667_run0_eq : (box27686_5_gram666_left.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_5_gram667_run0 := by decide +kernel

private theorem box27686_5_gram667_run : box27686_5_gram666_left.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_5_gram667_run0 :=
  box27686_5_gram667_run0_eq

private def box27686_5_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram667_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram667_left : Option (Grid 12) := box27686_5_gram667_leftRows.map Grid.ofRows
private theorem box27686_5_gram667_left_eq : splitChild? row27686Orientation.signs box27686_5_gram667_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram667_left := by decide +kernel

private def box27686_5_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram667_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram667_right : Option (Grid 12) := box27686_5_gram667_rightRows.map Grid.ofRows
private theorem box27686_5_gram667_right_eq : splitChild? row27686Orientation.signs box27686_5_gram667_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram667_right := by decide +kernel

private def box27686_5_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram667_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b762ba32b265b2a3b783b573b398b7948793b783978398735273974087a375a38793a27321739073a341403132709740981080739143a471437197417031))).map Grid.toRows)
private def box27686_5_gram668_run0 : Option (Grid 12) := box27686_5_gram668_run0Rows.map Grid.ofRows
private theorem box27686_5_gram668_run0_eq : (box27686_5_gram667_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b762ba32b265b2a3b783b573b398b7948793b783978398735273974087a375a38793a27321739073a341403132709740981080739143a471437197417031)) = box27686_5_gram668_run0 := by decide +kernel

private def box27686_5_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram668_run0.bind (run row27686Orientation.signs 3 0xa15252b6b2a3))).map Grid.toRows)
private def box27686_5_gram668_run32 : Option (Grid 12) := box27686_5_gram668_run32Rows.map Grid.ofRows
private theorem box27686_5_gram668_run32_eq : (box27686_5_gram668_run0.bind (run row27686Orientation.signs 3 0xa15252b6b2a3)) = box27686_5_gram668_run32 := by decide +kernel

private theorem box27686_5_gram668_run : box27686_5_gram667_left.bind (run row27686Orientation.signs 35 0xa15252b6b2a3b573b762ba32b265b2a3b783b573b398b7948793b783978398735273974087a375a38793a27321739073a341403132709740981080739143a471437197417031) = box27686_5_gram668_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa15252b6b2a3b573b762ba32b265b2a3b783b573b398b7948793b783978398735273974087a375a38793a27321739073a341403132709740981080739143a471437197417031 box27686_5_gram668_run0_eq (box27686_5_gram668_run32_eq)

def box27686_5_gram668 : Tree 12 := .close 35 0xa15252b6b2a3b573b762ba32b265b2a3b783b573b398b7948793b783978398735273974087a375a38793a27321739073a341403132709740981080739143a471437197417031
private theorem box27686_5_gram668_checked : box27686_5_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram667_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram668_run (by decide +kernel)

private def box27686_5_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram667_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a576929671a651a621862192a086b996b861a592a376a29671a651a0515031a6218621a94061a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a0738073637284715371a34197314031327084a787a375a350739143a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram669_run0 : Option (Grid 12) := box27686_5_gram669_run0Rows.map Grid.ofRows
private theorem box27686_5_gram669_run0_eq : (box27686_5_gram667_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a576929671a651a621862192a086b996b861a592a376a29671a651a0515031a6218621a94061a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a0738073637284715371a34197314031327084a787a375a350739143a471a371537143717031)) = box27686_5_gram669_run0 := by decide +kernel

private def box27686_5_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram669_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a576929671a651a621862192a086b996b861a592a376a29671a651a0515031a6218621a94061a5827376a2a62161a5a6758793))).map Grid.toRows)
private def box27686_5_gram669_run32 : Option (Grid 12) := box27686_5_gram669_run32Rows.map Grid.ofRows
private theorem box27686_5_gram669_run32_eq : (box27686_5_gram669_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a576929671a651a621862192a086b996b861a592a376a29671a651a0515031a6218621a94061a5827376a2a62161a5a6758793)) = box27686_5_gram669_run32 := by decide +kernel

private theorem box27686_5_gram669_run : box27686_5_gram667_right.bind (run row27686Orientation.signs 64 0x9762769196719761762196b861a576929671a651a621862192a086b996b861a592a376a29671a651a0515031a6218621a94061a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a0738073637284715371a34197314031327084a787a375a350739143a471a371537143717031) = box27686_5_gram669_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x9762769196719761762196b861a576929671a651a621862192a086b996b861a592a376a29671a651a0515031a6218621a94061a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a0738073637284715371a34197314031327084a787a375a350739143a471a371537143717031 box27686_5_gram669_run0_eq (box27686_5_gram669_run32_eq)

def box27686_5_gram669 : Tree 12 := .close 64 0x9762769196719761762196b861a576929671a651a621862192a086b996b861a592a376a29671a651a0515031a6218621a94061a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a0738073637284715371a34197314031327084a787a375a350739143a471a371537143717031
private theorem box27686_5_gram669_checked : box27686_5_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram667_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram669_run (by decide +kernel)

def box27686_5_gram667 : Tree 12 := .split 2 0x87a3a341 1 7 (-98805576993545) box27686_5_gram668 box27686_5_gram669
private theorem box27686_5_gram667_checked : box27686_5_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram666_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram667_run box27686_5_gram667_left_eq box27686_5_gram667_right_eq box27686_5_gram668_checked box27686_5_gram669_checked

private def box27686_5_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram666_right.bind (run row27686Orientation.signs 6 0x97a387a3a341a940a0737031))).map Grid.toRows)
private def box27686_5_gram670_run0 : Option (Grid 12) := box27686_5_gram670_run0Rows.map Grid.ofRows
private theorem box27686_5_gram670_run0_eq : (box27686_5_gram666_right.bind (run row27686Orientation.signs 6 0x97a387a3a341a940a0737031)) = box27686_5_gram670_run0 := by decide +kernel

private theorem box27686_5_gram670_run : box27686_5_gram666_right.bind (run row27686Orientation.signs 6 0x97a387a3a341a940a0737031) = box27686_5_gram670_run0 :=
  box27686_5_gram670_run0_eq

private def box27686_5_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram670_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram670_left : Option (Grid 12) := box27686_5_gram670_leftRows.map Grid.ofRows
private theorem box27686_5_gram670_left_eq : splitChild? row27686Orientation.signs box27686_5_gram670_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram670_left := by decide +kernel

private def box27686_5_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram670_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram670_right : Option (Grid 12) := box27686_5_gram670_rightRows.map Grid.ofRows
private theorem box27686_5_gram670_right_eq : splitChild? row27686Orientation.signs box27686_5_gram670_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram670_right := by decide +kernel

private def box27686_5_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram670_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573b7a8b398ba83b78398739740b3988793987352739073974087a375a3a273a34140313270981080739143a47143717031))).map Grid.toRows)
private def box27686_5_gram671_run0 : Option (Grid 12) := box27686_5_gram671_run0Rows.map Grid.ofRows
private theorem box27686_5_gram671_run0_eq : (box27686_5_gram670_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573b7a8b398ba83b78398739740b3988793987352739073974087a375a3a273a34140313270981080739143a47143717031)) = box27686_5_gram671_run0 := by decide +kernel

private theorem box27686_5_gram671_run : box27686_5_gram670_left.bind (run row27686Orientation.signs 27 0x52b6b2a3b573b7a8b398ba83b78398739740b3988793987352739073974087a375a3a273a34140313270981080739143a47143717031) = box27686_5_gram671_run0 :=
  box27686_5_gram671_run0_eq

def box27686_5_gram671 : Tree 12 := .close 27 0x52b6b2a3b573b7a8b398ba83b78398739740b3988793987352739073974087a375a3a273a34140313270981080739143a47143717031
private theorem box27686_5_gram671_checked : box27686_5_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram670_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram671_run (by decide +kernel)

private def box27686_5_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram670_right.bind (run row27686Orientation.signs 32 0x97627691967197619261762196b861a59671a651a621862186b996b861a592a39873827376a29671a651a62186219740914061a5879398738273907376a2a621974061a5a67575a3a65363525371a940984087a375a382a3a983a273527321738073637284715371a3414031327084a775a39143a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram672_run0 : Option (Grid 12) := box27686_5_gram672_run0Rows.map Grid.ofRows
private theorem box27686_5_gram672_run0_eq : (box27686_5_gram670_right.bind (run row27686Orientation.signs 32 0x97627691967197619261762196b861a59671a651a621862186b996b861a592a39873827376a29671a651a62186219740914061a5879398738273907376a2a621974061a5a67575a3a65363525371a940984087a375a382a3a983a273527321738073637284715371a3414031327084a775a39143a471a371537143717031)) = box27686_5_gram672_run0 := by decide +kernel

private def box27686_5_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram672_run0.bind (run row27686Orientation.signs 31 0x97627691967197619261762196b861a59671a651a621862186b996b861a592a39873827376a29671a651a62186219740914061a5879398738273907376a2))).map Grid.toRows)
private def box27686_5_gram672_run32 : Option (Grid 12) := box27686_5_gram672_run32Rows.map Grid.ofRows
private theorem box27686_5_gram672_run32_eq : (box27686_5_gram672_run0.bind (run row27686Orientation.signs 31 0x97627691967197619261762196b861a59671a651a621862186b996b861a592a39873827376a29671a651a62186219740914061a5879398738273907376a2)) = box27686_5_gram672_run32 := by decide +kernel

private theorem box27686_5_gram672_run : box27686_5_gram670_right.bind (run row27686Orientation.signs 63 0x97627691967197619261762196b861a59671a651a621862186b996b861a592a39873827376a29671a651a62186219740914061a5879398738273907376a2a621974061a5a67575a3a65363525371a940984087a375a382a3a983a273527321738073637284715371a3414031327084a775a39143a471a371537143717031) = box27686_5_gram672_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x97627691967197619261762196b861a59671a651a621862186b996b861a592a39873827376a29671a651a62186219740914061a5879398738273907376a2a621974061a5a67575a3a65363525371a940984087a375a382a3a983a273527321738073637284715371a3414031327084a775a39143a471a371537143717031 box27686_5_gram672_run0_eq (box27686_5_gram672_run32_eq)

def box27686_5_gram672 : Tree 12 := .close 63 0x97627691967197619261762196b861a59671a651a621862186b996b861a592a39873827376a29671a651a62186219740914061a5879398738273907376a2a621974061a5a67575a3a65363525371a940984087a375a382a3a983a273527321738073637284715371a3414031327084a775a39143a471a371537143717031
private theorem box27686_5_gram672_checked : box27686_5_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram670_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram672_run (by decide +kernel)

def box27686_5_gram670 : Tree 12 := .split 6 0x97a387a3a341a940a0737031 1 7 (-98805576993545) box27686_5_gram671 box27686_5_gram672
private theorem box27686_5_gram670_checked : box27686_5_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram666_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram670_run box27686_5_gram670_left_eq box27686_5_gram670_right_eq box27686_5_gram671_checked box27686_5_gram672_checked

def box27686_5_gram666 : Tree 12 := .split 1 0xa471 3 7 (23545753902577) box27686_5_gram667 box27686_5_gram670
private theorem box27686_5_gram666_checked : box27686_5_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram665_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram666_run box27686_5_gram666_left_eq box27686_5_gram666_right_eq box27686_5_gram667_checked box27686_5_gram670_checked

private def box27686_5_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram665_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_5_gram673_run0 : Option (Grid 12) := box27686_5_gram673_run0Rows.map Grid.ofRows
private theorem box27686_5_gram673_run0_eq : (box27686_5_gram665_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_5_gram673_run0 := by decide +kernel

private theorem box27686_5_gram673_run : box27686_5_gram665_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_5_gram673_run0 :=
  box27686_5_gram673_run0_eq

def box27686_5_gram673 : Tree 12 := .close 1 0xa031
private theorem box27686_5_gram673_checked : box27686_5_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram665_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram673_run (by decide +kernel)

def box27686_5_gram665 : Tree 12 := .split 4 0x9230a93191434371 1 10 (181320498889141) box27686_5_gram666 box27686_5_gram673
private theorem box27686_5_gram665_checked : box27686_5_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram664_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram665_run box27686_5_gram665_left_eq box27686_5_gram665_right_eq box27686_5_gram666_checked box27686_5_gram673_checked

private def box27686_5_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram664_right.bind (run row27686Orientation.signs 13 0x5041403143a75471a341923075a33270a173a471a37143717031))).map Grid.toRows)
private def box27686_5_gram674_run0 : Option (Grid 12) := box27686_5_gram674_run0Rows.map Grid.ofRows
private theorem box27686_5_gram674_run0_eq : (box27686_5_gram664_right.bind (run row27686Orientation.signs 13 0x5041403143a75471a341923075a33270a173a471a37143717031)) = box27686_5_gram674_run0 := by decide +kernel

private theorem box27686_5_gram674_run : box27686_5_gram664_right.bind (run row27686Orientation.signs 13 0x5041403143a75471a341923075a33270a173a471a37143717031) = box27686_5_gram674_run0 :=
  box27686_5_gram674_run0_eq

private def box27686_5_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram674_run0 0 0 1 10 (177037870009289) false).map Grid.toRows)
private def box27686_5_gram674_left : Option (Grid 12) := box27686_5_gram674_leftRows.map Grid.ofRows
private theorem box27686_5_gram674_left_eq : splitChild? row27686Orientation.signs box27686_5_gram674_run0 0 0 1 10 (177037870009289) false = box27686_5_gram674_left := by decide +kernel

private def box27686_5_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram674_run0 0 0 1 10 (177037870009289) true).map Grid.toRows)
private def box27686_5_gram674_right : Option (Grid 12) := box27686_5_gram674_rightRows.map Grid.ofRows
private theorem box27686_5_gram674_right_eq : splitChild? row27686Orientation.signs box27686_5_gram674_run0 0 0 1 10 (177037870009289) true = box27686_5_gram674_right := by decide +kernel

private def box27686_5_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram674_left.bind (run row27686Orientation.signs 8 0xa341a03132a0a27387a1a471a051a341))).map Grid.toRows)
private def box27686_5_gram675_run0 : Option (Grid 12) := box27686_5_gram675_run0Rows.map Grid.ofRows
private theorem box27686_5_gram675_run0_eq : (box27686_5_gram674_left.bind (run row27686Orientation.signs 8 0xa341a03132a0a27387a1a471a051a341)) = box27686_5_gram675_run0 := by decide +kernel

private theorem box27686_5_gram675_run : box27686_5_gram674_left.bind (run row27686Orientation.signs 8 0xa341a03132a0a27387a1a471a051a341) = box27686_5_gram675_run0 :=
  box27686_5_gram675_run0_eq

private def box27686_5_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram675_run0 0 0 3 7 (23545753902577) false).map Grid.toRows)
private def box27686_5_gram675_left : Option (Grid 12) := box27686_5_gram675_leftRows.map Grid.ofRows
private theorem box27686_5_gram675_left_eq : splitChild? row27686Orientation.signs box27686_5_gram675_run0 0 0 3 7 (23545753902577) false = box27686_5_gram675_left := by decide +kernel

private def box27686_5_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram675_run0 0 0 3 7 (23545753902577) true).map Grid.toRows)
private def box27686_5_gram675_right : Option (Grid 12) := box27686_5_gram675_rightRows.map Grid.ofRows
private theorem box27686_5_gram675_right_eq : splitChild? row27686Orientation.signs box27686_5_gram675_run0 0 0 3 7 (23545753902577) true = box27686_5_gram675_right := by decide +kernel

private def box27686_5_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram675_left.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a273a621213061a582a1a62132a021309840914061a5a67587a38493a2738273a65391436352a341a031403132a0984084a743a787a380a3a27352732173637232a075a3a273a0738073537143717031))).map Grid.toRows)
private def box27686_5_gram676_run0 : Option (Grid 12) := box27686_5_gram676_run0Rows.map Grid.ofRows
private theorem box27686_5_gram676_run0_eq : (box27686_5_gram675_left.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a273a621213061a582a1a62132a021309840914061a5a67587a38493a2738273a65391436352a341a031403132a0984084a743a787a380a3a27352732173637232a075a3a273a0738073537143717031)) = box27686_5_gram676_run0 := by decide +kernel

private def box27686_5_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram676_run0.bind (run row27686Orientation.signs 12 0x61a576a2a62161a5a273a621213061a582a1a62132a02130))).map Grid.toRows)
private def box27686_5_gram676_run32 : Option (Grid 12) := box27686_5_gram676_run32Rows.map Grid.ofRows
private theorem box27686_5_gram676_run32_eq : (box27686_5_gram676_run0.bind (run row27686Orientation.signs 12 0x61a576a2a62161a5a273a621213061a582a1a62132a02130)) = box27686_5_gram676_run32 := by decide +kernel

private theorem box27686_5_gram676_run : box27686_5_gram675_left.bind (run row27686Orientation.signs 44 0x61a576a2a62161a5a273a621213061a582a1a62132a021309840914061a5a67587a38493a2738273a65391436352a341a031403132a0984084a743a787a380a3a27352732173637232a075a3a273a0738073537143717031) = box27686_5_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a576a2a62161a5a273a621213061a582a1a62132a021309840914061a5a67587a38493a2738273a65391436352a341a031403132a0984084a743a787a380a3a27352732173637232a075a3a273a0738073537143717031 box27686_5_gram676_run0_eq (box27686_5_gram676_run32_eq)

private def box27686_5_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram676_run32 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram676_left : Option (Grid 12) := box27686_5_gram676_leftRows.map Grid.ofRows
private theorem box27686_5_gram676_left_eq : splitChild? row27686Orientation.signs box27686_5_gram676_run32 0 0 1 7 (-75229885023375) false = box27686_5_gram676_left := by decide +kernel

private def box27686_5_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram676_run32 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram676_right : Option (Grid 12) := box27686_5_gram676_rightRows.map Grid.ofRows
private theorem box27686_5_gram676_right_eq : splitChild? row27686Orientation.signs box27686_5_gram676_run32 0 0 1 7 (-75229885023375) true = box27686_5_gram676_right := by decide +kernel

private def box27686_5_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram676_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671762192a032a09740914096b861a592a390a39873a2739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031))).map Grid.toRows)
private def box27686_5_gram677_run0 : Option (Grid 12) := box27686_5_gram677_run0Rows.map Grid.ofRows
private theorem box27686_5_gram677_run0_eq : (box27686_5_gram676_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671762192a032a09740914096b861a592a390a39873a2739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031)) = box27686_5_gram677_run0 := by decide +kernel

private def box27686_5_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram677_run0.bind (run row27686Orientation.signs 9 0x7693967376926372976276919671762192a0))).map Grid.toRows)
private def box27686_5_gram677_run32 : Option (Grid 12) := box27686_5_gram677_run32Rows.map Grid.ofRows
private theorem box27686_5_gram677_run32_eq : (box27686_5_gram677_run0.bind (run row27686Orientation.signs 9 0x7693967376926372976276919671762192a0)) = box27686_5_gram677_run32 := by decide +kernel

private theorem box27686_5_gram677_run : box27686_5_gram676_left.bind (run row27686Orientation.signs 41 0x7693967376926372976276919671762192a032a09740914096b861a592a390a39873a2739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031) = box27686_5_gram677_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7693967376926372976276919671762192a032a09740914096b861a592a390a39873a2739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031 box27686_5_gram677_run0_eq (box27686_5_gram677_run32_eq)

def box27686_5_gram677 : Tree 12 := .close 41 0x7693967376926372976276919671762192a032a09740914096b861a592a390a39873a2739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031
private theorem box27686_5_gram677_checked : box27686_5_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram676_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram677_run (by decide +kernel)

private def box27686_5_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram676_right.bind (run row27686Orientation.signs 32 0x769196719761974197317621914096b898b661a5a67575a390a3a693217391436352967153719741a34140318621762132a0a94098402130321043a761a5a67575a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_5_gram678_run0 : Option (Grid 12) := box27686_5_gram678_run0Rows.map Grid.ofRows
private theorem box27686_5_gram678_run0_eq : (box27686_5_gram676_right.bind (run row27686Orientation.signs 32 0x769196719761974197317621914096b898b661a5a67575a390a3a693217391436352967153719741a34140318621762132a0a94098402130321043a761a5a67575a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031)) = box27686_5_gram678_run0 := by decide +kernel

private def box27686_5_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram678_run0.bind (run row27686Orientation.signs 19 0x769196719761974197317621914096b898b661a5a67575a390a3a69321739143635296715371))).map Grid.toRows)
private def box27686_5_gram678_run32 : Option (Grid 12) := box27686_5_gram678_run32Rows.map Grid.ofRows
private theorem box27686_5_gram678_run32_eq : (box27686_5_gram678_run0.bind (run row27686Orientation.signs 19 0x769196719761974197317621914096b898b661a5a67575a390a3a69321739143635296715371)) = box27686_5_gram678_run32 := by decide +kernel

private theorem box27686_5_gram678_run : box27686_5_gram676_right.bind (run row27686Orientation.signs 51 0x769196719761974197317621914096b898b661a5a67575a390a3a693217391436352967153719741a34140318621762132a0a94098402130321043a761a5a67575a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031) = box27686_5_gram678_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x769196719761974197317621914096b898b661a5a67575a390a3a693217391436352967153719741a34140318621762132a0a94098402130321043a761a5a67575a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031 box27686_5_gram678_run0_eq (box27686_5_gram678_run32_eq)

def box27686_5_gram678 : Tree 12 := .close 51 0x769196719761974197317621914096b898b661a5a67575a390a3a693217391436352967153719741a34140318621762132a0a94098402130321043a761a5a67575a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031
private theorem box27686_5_gram678_checked : box27686_5_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram676_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram678_run (by decide +kernel)

def box27686_5_gram676 : Tree 12 := .split 44 0x61a576a2a62161a5a273a621213061a582a1a62132a021309840914061a5a67587a38493a2738273a65391436352a341a031403132a0984084a743a787a380a3a27352732173637232a075a3a273a0738073537143717031 1 7 (-75229885023375) box27686_5_gram677 box27686_5_gram678
private theorem box27686_5_gram676_checked : box27686_5_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram675_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram676_run box27686_5_gram676_left_eq box27686_5_gram676_right_eq box27686_5_gram677_checked box27686_5_gram678_checked

private def box27686_5_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram675_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a273a62132a061a5a2738273217382a1a62132a061a5a67587a375a3a2732173a6536352a051a3415041403132a0914084a743a7a2735273637254715371a051a3415041403132a043a787a375a3a273))).map Grid.toRows)
private def box27686_5_gram679_run0 : Option (Grid 12) := box27686_5_gram679_run0Rows.map Grid.ofRows
private theorem box27686_5_gram679_run0_eq : (box27686_5_gram675_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a273a62132a061a5a2738273217382a1a62132a061a5a67587a375a3a2732173a6536352a051a3415041403132a0914084a743a7a2735273637254715371a051a3415041403132a043a787a375a3a273)) = box27686_5_gram679_run0 := by decide +kernel

private def box27686_5_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram679_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a273a62132a061a5a2738273217382a1))).map Grid.toRows)
private def box27686_5_gram679_run32 : Option (Grid 12) := box27686_5_gram679_run32Rows.map Grid.ofRows
private theorem box27686_5_gram679_run32_eq : (box27686_5_gram679_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a273a62132a061a5a2738273217382a1)) = box27686_5_gram679_run32 := by decide +kernel

private theorem box27686_5_gram679_run : box27686_5_gram675_right.bind (run row27686Orientation.signs 47 0x61a5a62161a5a62161a5a62161a5a273a62132a061a5a2738273217382a1a62132a061a5a67587a375a3a2732173a6536352a051a3415041403132a0914084a743a7a2735273637254715371a051a3415041403132a043a787a375a3a273) = box27686_5_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a62161a5a62161a5a62161a5a273a62132a061a5a2738273217382a1a62132a061a5a67587a375a3a2732173a6536352a051a3415041403132a0914084a743a7a2735273637254715371a051a3415041403132a043a787a375a3a273 box27686_5_gram679_run0_eq (box27686_5_gram679_run32_eq)

private def box27686_5_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram679_run32 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram679_left : Option (Grid 12) := box27686_5_gram679_leftRows.map Grid.ofRows
private theorem box27686_5_gram679_left_eq : splitChild? row27686Orientation.signs box27686_5_gram679_run32 0 0 1 7 (-75229885023375) false = box27686_5_gram679_left := by decide +kernel

private def box27686_5_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram679_run32 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram679_right : Option (Grid 12) := box27686_5_gram679_rightRows.map Grid.ofRows
private theorem box27686_5_gram679_right_eq : splitChild? row27686Orientation.signs box27686_5_gram679_run32 0 0 1 7 (-75229885023375) true = box27686_5_gram679_right := by decide +kernel

private def box27686_5_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram679_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398739671862176219740914086b996b861a582a390a39873827321739671a3414031a621862132a0a9409840974043a761a52173a0738073914376a2a072a471847153714371974197317031a621))).map Grid.toRows)
private def box27686_5_gram680_run0 : Option (Grid 12) := box27686_5_gram680_run0Rows.map Grid.ofRows
private theorem box27686_5_gram680_run0_eq : (box27686_5_gram679_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398739671862176219740914086b996b861a582a390a39873827321739671a3414031a621862132a0a9409840974043a761a52173a0738073914376a2a072a471847153714371974197317031a621)) = box27686_5_gram680_run0 := by decide +kernel

private def box27686_5_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram680_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b6637575a398739671862176219740914086b9))).map Grid.toRows)
private def box27686_5_gram680_run32 : Option (Grid 12) := box27686_5_gram680_run32Rows.map Grid.ofRows
private theorem box27686_5_gram680_run32_eq : (box27686_5_gram680_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b6637575a398739671862176219740914086b9)) = box27686_5_gram680_run32 := by decide +kernel

private theorem box27686_5_gram680_run : box27686_5_gram679_left.bind (run row27686Orientation.signs 44 0x63b8b39898b6637575a398739671862176219740914086b996b861a582a390a39873827321739671a3414031a621862132a0a9409840974043a761a52173a0738073914376a2a072a471847153714371974197317031a621) = box27686_5_gram680_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b6637575a398739671862176219740914086b996b861a582a390a39873827321739671a3414031a621862132a0a9409840974043a761a52173a0738073914376a2a072a471847153714371974197317031a621 box27686_5_gram680_run0_eq (box27686_5_gram680_run32_eq)

def box27686_5_gram680 : Tree 12 := .close 44 0x63b8b39898b6637575a398739671862176219740914086b996b861a582a390a39873827321739671a3414031a621862132a0a9409840974043a761a52173a0738073914376a2a072a471847153714371974197317031a621
private theorem box27686_5_gram680_checked : box27686_5_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram679_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram680_run (by decide +kernel)

private def box27686_5_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram679_right.bind (run row27686Orientation.signs 32 0x7196917696a561a576959765957491749754a69397539562635296715471537197317621632192a0a9409740914061a5a67575a392a390a3a273527321739143a0519741a34150314031a62132a0a94043a761a5a67575a32173914376a2a072a471537143717031a621))).map Grid.toRows)
private def box27686_5_gram681_run0 : Option (Grid 12) := box27686_5_gram681_run0Rows.map Grid.ofRows
private theorem box27686_5_gram681_run0_eq : (box27686_5_gram679_right.bind (run row27686Orientation.signs 32 0x7196917696a561a576959765957491749754a69397539562635296715471537197317621632192a0a9409740914061a5a67575a392a390a3a273527321739143a0519741a34150314031a62132a0a94043a761a5a67575a32173914376a2a072a471537143717031a621)) = box27686_5_gram681_run0 := by decide +kernel

private def box27686_5_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram681_run0.bind (run row27686Orientation.signs 21 0x7196917696a561a576959765957491749754a69397539562635296715471537197317621632192a0a940))).map Grid.toRows)
private def box27686_5_gram681_run32 : Option (Grid 12) := box27686_5_gram681_run32Rows.map Grid.ofRows
private theorem box27686_5_gram681_run32_eq : (box27686_5_gram681_run0.bind (run row27686Orientation.signs 21 0x7196917696a561a576959765957491749754a69397539562635296715471537197317621632192a0a940)) = box27686_5_gram681_run32 := by decide +kernel

private theorem box27686_5_gram681_run : box27686_5_gram679_right.bind (run row27686Orientation.signs 53 0x7196917696a561a576959765957491749754a69397539562635296715471537197317621632192a0a9409740914061a5a67575a392a390a3a273527321739143a0519741a34150314031a62132a0a94043a761a5a67575a32173914376a2a072a471537143717031a621) = box27686_5_gram681_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x7196917696a561a576959765957491749754a69397539562635296715471537197317621632192a0a9409740914061a5a67575a392a390a3a273527321739143a0519741a34150314031a62132a0a94043a761a5a67575a32173914376a2a072a471537143717031a621 box27686_5_gram681_run0_eq (box27686_5_gram681_run32_eq)

def box27686_5_gram681 : Tree 12 := .close 53 0x7196917696a561a576959765957491749754a69397539562635296715471537197317621632192a0a9409740914061a5a67575a392a390a3a273527321739143a0519741a34150314031a62132a0a94043a761a5a67575a32173914376a2a072a471537143717031a621
private theorem box27686_5_gram681_checked : box27686_5_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram679_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram681_run (by decide +kernel)

def box27686_5_gram679 : Tree 12 := .split 47 0x61a5a62161a5a62161a5a62161a5a273a62132a061a5a2738273217382a1a62132a061a5a67587a375a3a2732173a6536352a051a3415041403132a0914084a743a7a2735273637254715371a051a3415041403132a043a787a375a3a273 1 7 (-75229885023375) box27686_5_gram680 box27686_5_gram681
private theorem box27686_5_gram679_checked : box27686_5_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram675_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram679_run box27686_5_gram679_left_eq box27686_5_gram679_right_eq box27686_5_gram680_checked box27686_5_gram681_checked

def box27686_5_gram675 : Tree 12 := .split 8 0xa341a03132a0a27387a1a471a051a341 3 7 (23545753902577) box27686_5_gram676 box27686_5_gram679
private theorem box27686_5_gram675_checked : box27686_5_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram674_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram675_run box27686_5_gram675_left_eq box27686_5_gram675_right_eq box27686_5_gram676_checked box27686_5_gram679_checked

private def box27686_5_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram674_right.bind (run row27686Orientation.signs 32 0x94539562965295715471537196a092a0a9409740914060a9a67575a352a371a390a3a273a9439143a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a173a07373a153a1a471a341a431a031))).map Grid.toRows)
private def box27686_5_gram682_run0 : Option (Grid 12) := box27686_5_gram682_run0Rows.map Grid.ofRows
private theorem box27686_5_gram682_run0_eq : (box27686_5_gram674_right.bind (run row27686Orientation.signs 32 0x94539562965295715471537196a092a0a9409740914060a9a67575a352a371a390a3a273a9439143a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a173a07373a153a1a471a341a431a031)) = box27686_5_gram682_run0 := by decide +kernel

private def box27686_5_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram682_run0.bind (run row27686Orientation.signs 14 0x94539562965295715471537196a092a0a9409740914060a9a67575a3))).map Grid.toRows)
private def box27686_5_gram682_run32 : Option (Grid 12) := box27686_5_gram682_run32Rows.map Grid.ofRows
private theorem box27686_5_gram682_run32_eq : (box27686_5_gram682_run0.bind (run row27686Orientation.signs 14 0x94539562965295715471537196a092a0a9409740914060a9a67575a3)) = box27686_5_gram682_run32 := by decide +kernel

private theorem box27686_5_gram682_run : box27686_5_gram674_right.bind (run row27686Orientation.signs 46 0x94539562965295715471537196a092a0a9409740914060a9a67575a352a371a390a3a273a9439143a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a173a07373a153a1a471a341a431a031) = box27686_5_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x94539562965295715471537196a092a0a9409740914060a9a67575a352a371a390a3a273a9439143a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a173a07373a153a1a471a341a431a031 box27686_5_gram682_run0_eq (box27686_5_gram682_run32_eq)

def box27686_5_gram682 : Tree 12 := .close 46 0x94539562965295715471537196a092a0a9409740914060a9a67575a352a371a390a3a273a9439143a072605273a1a47153714371a341a0317031403132a0a94043a775a352a371a3a2735273a173a07373a153a1a471a341a431a031
private theorem box27686_5_gram682_checked : box27686_5_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram682_run (by decide +kernel)

def box27686_5_gram674 : Tree 12 := .split 13 0x5041403143a75471a341923075a33270a173a471a37143717031 1 10 (177037870009289) box27686_5_gram675 box27686_5_gram682
private theorem box27686_5_gram674_checked : box27686_5_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram664_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram674_run box27686_5_gram674_left_eq box27686_5_gram674_right_eq box27686_5_gram675_checked box27686_5_gram682_checked

def box27686_5_gram664 : Tree 12 := .split 2 0x437575a3 1 7 (-87017731008460) box27686_5_gram665 box27686_5_gram674
theorem box27686_5_gram664_checked : box27686_5_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram664_run box27686_5_gram664_left_eq box27686_5_gram664_right_eq box27686_5_gram665_checked box27686_5_gram674_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
