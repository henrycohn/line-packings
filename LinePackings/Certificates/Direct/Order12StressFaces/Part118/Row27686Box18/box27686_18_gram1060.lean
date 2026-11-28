module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1059_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_18_gram1060_run0 : Option (Grid 12) := box27686_18_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1060_run0_eq : (box27686_18_gram1059_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_18_gram1060_run0 := by decide +kernel

private theorem box27686_18_gram1060_run : box27686_18_gram1059_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_18_gram1060_run0 :=
  box27686_18_gram1060_run0_eq

private def box27686_18_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1060_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram1060_left : Option (Grid 12) := box27686_18_gram1060_leftRows.map Grid.ofRows
private theorem box27686_18_gram1060_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1060_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1060_left := by decide +kernel

private def box27686_18_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1060_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram1060_right : Option (Grid 12) := box27686_18_gram1060_rightRows.map Grid.ofRows
private theorem box27686_18_gram1060_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1060_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1060_right := by decide +kernel

private theorem box27686_18_gram1061_run : box27686_18_gram1060_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1060_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1060_left

private def box27686_18_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1060_left 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1061_left : Option (Grid 12) := box27686_18_gram1061_leftRows.map Grid.ofRows
private theorem box27686_18_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1060_left 0 0 1 7 (-80811193547058) false = box27686_18_gram1061_left := by decide +kernel

private def box27686_18_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1060_left 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1061_right : Option (Grid 12) := box27686_18_gram1061_rightRows.map Grid.ofRows
private theorem box27686_18_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1060_left 0 0 1 7 (-80811193547058) true = box27686_18_gram1061_right := by decide +kernel

private def box27686_18_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1061_left.bind (run row27686Orientation.signs 23 0xb7838741817384718741b398849398739871a9409740914087a3a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1062_run0 : Option (Grid 12) := box27686_18_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1062_run0_eq : (box27686_18_gram1061_left.bind (run row27686Orientation.signs 23 0xb7838741817384718741b398849398739871a9409740914087a3a073a3419731403132709143a471a37143717031)) = box27686_18_gram1062_run0 := by decide +kernel

private theorem box27686_18_gram1062_run : box27686_18_gram1061_left.bind (run row27686Orientation.signs 23 0xb7838741817384718741b398849398739871a9409740914087a3a073a3419731403132709143a471a37143717031) = box27686_18_gram1062_run0 :=
  box27686_18_gram1062_run0_eq

private def box27686_18_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1062_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1062_left : Option (Grid 12) := box27686_18_gram1062_leftRows.map Grid.ofRows
private theorem box27686_18_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1062_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1062_left := by decide +kernel

private def box27686_18_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1062_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1062_right : Option (Grid 12) := box27686_18_gram1062_rightRows.map Grid.ofRows
private theorem box27686_18_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1062_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1062_right := by decide +kernel

private def box27686_18_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1062_left.bind (run row27686Orientation.signs 10 0x40a880a4a094a983a073807387a1a471a371a341))).map Grid.toRows)
private def box27686_18_gram1063_run0 : Option (Grid 12) := box27686_18_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1063_run0_eq : (box27686_18_gram1062_left.bind (run row27686Orientation.signs 10 0x40a880a4a094a983a073807387a1a471a371a341)) = box27686_18_gram1063_run0 := by decide +kernel

private theorem box27686_18_gram1063_run : box27686_18_gram1062_left.bind (run row27686Orientation.signs 10 0x40a880a4a094a983a073807387a1a471a371a341) = box27686_18_gram1063_run0 :=
  box27686_18_gram1063_run0_eq

def box27686_18_gram1063 : Tree 12 := .close 10 0x40a880a4a094a983a073807387a1a471a371a341
private theorem box27686_18_gram1063_checked : box27686_18_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1062_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1063_run (by decide +kernel)

private def box27686_18_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1062_right.bind (run row27686Orientation.signs 32 0xb265b573b253b562b532b7818741b19852b6b2659174b2a3b1939783b573a27381738741b398b79498a387a3a98397839873527381735371a341a94087a390a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_18_gram1064_run0 : Option (Grid 12) := box27686_18_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1064_run0_eq : (box27686_18_gram1062_right.bind (run row27686Orientation.signs 32 0xb265b573b253b562b532b7818741b19852b6b2659174b2a3b1939783b573a27381738741b398b79498a387a3a98397839873527381735371a341a94087a390a3a983a07375a1a471a341)) = box27686_18_gram1064_run0 := by decide +kernel

private def box27686_18_gram1064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1064_run0.bind (run row27686Orientation.signs 5 0xb265b573b253b562b532))).map Grid.toRows)
private def box27686_18_gram1064_run32 : Option (Grid 12) := box27686_18_gram1064_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1064_run32_eq : (box27686_18_gram1064_run0.bind (run row27686Orientation.signs 5 0xb265b573b253b562b532)) = box27686_18_gram1064_run32 := by decide +kernel

private theorem box27686_18_gram1064_run : box27686_18_gram1062_right.bind (run row27686Orientation.signs 37 0xb265b573b253b562b532b7818741b19852b6b2659174b2a3b1939783b573a27381738741b398b79498a387a3a98397839873527381735371a341a94087a390a3a983a07375a1a471a341) = box27686_18_gram1064_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb265b573b253b562b532b7818741b19852b6b2659174b2a3b1939783b573a27381738741b398b79498a387a3a98397839873527381735371a341a94087a390a3a983a07375a1a471a341 box27686_18_gram1064_run0_eq (box27686_18_gram1064_run32_eq)

def box27686_18_gram1064 : Tree 12 := .close 37 0xb265b573b253b562b532b7818741b19852b6b2659174b2a3b1939783b573a27381738741b398b79498a387a3a98397839873527381735371a341a94087a390a3a983a07375a1a471a341
private theorem box27686_18_gram1064_checked : box27686_18_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1062_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1064_run (by decide +kernel)

def box27686_18_gram1062 : Tree 12 := .split 23 0xb7838741817384718741b398849398739871a9409740914087a3a073a3419731403132709143a471a37143717031 1 10 (126806222895172) box27686_18_gram1063 box27686_18_gram1064
private theorem box27686_18_gram1062_checked : box27686_18_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1061_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1062_run box27686_18_gram1062_left_eq box27686_18_gram1062_right_eq box27686_18_gram1063_checked box27686_18_gram1064_checked

private def box27686_18_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1061_right.bind (run row27686Orientation.signs 18 0x8493984084938473807387a3217363729831403132709143a471a3716371537143717031))).map Grid.toRows)
private def box27686_18_gram1065_run0 : Option (Grid 12) := box27686_18_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1065_run0_eq : (box27686_18_gram1061_right.bind (run row27686Orientation.signs 18 0x8493984084938473807387a3217363729831403132709143a471a3716371537143717031)) = box27686_18_gram1065_run0 := by decide +kernel

private theorem box27686_18_gram1065_run : box27686_18_gram1061_right.bind (run row27686Orientation.signs 18 0x8493984084938473807387a3217363729831403132709143a471a3716371537143717031) = box27686_18_gram1065_run0 :=
  box27686_18_gram1065_run0_eq

private def box27686_18_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1065_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1065_left : Option (Grid 12) := box27686_18_gram1065_leftRows.map Grid.ofRows
private theorem box27686_18_gram1065_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1065_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1065_left := by decide +kernel

private def box27686_18_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1065_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1065_right : Option (Grid 12) := box27686_18_gram1065_rightRows.map Grid.ofRows
private theorem box27686_18_gram1065_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1065_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1065_right := by decide +kernel

private def box27686_18_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1065_left.bind (run row27686Orientation.signs 32 0x8762763287a176919681826186213270974086b963b996b8b39861a598a396a382739173817363529671705187415031a6218621a94063b8b39861a5917498a390a38493a9839783987352738173a073a65376536352537170519741a341a9409840914084a7a67587a382a380a3a27382735273a073507387a175a1a471a371a341))).map Grid.toRows)
private def box27686_18_gram1066_run0 : Option (Grid 12) := box27686_18_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1066_run0_eq : (box27686_18_gram1065_left.bind (run row27686Orientation.signs 32 0x8762763287a176919681826186213270974086b963b996b8b39861a598a396a382739173817363529671705187415031a6218621a94063b8b39861a5917498a390a38493a9839783987352738173a073a65376536352537170519741a341a9409840914084a7a67587a382a380a3a27382735273a073507387a175a1a471a371a341)) = box27686_18_gram1066_run0 := by decide +kernel

private def box27686_18_gram1066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1066_run0.bind (run row27686Orientation.signs 32 0x8762763287a176919681826186213270974086b963b996b8b39861a598a396a382739173817363529671705187415031a6218621a94063b8b39861a5917498a390a3))).map Grid.toRows)
private def box27686_18_gram1066_run32 : Option (Grid 12) := box27686_18_gram1066_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1066_run32_eq : (box27686_18_gram1066_run0.bind (run row27686Orientation.signs 32 0x8762763287a176919681826186213270974086b963b996b8b39861a598a396a382739173817363529671705187415031a6218621a94063b8b39861a5917498a390a3)) = box27686_18_gram1066_run32 := by decide +kernel

private def box27686_18_gram1066_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1066_run32.bind (run row27686Orientation.signs 1 0x8762))).map Grid.toRows)
private def box27686_18_gram1066_run64 : Option (Grid 12) := box27686_18_gram1066_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1066_run64_eq : (box27686_18_gram1066_run32.bind (run row27686Orientation.signs 1 0x8762)) = box27686_18_gram1066_run64 := by decide +kernel

private theorem box27686_18_gram1066_run : box27686_18_gram1065_left.bind (run row27686Orientation.signs 65 0x8762763287a176919681826186213270974086b963b996b8b39861a598a396a382739173817363529671705187415031a6218621a94063b8b39861a5917498a390a38493a9839783987352738173a073a65376536352537170519741a341a9409840914084a7a67587a382a380a3a27382735273a073507387a175a1a471a371a341) = box27686_18_gram1066_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x8762763287a176919681826186213270974086b963b996b8b39861a598a396a382739173817363529671705187415031a6218621a94063b8b39861a5917498a390a38493a9839783987352738173a073a65376536352537170519741a341a9409840914084a7a67587a382a380a3a27382735273a073507387a175a1a471a371a341 box27686_18_gram1066_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x8762763287a176919681826186213270974086b963b996b8b39861a598a396a382739173817363529671705187415031a6218621a94063b8b39861a5917498a390a3 box27686_18_gram1066_run32_eq (box27686_18_gram1066_run64_eq))

def box27686_18_gram1066 : Tree 12 := .close 65 0x8762763287a176919681826186213270974086b963b996b8b39861a598a396a382739173817363529671705187415031a6218621a94063b8b39861a5917498a390a38493a9839783987352738173a073a65376536352537170519741a341a9409840914084a7a67587a382a380a3a27382735273a073507387a175a1a471a371a341
private theorem box27686_18_gram1066_checked : box27686_18_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1065_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1066_run (by decide +kernel)

private def box27686_18_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1065_right.bind (run row27686Orientation.signs 32 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a94098409740954086b996b861a590a382738173967184718741a6218621a940984061a590a39783827381738073765363528471a05187415031a621a94061a587a392a382a390a38493a983a273827352738173a073a65363528471547153719741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a341))).map Grid.toRows)
private def box27686_18_gram1067_run0 : Option (Grid 12) := box27686_18_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1067_run0_eq : (box27686_18_gram1065_right.bind (run row27686Orientation.signs 32 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a94098409740954086b996b861a590a382738173967184718741a6218621a940984061a590a39783827381738073765363528471a05187415031a621a94061a587a392a382a390a38493a983a273827352738173a073a65363528471547153719741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a341)) = box27686_18_gram1067_run0 := by decide +kernel

private def box27686_18_gram1067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1067_run0.bind (run row27686Orientation.signs 32 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a94098409740954086b996b861a590a382738173967184718741a6218621a940984061a590a39783827381738073765363528471a05187415031a621a94061a587a3))).map Grid.toRows)
private def box27686_18_gram1067_run32 : Option (Grid 12) := box27686_18_gram1067_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1067_run32_eq : (box27686_18_gram1067_run0.bind (run row27686Orientation.signs 32 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a94098409740954086b996b861a590a382738173967184718741a6218621a940984061a590a39783827381738073765363528471a05187415031a621a94061a587a3)) = box27686_18_gram1067_run32 := by decide +kernel

private def box27686_18_gram1067_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1067_run32.bind (run row27686Orientation.signs 17 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a940))).map Grid.toRows)
private def box27686_18_gram1067_run64 : Option (Grid 12) := box27686_18_gram1067_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1067_run64_eq : (box27686_18_gram1067_run32.bind (run row27686Orientation.signs 17 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a940)) = box27686_18_gram1067_run64 := by decide +kernel

private theorem box27686_18_gram1067_run : box27686_18_gram1065_right.bind (run row27686Orientation.signs 81 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a94098409740954086b996b861a590a382738173967184718741a6218621a940984061a590a39783827381738073765363528471a05187415031a621a94061a587a392a382a390a38493a983a273827352738173a073a65363528471547153719741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a341) = box27686_18_gram1067_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a94098409740954086b996b861a590a382738173967184718741a6218621a940984061a590a39783827381738073765363528471a05187415031a621a94061a587a392a382a390a38493a983a273827352738173a073a65363528471547153719741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a341 box27686_18_gram1067_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a94098409740954086b996b861a590a382738173967184718741a6218621a940984061a590a39783827381738073765363528471a05187415031a621a94061a587a3 box27686_18_gram1067_run32_eq (box27686_18_gram1067_run64_eq))

def box27686_18_gram1067 : Tree 12 := .close 81 0x769196719761763163a996b863b8b39898b696a561a5a69376929562862192a0a94098409740954086b996b861a590a382738173967184718741a6218621a940984061a590a39783827381738073765363528471a05187415031a621a94061a587a392a382a390a38493a983a273827352738173a073a65363528471547153719741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a341
private theorem box27686_18_gram1067_checked : box27686_18_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1065_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1067_run (by decide +kernel)

def box27686_18_gram1065 : Tree 12 := .split 18 0x8493984084938473807387a3217363729831403132709143a471a3716371537143717031 1 10 (126806222895172) box27686_18_gram1066 box27686_18_gram1067
private theorem box27686_18_gram1065_checked : box27686_18_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1061_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1065_run box27686_18_gram1065_left_eq box27686_18_gram1065_right_eq box27686_18_gram1066_checked box27686_18_gram1067_checked

def box27686_18_gram1061 : Tree 12 := .split 0 0x0 1 7 (-80811193547058) box27686_18_gram1062 box27686_18_gram1065
private theorem box27686_18_gram1061_checked : box27686_18_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1060_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1061_run box27686_18_gram1061_left_eq box27686_18_gram1061_right_eq box27686_18_gram1062_checked box27686_18_gram1065_checked

private theorem box27686_18_gram1068_run : box27686_18_gram1060_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1060_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1060_right

private def box27686_18_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1060_right 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1068_left : Option (Grid 12) := box27686_18_gram1068_leftRows.map Grid.ofRows
private theorem box27686_18_gram1068_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1060_right 0 0 1 7 (-80811193547058) false = box27686_18_gram1068_left := by decide +kernel

private def box27686_18_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1060_right 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1068_right : Option (Grid 12) := box27686_18_gram1068_rightRows.map Grid.ofRows
private theorem box27686_18_gram1068_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1060_right 0 0 1 7 (-80811193547058) true = box27686_18_gram1068_right := by decide +kernel

private def box27686_18_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1068_left.bind (run row27686Orientation.signs 30 0xb1938741a940b398819398739073847187419740914084939783981084a797a387a3a0738073a34140313270a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1069_run0 : Option (Grid 12) := box27686_18_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1069_run0_eq : (box27686_18_gram1068_left.bind (run row27686Orientation.signs 30 0xb1938741a940b398819398739073847187419740914084939783981084a797a387a3a0738073a34140313270a94087a3a0739143a471a37143717031)) = box27686_18_gram1069_run0 := by decide +kernel

private theorem box27686_18_gram1069_run : box27686_18_gram1068_left.bind (run row27686Orientation.signs 30 0xb1938741a940b398819398739073847187419740914084939783981084a797a387a3a0738073a34140313270a94087a3a0739143a471a37143717031) = box27686_18_gram1069_run0 :=
  box27686_18_gram1069_run0_eq

private def box27686_18_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1069_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1069_left : Option (Grid 12) := box27686_18_gram1069_leftRows.map Grid.ofRows
private theorem box27686_18_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1069_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1069_left := by decide +kernel

private def box27686_18_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1069_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1069_right : Option (Grid 12) := box27686_18_gram1069_rightRows.map Grid.ofRows
private theorem box27686_18_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1069_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1069_right := by decide +kernel

private def box27686_18_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1069_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_18_gram1070_run0 : Option (Grid 12) := box27686_18_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1070_run0_eq : (box27686_18_gram1069_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_18_gram1070_run0 := by decide +kernel

private theorem box27686_18_gram1070_run : box27686_18_gram1069_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_18_gram1070_run0 :=
  box27686_18_gram1070_run0_eq

def box27686_18_gram1070 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_18_gram1070_checked : box27686_18_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1069_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1070_run (by decide +kernel)

private def box27686_18_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1069_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a2735273ba81b7815371a341b398b198b794917498a397a3a98375a1a471a341))).map Grid.toRows)
private def box27686_18_gram1071_run0 : Option (Grid 12) := box27686_18_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1071_run0_eq : (box27686_18_gram1069_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a2735273ba81b7815371a341b398b198b794917498a397a3a98375a1a471a341)) = box27686_18_gram1071_run0 := by decide +kernel

private theorem box27686_18_gram1071_run : box27686_18_gram1069_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a2735273ba81b7815371a341b398b198b794917498a397a3a98375a1a471a341) = box27686_18_gram1071_run0 :=
  box27686_18_gram1071_run0_eq

def box27686_18_gram1071 : Tree 12 := .close 19 0x52b6b2a3b573a2735273ba81b7815371a341b398b198b794917498a397a3a98375a1a471a341
private theorem box27686_18_gram1071_checked : box27686_18_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1069_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1071_run (by decide +kernel)

def box27686_18_gram1069 : Tree 12 := .split 30 0xb1938741a940b398819398739073847187419740914084939783981084a797a387a3a0738073a34140313270a94087a3a0739143a471a37143717031 1 10 (126806222895172) box27686_18_gram1070 box27686_18_gram1071
private theorem box27686_18_gram1069_checked : box27686_18_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1068_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1069_run box27686_18_gram1069_left_eq box27686_18_gram1069_right_eq box27686_18_gram1070_checked box27686_18_gram1071_checked

private def box27686_18_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1068_right.bind (run row27686Orientation.signs 32 0x80738471874184a784938741984084a7874184a784938741984084a7874184a787938493984084a787938073984084a7879398408430849380739871a940974087a32173a0736372a3419731403132709143a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram1072_run0 : Option (Grid 12) := box27686_18_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1072_run0_eq : (box27686_18_gram1068_right.bind (run row27686Orientation.signs 32 0x80738471874184a784938741984084a7874184a784938741984084a7874184a787938493984084a787938073984084a7879398408430849380739871a940974087a32173a0736372a3419731403132709143a471a371537143717031)) = box27686_18_gram1072_run0 := by decide +kernel

private def box27686_18_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1072_run0.bind (run row27686Orientation.signs 14 0x80738471874184a784938741984084a7874184a784938741984084a7))).map Grid.toRows)
private def box27686_18_gram1072_run32 : Option (Grid 12) := box27686_18_gram1072_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1072_run32_eq : (box27686_18_gram1072_run0.bind (run row27686Orientation.signs 14 0x80738471874184a784938741984084a7874184a784938741984084a7)) = box27686_18_gram1072_run32 := by decide +kernel

private theorem box27686_18_gram1072_run : box27686_18_gram1068_right.bind (run row27686Orientation.signs 46 0x80738471874184a784938741984084a7874184a784938741984084a7874184a787938493984084a787938073984084a7879398408430849380739871a940974087a32173a0736372a3419731403132709143a471a371537143717031) = box27686_18_gram1072_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x80738471874184a784938741984084a7874184a784938741984084a7874184a787938493984084a787938073984084a7879398408430849380739871a940974087a32173a0736372a3419731403132709143a471a371537143717031 box27686_18_gram1072_run0_eq (box27686_18_gram1072_run32_eq)

private def box27686_18_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1072_run32 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1072_left : Option (Grid 12) := box27686_18_gram1072_leftRows.map Grid.ofRows
private theorem box27686_18_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1072_run32 0 0 1 10 (126806222895172) false = box27686_18_gram1072_left := by decide +kernel

private def box27686_18_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1072_run32 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1072_right : Option (Grid 12) := box27686_18_gram1072_rightRows.map Grid.ofRows
private theorem box27686_18_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1072_run32 0 0 1 10 (126806222895172) true = box27686_18_gram1072_right := by decide +kernel

private def box27686_18_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1072_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b1939783527381738741a341a940b39884a798a387a3a983a07375a1a471a3718741a3419840))).map Grid.toRows)
private def box27686_18_gram1073_run0 : Option (Grid 12) := box27686_18_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1073_run0_eq : (box27686_18_gram1072_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b1939783527381738741a341a940b39884a798a387a3a983a07375a1a471a3718741a3419840)) = box27686_18_gram1073_run0 := by decide +kernel

private theorem box27686_18_gram1073_run : box27686_18_gram1072_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b1939783527381738741a341a940b39884a798a387a3a983a07375a1a471a3718741a3419840) = box27686_18_gram1073_run0 :=
  box27686_18_gram1073_run0_eq

def box27686_18_gram1073 : Tree 12 := .close 31 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b1939783527381738741a341a940b39884a798a387a3a983a07375a1a471a3718741a3419840
private theorem box27686_18_gram1073_checked : box27686_18_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1072_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1073_run (by decide +kernel)

private def box27686_18_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1072_right.bind (run row27686Orientation.signs 32 0x409898b69671847186217621974086b996b861a58173769296718741a62186219840914061a590a382738173807376928471a05187415031a62192a061a587a392a3a9839783a2738173a6536352847153718741a341504187a35273a07375a1a471a341))).map Grid.toRows)
private def box27686_18_gram1074_run0 : Option (Grid 12) := box27686_18_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1074_run0_eq : (box27686_18_gram1072_right.bind (run row27686Orientation.signs 32 0x409898b69671847186217621974086b996b861a58173769296718741a62186219840914061a590a382738173807376928471a05187415031a62192a061a587a392a3a9839783a2738173a6536352847153718741a341504187a35273a07375a1a471a341)) = box27686_18_gram1074_run0 := by decide +kernel

private def box27686_18_gram1074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1074_run0.bind (run row27686Orientation.signs 18 0x409898b69671847186217621974086b996b861a58173769296718741a621862198409140))).map Grid.toRows)
private def box27686_18_gram1074_run32 : Option (Grid 12) := box27686_18_gram1074_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1074_run32_eq : (box27686_18_gram1074_run0.bind (run row27686Orientation.signs 18 0x409898b69671847186217621974086b996b861a58173769296718741a621862198409140)) = box27686_18_gram1074_run32 := by decide +kernel

private theorem box27686_18_gram1074_run : box27686_18_gram1072_right.bind (run row27686Orientation.signs 50 0x409898b69671847186217621974086b996b861a58173769296718741a62186219840914061a590a382738173807376928471a05187415031a62192a061a587a392a3a9839783a2738173a6536352847153718741a341504187a35273a07375a1a471a341) = box27686_18_gram1074_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409898b69671847186217621974086b996b861a58173769296718741a62186219840914061a590a382738173807376928471a05187415031a62192a061a587a392a3a9839783a2738173a6536352847153718741a341504187a35273a07375a1a471a341 box27686_18_gram1074_run0_eq (box27686_18_gram1074_run32_eq)

def box27686_18_gram1074 : Tree 12 := .close 50 0x409898b69671847186217621974086b996b861a58173769296718741a62186219840914061a590a382738173807376928471a05187415031a62192a061a587a392a3a9839783a2738173a6536352847153718741a341504187a35273a07375a1a471a341
private theorem box27686_18_gram1074_checked : box27686_18_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1072_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1074_run (by decide +kernel)

def box27686_18_gram1072 : Tree 12 := .split 46 0x80738471874184a784938741984084a7874184a784938741984084a7874184a787938493984084a787938073984084a7879398408430849380739871a940974087a32173a0736372a3419731403132709143a471a371537143717031 1 10 (126806222895172) box27686_18_gram1073 box27686_18_gram1074
private theorem box27686_18_gram1072_checked : box27686_18_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1068_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1072_run box27686_18_gram1072_left_eq box27686_18_gram1072_right_eq box27686_18_gram1073_checked box27686_18_gram1074_checked

def box27686_18_gram1068 : Tree 12 := .split 0 0x0 1 7 (-80811193547058) box27686_18_gram1069 box27686_18_gram1072
private theorem box27686_18_gram1068_checked : box27686_18_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1060_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1068_run box27686_18_gram1068_left_eq box27686_18_gram1068_right_eq box27686_18_gram1069_checked box27686_18_gram1072_checked

def box27686_18_gram1060 : Tree 12 := .split 2 0x75a1a941 3 7 (28664644672305) box27686_18_gram1061 box27686_18_gram1068
theorem box27686_18_gram1060_checked : box27686_18_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1059_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1060_run box27686_18_gram1060_left_eq box27686_18_gram1060_right_eq box27686_18_gram1061_checked box27686_18_gram1068_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
