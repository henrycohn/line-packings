module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1132_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_16_gram1133_run0 : Option (Grid 12) := box27686_16_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1133_run0_eq : (box27686_16_gram1132_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_16_gram1133_run0 := by decide +kernel

private theorem box27686_16_gram1133_run : box27686_16_gram1132_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_16_gram1133_run0 :=
  box27686_16_gram1133_run0_eq

private def box27686_16_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1133_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram1133_left : Option (Grid 12) := box27686_16_gram1133_leftRows.map Grid.ofRows
private theorem box27686_16_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1133_run0 0 0 3 7 (51741067376034) false = box27686_16_gram1133_left := by decide +kernel

private def box27686_16_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1133_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram1133_right : Option (Grid 12) := box27686_16_gram1133_rightRows.map Grid.ofRows
private theorem box27686_16_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1133_run0 0 0 3 7 (51741067376034) true = box27686_16_gram1133_right := by decide +kernel

private theorem box27686_16_gram1134_run : box27686_16_gram1133_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1133_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1133_left

private def box27686_16_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1133_left 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1134_left : Option (Grid 12) := box27686_16_gram1134_leftRows.map Grid.ofRows
private theorem box27686_16_gram1134_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1133_left 0 0 1 7 (-56861732013596) false = box27686_16_gram1134_left := by decide +kernel

private def box27686_16_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1133_left 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1134_right : Option (Grid 12) := box27686_16_gram1134_rightRows.map Grid.ofRows
private theorem box27686_16_gram1134_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1133_left 0 0 1 7 (-56861732013596) true = box27686_16_gram1134_right := by decide +kernel

private def box27686_16_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1134_left.bind (run row27686Orientation.signs 15 0x91408493217363729871537197314031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_16_gram1135_run0 : Option (Grid 12) := box27686_16_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1135_run0_eq : (box27686_16_gram1134_left.bind (run row27686Orientation.signs 15 0x91408493217363729871537197314031327087a3914375a1a37143717031)) = box27686_16_gram1135_run0 := by decide +kernel

private theorem box27686_16_gram1135_run : box27686_16_gram1134_left.bind (run row27686Orientation.signs 15 0x91408493217363729871537197314031327087a3914375a1a37143717031) = box27686_16_gram1135_run0 :=
  box27686_16_gram1135_run0_eq

private def box27686_16_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1135_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1135_left : Option (Grid 12) := box27686_16_gram1135_leftRows.map Grid.ofRows
private theorem box27686_16_gram1135_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1135_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1135_left := by decide +kernel

private def box27686_16_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1135_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1135_right : Option (Grid 12) := box27686_16_gram1135_rightRows.map Grid.ofRows
private theorem box27686_16_gram1135_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1135_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1135_right := by decide +kernel

private def box27686_16_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1135_left.bind (run row27686Orientation.signs 32 0x719696a561a595749174a693978395626352763287a1967192a03270a940974063b996b8b39861a598a38193a0737653a051705197415031a6218621a94061a598a3a983a273827352738173a0735073a65398436352847154715371a341a940984084a787a3a9835273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1136_run0 : Option (Grid 12) := box27686_16_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1136_run0_eq : (box27686_16_gram1135_left.bind (run row27686Orientation.signs 32 0x719696a561a595749174a693978395626352763287a1967192a03270a940974063b996b8b39861a598a38193a0737653a051705197415031a6218621a94061a598a3a983a273827352738173a0735073a65398436352847154715371a341a940984084a787a3a9835273a073807387a175a1a471a371)) = box27686_16_gram1136_run0 := by decide +kernel

private def box27686_16_gram1136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1136_run0.bind (run row27686Orientation.signs 27 0x719696a561a595749174a693978395626352763287a1967192a03270a940974063b996b8b39861a598a38193a0737653a05170519741))).map Grid.toRows)
private def box27686_16_gram1136_run32 : Option (Grid 12) := box27686_16_gram1136_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1136_run32_eq : (box27686_16_gram1136_run0.bind (run row27686Orientation.signs 27 0x719696a561a595749174a693978395626352763287a1967192a03270a940974063b996b8b39861a598a38193a0737653a05170519741)) = box27686_16_gram1136_run32 := by decide +kernel

private theorem box27686_16_gram1136_run : box27686_16_gram1135_left.bind (run row27686Orientation.signs 59 0x719696a561a595749174a693978395626352763287a1967192a03270a940974063b996b8b39861a598a38193a0737653a051705197415031a6218621a94061a598a3a983a273827352738173a0735073a65398436352847154715371a341a940984084a787a3a9835273a073807387a175a1a471a371) = box27686_16_gram1136_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x719696a561a595749174a693978395626352763287a1967192a03270a940974063b996b8b39861a598a38193a0737653a051705197415031a6218621a94061a598a3a983a273827352738173a0735073a65398436352847154715371a341a940984084a787a3a9835273a073807387a175a1a471a371 box27686_16_gram1136_run0_eq (box27686_16_gram1136_run32_eq)

def box27686_16_gram1136 : Tree 12 := .close 59 0x719696a561a595749174a693978395626352763287a1967192a03270a940974063b996b8b39861a598a38193a0737653a051705197415031a6218621a94061a598a3a983a273827352738173a0735073a65398436352847154715371a341a940984084a787a3a9835273a073807387a175a1a471a371
private theorem box27686_16_gram1136_checked : box27686_16_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1135_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1136_run (by decide +kernel)

private def box27686_16_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1135_right.bind (run row27686Orientation.signs 32 0x409898b680739671974186217621984086b996b861a596718471a621862161a581939783827376a2a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_16_gram1137_run0 : Option (Grid 12) := box27686_16_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1137_run0_eq : (box27686_16_gram1135_right.bind (run row27686Orientation.signs 32 0x409898b680739671974186217621984086b996b861a596718471a621862161a581939783827376a2a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371)) = box27686_16_gram1137_run0 := by decide +kernel

private def box27686_16_gram1137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1137_run0.bind (run row27686Orientation.signs 10 0x409898b680739671974186217621984086b996b8))).map Grid.toRows)
private def box27686_16_gram1137_run32 : Option (Grid 12) := box27686_16_gram1137_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1137_run32_eq : (box27686_16_gram1137_run0.bind (run row27686Orientation.signs 10 0x409898b680739671974186217621984086b996b8)) = box27686_16_gram1137_run32 := by decide +kernel

private theorem box27686_16_gram1137_run : box27686_16_gram1135_right.bind (run row27686Orientation.signs 42 0x409898b680739671974186217621984086b996b861a596718471a621862161a581939783827376a2a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371) = box27686_16_gram1137_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b680739671974186217621984086b996b861a596718471a621862161a581939783827376a2a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371 box27686_16_gram1137_run0_eq (box27686_16_gram1137_run32_eq)

def box27686_16_gram1137 : Tree 12 := .close 42 0x409898b680739671974186217621984086b996b861a596718471a621862161a581939783827376a2a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371
private theorem box27686_16_gram1137_checked : box27686_16_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1135_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1137_run (by decide +kernel)

def box27686_16_gram1135 : Tree 12 := .split 15 0x91408493217363729871537197314031327087a3914375a1a37143717031 1 10 (126057776740888) box27686_16_gram1136 box27686_16_gram1137
private theorem box27686_16_gram1135_checked : box27686_16_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1134_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1135_run box27686_16_gram1135_left_eq box27686_16_gram1135_right_eq box27686_16_gram1136_checked box27686_16_gram1137_checked

private def box27686_16_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1134_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a62161a58493a2732173a65376536352973198409140843032105273217380736372847153714031327087a39143a07287a175a1a37143717031))).map Grid.toRows)
private def box27686_16_gram1138_run0 : Option (Grid 12) := box27686_16_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1138_run0_eq : (box27686_16_gram1134_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a62161a58493a2732173a65376536352973198409140843032105273217380736372847153714031327087a39143a07287a175a1a37143717031)) = box27686_16_gram1138_run0 := by decide +kernel

private def box27686_16_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1138_run0.bind (run row27686Orientation.signs 16 0x61a52173a621321061a5a2732173a621321061a5a2732173a621321061a52173))).map Grid.toRows)
private def box27686_16_gram1138_run32 : Option (Grid 12) := box27686_16_gram1138_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1138_run32_eq : (box27686_16_gram1138_run0.bind (run row27686Orientation.signs 16 0x61a52173a621321061a5a2732173a621321061a5a2732173a621321061a52173)) = box27686_16_gram1138_run32 := by decide +kernel

private theorem box27686_16_gram1138_run : box27686_16_gram1134_right.bind (run row27686Orientation.signs 48 0x61a52173a621321061a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a62161a58493a2732173a65376536352973198409140843032105273217380736372847153714031327087a39143a07287a175a1a37143717031) = box27686_16_gram1138_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a52173a621321061a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a62161a58493a2732173a65376536352973198409140843032105273217380736372847153714031327087a39143a07287a175a1a37143717031 box27686_16_gram1138_run0_eq (box27686_16_gram1138_run32_eq)

private def box27686_16_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1138_run32 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1138_left : Option (Grid 12) := box27686_16_gram1138_leftRows.map Grid.ofRows
private theorem box27686_16_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1138_run32 0 0 1 10 (126057776740888) false = box27686_16_gram1138_left := by decide +kernel

private def box27686_16_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1138_run32 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1138_right : Option (Grid 12) := box27686_16_gram1138_rightRows.map Grid.ofRows
private theorem box27686_16_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1138_run32 0 0 1 10 (126057776740888) true = box27686_16_gram1138_right := by decide +kernel

private def box27686_16_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1138_left.bind (run row27686Orientation.signs 20 0x86b996b898b696718621984084a7617587a382a380a3a27382738173a07387a175a1a471a3717621))).map Grid.toRows)
private def box27686_16_gram1139_run0 : Option (Grid 12) := box27686_16_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1139_run0_eq : (box27686_16_gram1138_left.bind (run row27686Orientation.signs 20 0x86b996b898b696718621984084a7617587a382a380a3a27382738173a07387a175a1a471a3717621)) = box27686_16_gram1139_run0 := by decide +kernel

private theorem box27686_16_gram1139_run : box27686_16_gram1138_left.bind (run row27686Orientation.signs 20 0x86b996b898b696718621984084a7617587a382a380a3a27382738173a07387a175a1a471a3717621) = box27686_16_gram1139_run0 :=
  box27686_16_gram1139_run0_eq

def box27686_16_gram1139 : Tree 12 := .close 20 0x86b996b898b696718621984084a7617587a382a380a3a27382738173a07387a175a1a471a3717621
private theorem box27686_16_gram1139_checked : box27686_16_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1138_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1139_run (by decide +kernel)

private def box27686_16_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1138_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596719731862176219840914086b998b661a582a3849382738173217380739143904382a196718671537170514031a62176219840321084a743a7617587a380a3a2732173a0738073507387a175a1a471a37176213210))).map Grid.toRows)
private def box27686_16_gram1140_run0 : Option (Grid 12) := box27686_16_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1140_run0_eq : (box27686_16_gram1138_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596719731862176219840914086b998b661a582a3849382738173217380739143904382a196718671537170514031a62176219840321084a743a7617587a380a3a2732173a0738073507387a175a1a471a37176213210)) = box27686_16_gram1140_run0 := by decide +kernel

private def box27686_16_gram1140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1140_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6637596719731862176219840914086b998b661a582a38493))).map Grid.toRows)
private def box27686_16_gram1140_run32 : Option (Grid 12) := box27686_16_gram1140_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1140_run32_eq : (box27686_16_gram1140_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6637596719731862176219840914086b998b661a582a38493)) = box27686_16_gram1140_run32 := by decide +kernel

private theorem box27686_16_gram1140_run : box27686_16_gram1138_right.bind (run row27686Orientation.signs 48 0x63b996b8b39898b6637596719731862176219840914086b998b661a582a3849382738173217380739143904382a196718671537170514031a62176219840321084a743a7617587a380a3a2732173a0738073507387a175a1a471a37176213210) = box27686_16_gram1140_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b6637596719731862176219840914086b998b661a582a3849382738173217380739143904382a196718671537170514031a62176219840321084a743a7617587a380a3a2732173a0738073507387a175a1a471a37176213210 box27686_16_gram1140_run0_eq (box27686_16_gram1140_run32_eq)

def box27686_16_gram1140 : Tree 12 := .close 48 0x63b996b8b39898b6637596719731862176219840914086b998b661a582a3849382738173217380739143904382a196718671537170514031a62176219840321084a743a7617587a380a3a2732173a0738073507387a175a1a471a37176213210
private theorem box27686_16_gram1140_checked : box27686_16_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1138_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1140_run (by decide +kernel)

def box27686_16_gram1138 : Tree 12 := .split 48 0x61a52173a621321061a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a62161a58493a2732173a65376536352973198409140843032105273217380736372847153714031327087a39143a07287a175a1a37143717031 1 10 (126057776740888) box27686_16_gram1139 box27686_16_gram1140
private theorem box27686_16_gram1138_checked : box27686_16_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1134_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1138_run box27686_16_gram1138_left_eq box27686_16_gram1138_right_eq box27686_16_gram1139_checked box27686_16_gram1140_checked

def box27686_16_gram1134 : Tree 12 := .split 0 0x0 1 7 (-56861732013596) box27686_16_gram1135 box27686_16_gram1138
private theorem box27686_16_gram1134_checked : box27686_16_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1133_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1134_run box27686_16_gram1134_left_eq box27686_16_gram1134_right_eq box27686_16_gram1135_checked box27686_16_gram1138_checked

private theorem box27686_16_gram1141_run : box27686_16_gram1133_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1133_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1133_right

private def box27686_16_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1133_right 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1141_left : Option (Grid 12) := box27686_16_gram1141_leftRows.map Grid.ofRows
private theorem box27686_16_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1133_right 0 0 1 7 (-56861732013596) false = box27686_16_gram1141_left := by decide +kernel

private def box27686_16_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1133_right 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1141_right : Option (Grid 12) := box27686_16_gram1141_rightRows.map Grid.ofRows
private theorem box27686_16_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1133_right 0 0 1 7 (-56861732013596) true = box27686_16_gram1141_right := by decide +kernel

private def box27686_16_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1141_left.bind (run row27686Orientation.signs 17 0x6372914084932173765363729871537197314031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_16_gram1142_run0 : Option (Grid 12) := box27686_16_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1142_run0_eq : (box27686_16_gram1141_left.bind (run row27686Orientation.signs 17 0x6372914084932173765363729871537197314031327087a3914375a1a37143717031)) = box27686_16_gram1142_run0 := by decide +kernel

private theorem box27686_16_gram1142_run : box27686_16_gram1141_left.bind (run row27686Orientation.signs 17 0x6372914084932173765363729871537197314031327087a3914375a1a37143717031) = box27686_16_gram1142_run0 :=
  box27686_16_gram1142_run0_eq

private def box27686_16_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1142_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1142_left : Option (Grid 12) := box27686_16_gram1142_leftRows.map Grid.ofRows
private theorem box27686_16_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1142_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1142_left := by decide +kernel

private def box27686_16_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1142_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1142_right : Option (Grid 12) := box27686_16_gram1142_rightRows.map Grid.ofRows
private theorem box27686_16_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1142_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1142_right := by decide +kernel

private def box27686_16_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1142_left.bind (run row27686Orientation.signs 32 0x409898b696a58073956287a1809196719571847197319031a6218621984096b861a5917492a381939783827391738073769287a184a1a621862192a0a94096b861a59174819397838273a653635287a1a05187415031862161a598a384938193a983827352735073a6539843635284715371a940984084a787a3a983a2735273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1143_run0 : Option (Grid 12) := box27686_16_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1143_run0_eq : (box27686_16_gram1142_left.bind (run row27686Orientation.signs 32 0x409898b696a58073956287a1809196719571847197319031a6218621984096b861a5917492a381939783827391738073769287a184a1a621862192a0a94096b861a59174819397838273a653635287a1a05187415031862161a598a384938193a983827352735073a6539843635284715371a940984084a787a3a983a2735273a073807387a175a1a471a371)) = box27686_16_gram1143_run0 := by decide +kernel

private def box27686_16_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1143_run0.bind (run row27686Orientation.signs 32 0x409898b696a58073956287a1809196719571847197319031a6218621984096b861a5917492a381939783827391738073769287a184a1a621862192a0a94096b861a59174819397838273a653))).map Grid.toRows)
private def box27686_16_gram1143_run32 : Option (Grid 12) := box27686_16_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1143_run32_eq : (box27686_16_gram1143_run0.bind (run row27686Orientation.signs 32 0x409898b696a58073956287a1809196719571847197319031a6218621984096b861a5917492a381939783827391738073769287a184a1a621862192a0a94096b861a59174819397838273a653)) = box27686_16_gram1143_run32 := by decide +kernel

private def box27686_16_gram1143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1143_run32.bind (run row27686Orientation.signs 6 0x409898b696a58073956287a1))).map Grid.toRows)
private def box27686_16_gram1143_run64 : Option (Grid 12) := box27686_16_gram1143_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1143_run64_eq : (box27686_16_gram1143_run32.bind (run row27686Orientation.signs 6 0x409898b696a58073956287a1)) = box27686_16_gram1143_run64 := by decide +kernel

private theorem box27686_16_gram1143_run : box27686_16_gram1142_left.bind (run row27686Orientation.signs 70 0x409898b696a58073956287a1809196719571847197319031a6218621984096b861a5917492a381939783827391738073769287a184a1a621862192a0a94096b861a59174819397838273a653635287a1a05187415031862161a598a384938193a983827352735073a6539843635284715371a940984084a787a3a983a2735273a073807387a175a1a471a371) = box27686_16_gram1143_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x409898b696a58073956287a1809196719571847197319031a6218621984096b861a5917492a381939783827391738073769287a184a1a621862192a0a94096b861a59174819397838273a653635287a1a05187415031862161a598a384938193a983827352735073a6539843635284715371a940984084a787a3a983a2735273a073807387a175a1a471a371 box27686_16_gram1143_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x409898b696a58073956287a1809196719571847197319031a6218621984096b861a5917492a381939783827391738073769287a184a1a621862192a0a94096b861a59174819397838273a653 box27686_16_gram1143_run32_eq (box27686_16_gram1143_run64_eq))

def box27686_16_gram1143 : Tree 12 := .close 70 0x409898b696a58073956287a1809196719571847197319031a6218621984096b861a5917492a381939783827391738073769287a184a1a621862192a0a94096b861a59174819397838273a653635287a1a05187415031862161a598a384938193a983827352735073a6539843635284715371a940984084a787a3a983a2735273a073807387a175a1a471a371
private theorem box27686_16_gram1143_checked : box27686_16_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1142_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1143_run (by decide +kernel)

private def box27686_16_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1142_right.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b861a5819376929671a6218621984061a5827384718741a62161a592a38193a62192a0a940984061a5a0515031a62161a58493a983978380735073a6537653635284715371984084a787a3a2735273807387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1144_run0 : Option (Grid 12) := box27686_16_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1144_run0_eq : (box27686_16_gram1142_right.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b861a5819376929671a6218621984061a5827384718741a62161a592a38193a62192a0a940984061a5a0515031a62161a58493a983978380735073a6537653635284715371984084a787a3a2735273807387a175a1a471a371)) = box27686_16_gram1144_run0 := by decide +kernel

private def box27686_16_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1144_run0.bind (run row27686Orientation.signs 19 0x409898b696718621762186b996b861a5819376929671a6218621984061a5827384718741a621))).map Grid.toRows)
private def box27686_16_gram1144_run32 : Option (Grid 12) := box27686_16_gram1144_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1144_run32_eq : (box27686_16_gram1144_run0.bind (run row27686Orientation.signs 19 0x409898b696718621762186b996b861a5819376929671a6218621984061a5827384718741a621)) = box27686_16_gram1144_run32 := by decide +kernel

private theorem box27686_16_gram1144_run : box27686_16_gram1142_right.bind (run row27686Orientation.signs 51 0x409898b696718621762186b996b861a5819376929671a6218621984061a5827384718741a62161a592a38193a62192a0a940984061a5a0515031a62161a58493a983978380735073a6537653635284715371984084a787a3a2735273807387a175a1a471a371) = box27686_16_gram1144_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409898b696718621762186b996b861a5819376929671a6218621984061a5827384718741a62161a592a38193a62192a0a940984061a5a0515031a62161a58493a983978380735073a6537653635284715371984084a787a3a2735273807387a175a1a471a371 box27686_16_gram1144_run0_eq (box27686_16_gram1144_run32_eq)

def box27686_16_gram1144 : Tree 12 := .close 51 0x409898b696718621762186b996b861a5819376929671a6218621984061a5827384718741a62161a592a38193a62192a0a940984061a5a0515031a62161a58493a983978380735073a6537653635284715371984084a787a3a2735273807387a175a1a471a371
private theorem box27686_16_gram1144_checked : box27686_16_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1142_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1144_run (by decide +kernel)

def box27686_16_gram1142 : Tree 12 := .split 17 0x6372914084932173765363729871537197314031327087a3914375a1a37143717031 1 10 (126057776740888) box27686_16_gram1143 box27686_16_gram1144
private theorem box27686_16_gram1142_checked : box27686_16_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1141_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1142_run box27686_16_gram1142_left_eq box27686_16_gram1142_right_eq box27686_16_gram1143_checked box27686_16_gram1144_checked

private def box27686_16_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1141_right.bind (run row27686Orientation.signs 13 0x21736372537197314031327087a39143a07275a1a37143717031))).map Grid.toRows)
private def box27686_16_gram1145_run0 : Option (Grid 12) := box27686_16_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1145_run0_eq : (box27686_16_gram1141_right.bind (run row27686Orientation.signs 13 0x21736372537197314031327087a39143a07275a1a37143717031)) = box27686_16_gram1145_run0 := by decide +kernel

private theorem box27686_16_gram1145_run : box27686_16_gram1141_right.bind (run row27686Orientation.signs 13 0x21736372537197314031327087a39143a07275a1a37143717031) = box27686_16_gram1145_run0 :=
  box27686_16_gram1145_run0_eq

private def box27686_16_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1145_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1145_left : Option (Grid 12) := box27686_16_gram1145_leftRows.map Grid.ofRows
private theorem box27686_16_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1145_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1145_left := by decide +kernel

private def box27686_16_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1145_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1145_right : Option (Grid 12) := box27686_16_gram1145_rightRows.map Grid.ofRows
private theorem box27686_16_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1145_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1145_right := by decide +kernel

private def box27686_16_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1145_left.bind (run row27686Orientation.signs 32 0x409898b6807396718621762186b996b861a598a38193827321739671a62186213270a940984061a5a273827381732173a07387a18471a05170515031a621327061a58493a983978381738073a6537653635253717051984084a787a3a27352738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1146_run0 : Option (Grid 12) := box27686_16_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1146_run0_eq : (box27686_16_gram1145_left.bind (run row27686Orientation.signs 32 0x409898b6807396718621762186b996b861a598a38193827321739671a62186213270a940984061a5a273827381732173a07387a18471a05170515031a621327061a58493a983978381738073a6537653635253717051984084a787a3a27352738073507387a175a1a471a371)) = box27686_16_gram1146_run0 := by decide +kernel

private def box27686_16_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1146_run0.bind (run row27686Orientation.signs 22 0x409898b6807396718621762186b996b861a598a38193827321739671a62186213270a940984061a5a2738273))).map Grid.toRows)
private def box27686_16_gram1146_run32 : Option (Grid 12) := box27686_16_gram1146_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1146_run32_eq : (box27686_16_gram1146_run0.bind (run row27686Orientation.signs 22 0x409898b6807396718621762186b996b861a598a38193827321739671a62186213270a940984061a5a2738273)) = box27686_16_gram1146_run32 := by decide +kernel

private theorem box27686_16_gram1146_run : box27686_16_gram1145_left.bind (run row27686Orientation.signs 54 0x409898b6807396718621762186b996b861a598a38193827321739671a62186213270a940984061a5a273827381732173a07387a18471a05170515031a621327061a58493a983978381738073a6537653635253717051984084a787a3a27352738073507387a175a1a471a371) = box27686_16_gram1146_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409898b6807396718621762186b996b861a598a38193827321739671a62186213270a940984061a5a273827381732173a07387a18471a05170515031a621327061a58493a983978381738073a6537653635253717051984084a787a3a27352738073507387a175a1a471a371 box27686_16_gram1146_run0_eq (box27686_16_gram1146_run32_eq)

def box27686_16_gram1146 : Tree 12 := .close 54 0x409898b6807396718621762186b996b861a598a38193827321739671a62186213270a940984061a5a273827381732173a07387a18471a05170515031a621327061a58493a983978381738073a6537653635253717051984084a787a3a27352738073507387a175a1a471a371
private theorem box27686_16_gram1146_checked : box27686_16_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1145_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1146_run (by decide +kernel)

private def box27686_16_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1145_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b8617582a3a2738173217382a196718621762184a03270984084a761a582732173807387a1a051705197315031a6213270914061a584938173a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_16_gram1147_run0 : Option (Grid 12) := box27686_16_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1147_run0_eq : (box27686_16_gram1145_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b8617582a3a2738173217382a196718621762184a03270984084a761a582732173807387a1a051705197315031a6213270914061a584938173a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a182a1a471a371)) = box27686_16_gram1147_run0 := by decide +kernel

private def box27686_16_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1147_run0.bind (run row27686Orientation.signs 26 0x86b996b898b6967186217621984086b996b8617582a3a2738173217382a196718621762184a03270984084a761a5827321738073))).map Grid.toRows)
private def box27686_16_gram1147_run32 : Option (Grid 12) := box27686_16_gram1147_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1147_run32_eq : (box27686_16_gram1147_run0.bind (run row27686Orientation.signs 26 0x86b996b898b6967186217621984086b996b8617582a3a2738173217382a196718621762184a03270984084a761a5827321738073)) = box27686_16_gram1147_run32 := by decide +kernel

private theorem box27686_16_gram1147_run : box27686_16_gram1145_right.bind (run row27686Orientation.signs 58 0x86b996b898b6967186217621984086b996b8617582a3a2738173217382a196718621762184a03270984084a761a582732173807387a1a051705197315031a6213270914061a584938173a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a182a1a471a371) = box27686_16_gram1147_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x86b996b898b6967186217621984086b996b8617582a3a2738173217382a196718621762184a03270984084a761a582732173807387a1a051705197315031a6213270914061a584938173a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a182a1a471a371 box27686_16_gram1147_run0_eq (box27686_16_gram1147_run32_eq)

def box27686_16_gram1147 : Tree 12 := .close 58 0x86b996b898b6967186217621984086b996b8617582a3a2738173217382a196718621762184a03270984084a761a582732173807387a1a051705197315031a6213270914061a584938173a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a182a1a471a371
private theorem box27686_16_gram1147_checked : box27686_16_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1145_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1147_run (by decide +kernel)

def box27686_16_gram1145 : Tree 12 := .split 13 0x21736372537197314031327087a39143a07275a1a37143717031 1 10 (126057776740888) box27686_16_gram1146 box27686_16_gram1147
private theorem box27686_16_gram1145_checked : box27686_16_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1141_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1145_run box27686_16_gram1145_left_eq box27686_16_gram1145_right_eq box27686_16_gram1146_checked box27686_16_gram1147_checked

def box27686_16_gram1141 : Tree 12 := .split 0 0x0 1 7 (-56861732013596) box27686_16_gram1142 box27686_16_gram1145
private theorem box27686_16_gram1141_checked : box27686_16_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1133_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1141_run box27686_16_gram1141_left_eq box27686_16_gram1141_right_eq box27686_16_gram1142_checked box27686_16_gram1145_checked

def box27686_16_gram1133 : Tree 12 := .split 3 0x43a7a471a371 3 7 (51741067376034) box27686_16_gram1134 box27686_16_gram1141
theorem box27686_16_gram1133_checked : box27686_16_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1132_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1133_run box27686_16_gram1133_left_eq box27686_16_gram1133_right_eq box27686_16_gram1134_checked box27686_16_gram1141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
