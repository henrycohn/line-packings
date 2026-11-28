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
private def box27686_17_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1009_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_17_gram1010_run0 : Option (Grid 12) := box27686_17_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1010_run0_eq : (box27686_17_gram1009_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_17_gram1010_run0 := by decide +kernel

private theorem box27686_17_gram1010_run : box27686_17_gram1009_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_17_gram1010_run0 :=
  box27686_17_gram1010_run0_eq

private def box27686_17_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1010_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram1010_left : Option (Grid 12) := box27686_17_gram1010_leftRows.map Grid.ofRows
private theorem box27686_17_gram1010_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1010_run0 0 0 3 7 (28264891903790) false = box27686_17_gram1010_left := by decide +kernel

private def box27686_17_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1010_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram1010_right : Option (Grid 12) := box27686_17_gram1010_rightRows.map Grid.ofRows
private theorem box27686_17_gram1010_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1010_run0 0 0 3 7 (28264891903790) true = box27686_17_gram1010_right := by decide +kernel

private theorem box27686_17_gram1011_run : box27686_17_gram1010_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1010_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1010_left

private def box27686_17_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1010_left 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1011_left : Option (Grid 12) := box27686_17_gram1011_leftRows.map Grid.ofRows
private theorem box27686_17_gram1011_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1010_left 0 0 1 7 (-80379861973071) false = box27686_17_gram1011_left := by decide +kernel

private def box27686_17_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1010_left 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1011_right : Option (Grid 12) := box27686_17_gram1011_rightRows.map Grid.ofRows
private theorem box27686_17_gram1011_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1010_left 0 0 1 7 (-80379861973071) true = box27686_17_gram1011_right := by decide +kernel

private def box27686_17_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1011_left.bind (run row27686Orientation.signs 24 0xb783874181738741817384718741b398849398739871a940974087a3a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1012_run0 : Option (Grid 12) := box27686_17_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1012_run0_eq : (box27686_17_gram1011_left.bind (run row27686Orientation.signs 24 0xb783874181738741817384718741b398849398739871a940974087a3a073a3419731403132709143a471a37143717031)) = box27686_17_gram1012_run0 := by decide +kernel

private theorem box27686_17_gram1012_run : box27686_17_gram1011_left.bind (run row27686Orientation.signs 24 0xb783874181738741817384718741b398849398739871a940974087a3a073a3419731403132709143a471a37143717031) = box27686_17_gram1012_run0 :=
  box27686_17_gram1012_run0_eq

private def box27686_17_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1012_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1012_left : Option (Grid 12) := box27686_17_gram1012_leftRows.map Grid.ofRows
private theorem box27686_17_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1012_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1012_left := by decide +kernel

private def box27686_17_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1012_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1012_right : Option (Grid 12) := box27686_17_gram1012_rightRows.map Grid.ofRows
private theorem box27686_17_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1012_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1012_right := by decide +kernel

private def box27686_17_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1012_left.bind (run row27686Orientation.signs 8 0x40a880a4a094a983807387a1a471a371))).map Grid.toRows)
private def box27686_17_gram1013_run0 : Option (Grid 12) := box27686_17_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1013_run0_eq : (box27686_17_gram1012_left.bind (run row27686Orientation.signs 8 0x40a880a4a094a983807387a1a471a371)) = box27686_17_gram1013_run0 := by decide +kernel

private theorem box27686_17_gram1013_run : box27686_17_gram1012_left.bind (run row27686Orientation.signs 8 0x40a880a4a094a983807387a1a471a371) = box27686_17_gram1013_run0 :=
  box27686_17_gram1013_run0_eq

def box27686_17_gram1013 : Tree 12 := .close 8 0x40a880a4a094a983807387a1a471a371
private theorem box27686_17_gram1013_checked : box27686_17_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1012_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1013_run (by decide +kernel)

private def box27686_17_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1012_right.bind (run row27686Orientation.signs 25 0x735252b6b2a3b573a273a341a490b398b79498a390a3a9839783987352735371a341a94087a390a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_17_gram1014_run0 : Option (Grid 12) := box27686_17_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1014_run0_eq : (box27686_17_gram1012_right.bind (run row27686Orientation.signs 25 0x735252b6b2a3b573a273a341a490b398b79498a390a3a9839783987352735371a341a94087a390a3a983a07375a1a471a341)) = box27686_17_gram1014_run0 := by decide +kernel

private theorem box27686_17_gram1014_run : box27686_17_gram1012_right.bind (run row27686Orientation.signs 25 0x735252b6b2a3b573a273a341a490b398b79498a390a3a9839783987352735371a341a94087a390a3a983a07375a1a471a341) = box27686_17_gram1014_run0 :=
  box27686_17_gram1014_run0_eq

def box27686_17_gram1014 : Tree 12 := .close 25 0x735252b6b2a3b573a273a341a490b398b79498a390a3a9839783987352735371a341a94087a390a3a983a07375a1a471a341
private theorem box27686_17_gram1014_checked : box27686_17_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1012_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1014_run (by decide +kernel)

def box27686_17_gram1012 : Tree 12 := .split 24 0xb783874181738741817384718741b398849398739871a940974087a3a073a3419731403132709143a471a37143717031 1 10 (126464569001375) box27686_17_gram1013 box27686_17_gram1014
private theorem box27686_17_gram1012_checked : box27686_17_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1011_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1012_run box27686_17_gram1012_left_eq box27686_17_gram1012_right_eq box27686_17_gram1013_checked box27686_17_gram1014_checked

private def box27686_17_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1011_right.bind (run row27686Orientation.signs 15 0x849321736372987197314031327087a39143a471a3716371537143717031))).map Grid.toRows)
private def box27686_17_gram1015_run0 : Option (Grid 12) := box27686_17_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1015_run0_eq : (box27686_17_gram1011_right.bind (run row27686Orientation.signs 15 0x849321736372987197314031327087a39143a471a3716371537143717031)) = box27686_17_gram1015_run0 := by decide +kernel

private theorem box27686_17_gram1015_run : box27686_17_gram1011_right.bind (run row27686Orientation.signs 15 0x849321736372987197314031327087a39143a471a3716371537143717031) = box27686_17_gram1015_run0 :=
  box27686_17_gram1015_run0_eq

private def box27686_17_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1015_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1015_left : Option (Grid 12) := box27686_17_gram1015_leftRows.map Grid.ofRows
private theorem box27686_17_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1015_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1015_left := by decide +kernel

private def box27686_17_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1015_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1015_right : Option (Grid 12) := box27686_17_gram1015_rightRows.map Grid.ofRows
private theorem box27686_17_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1015_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1015_right := by decide +kernel

private def box27686_17_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1015_left.bind (run row27686Orientation.signs 32 0x8261619086b961a960a996b861a598a396a390a38173a07363526052a0919671705187415031a62186213270a94063b8b39861a5917498a390a38493a9839783827352738173a073a653765398436352847153717051a940984084a7a67587a380a3a2735273a073507387a175a1a471a371a341))).map Grid.toRows)
private def box27686_17_gram1016_run0 : Option (Grid 12) := box27686_17_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1016_run0_eq : (box27686_17_gram1015_left.bind (run row27686Orientation.signs 32 0x8261619086b961a960a996b861a598a396a390a38173a07363526052a0919671705187415031a62186213270a94063b8b39861a5917498a390a38493a9839783827352738173a073a653765398436352847153717051a940984084a7a67587a380a3a2735273a073507387a175a1a471a371a341)) = box27686_17_gram1016_run0 := by decide +kernel

private def box27686_17_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1016_run0.bind (run row27686Orientation.signs 26 0x8261619086b961a960a996b861a598a396a390a38173a07363526052a0919671705187415031a62186213270a94063b8b39861a5))).map Grid.toRows)
private def box27686_17_gram1016_run32 : Option (Grid 12) := box27686_17_gram1016_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1016_run32_eq : (box27686_17_gram1016_run0.bind (run row27686Orientation.signs 26 0x8261619086b961a960a996b861a598a396a390a38173a07363526052a0919671705187415031a62186213270a94063b8b39861a5)) = box27686_17_gram1016_run32 := by decide +kernel

private theorem box27686_17_gram1016_run : box27686_17_gram1015_left.bind (run row27686Orientation.signs 58 0x8261619086b961a960a996b861a598a396a390a38173a07363526052a0919671705187415031a62186213270a94063b8b39861a5917498a390a38493a9839783827352738173a073a653765398436352847153717051a940984084a7a67587a380a3a2735273a073507387a175a1a471a371a341) = box27686_17_gram1016_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8261619086b961a960a996b861a598a396a390a38173a07363526052a0919671705187415031a62186213270a94063b8b39861a5917498a390a38493a9839783827352738173a073a653765398436352847153717051a940984084a7a67587a380a3a2735273a073507387a175a1a471a371a341 box27686_17_gram1016_run0_eq (box27686_17_gram1016_run32_eq)

def box27686_17_gram1016 : Tree 12 := .close 58 0x8261619086b961a960a996b861a598a396a390a38173a07363526052a0919671705187415031a62186213270a94063b8b39861a5917498a390a38493a9839783827352738173a073a653765398436352847153717051a940984084a7a67587a380a3a2735273a073507387a175a1a471a371a341
private theorem box27686_17_gram1016_checked : box27686_17_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1015_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1016_run (by decide +kernel)

private def box27686_17_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1015_right.bind (run row27686Orientation.signs 32 0x719696a561a5a9659754a693975376929562967196b861a592a3a6218621a9409840954061a590a39783827381738073769263528471a051974187415031a621a9409840914061a587a392a382a390a38493a9839783a273827352738173a0735073a6536352847154715371a341a940984084a7a67587a35273a073807387a175a1a471a341))).map Grid.toRows)
private def box27686_17_gram1017_run0 : Option (Grid 12) := box27686_17_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1017_run0_eq : (box27686_17_gram1015_right.bind (run row27686Orientation.signs 32 0x719696a561a5a9659754a693975376929562967196b861a592a3a6218621a9409840954061a590a39783827381738073769263528471a051974187415031a621a9409840914061a587a392a382a390a38493a9839783a273827352738173a0735073a6536352847154715371a341a940984084a7a67587a35273a073807387a175a1a471a341)) = box27686_17_gram1017_run0 := by decide +kernel

private def box27686_17_gram1017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1017_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a9659754a693975376929562967196b861a592a3a6218621a9409840954061a590a39783827381738073769263528471a051974187415031a621a94098409140))).map Grid.toRows)
private def box27686_17_gram1017_run32 : Option (Grid 12) := box27686_17_gram1017_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1017_run32_eq : (box27686_17_gram1017_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a9659754a693975376929562967196b861a592a3a6218621a9409840954061a590a39783827381738073769263528471a051974187415031a621a94098409140)) = box27686_17_gram1017_run32 := by decide +kernel

private def box27686_17_gram1017_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1017_run32.bind (run row27686Orientation.signs 3 0x719696a561a5))).map Grid.toRows)
private def box27686_17_gram1017_run64 : Option (Grid 12) := box27686_17_gram1017_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1017_run64_eq : (box27686_17_gram1017_run32.bind (run row27686Orientation.signs 3 0x719696a561a5)) = box27686_17_gram1017_run64 := by decide +kernel

private theorem box27686_17_gram1017_run : box27686_17_gram1015_right.bind (run row27686Orientation.signs 67 0x719696a561a5a9659754a693975376929562967196b861a592a3a6218621a9409840954061a590a39783827381738073769263528471a051974187415031a621a9409840914061a587a392a382a390a38493a9839783a273827352738173a0735073a6536352847154715371a341a940984084a7a67587a35273a073807387a175a1a471a341) = box27686_17_gram1017_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x719696a561a5a9659754a693975376929562967196b861a592a3a6218621a9409840954061a590a39783827381738073769263528471a051974187415031a621a9409840914061a587a392a382a390a38493a9839783a273827352738173a0735073a6536352847154715371a341a940984084a7a67587a35273a073807387a175a1a471a341 box27686_17_gram1017_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x719696a561a5a9659754a693975376929562967196b861a592a3a6218621a9409840954061a590a39783827381738073769263528471a051974187415031a621a94098409140 box27686_17_gram1017_run32_eq (box27686_17_gram1017_run64_eq))

def box27686_17_gram1017 : Tree 12 := .close 67 0x719696a561a5a9659754a693975376929562967196b861a592a3a6218621a9409840954061a590a39783827381738073769263528471a051974187415031a621a9409840914061a587a392a382a390a38493a9839783a273827352738173a0735073a6536352847154715371a341a940984084a7a67587a35273a073807387a175a1a471a341
private theorem box27686_17_gram1017_checked : box27686_17_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1015_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1017_run (by decide +kernel)

def box27686_17_gram1015 : Tree 12 := .split 15 0x849321736372987197314031327087a39143a471a3716371537143717031 1 10 (126464569001375) box27686_17_gram1016 box27686_17_gram1017
private theorem box27686_17_gram1015_checked : box27686_17_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1011_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1015_run box27686_17_gram1015_left_eq box27686_17_gram1015_right_eq box27686_17_gram1016_checked box27686_17_gram1017_checked

def box27686_17_gram1011 : Tree 12 := .split 0 0x0 1 7 (-80379861973071) box27686_17_gram1012 box27686_17_gram1015
private theorem box27686_17_gram1011_checked : box27686_17_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1010_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1011_run box27686_17_gram1011_left_eq box27686_17_gram1011_right_eq box27686_17_gram1012_checked box27686_17_gram1015_checked

private theorem box27686_17_gram1018_run : box27686_17_gram1010_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1010_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1010_right

private def box27686_17_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1010_right 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1018_left : Option (Grid 12) := box27686_17_gram1018_leftRows.map Grid.ofRows
private theorem box27686_17_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1010_right 0 0 1 7 (-80379861973071) false = box27686_17_gram1018_left := by decide +kernel

private def box27686_17_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1010_right 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1018_right : Option (Grid 12) := box27686_17_gram1018_rightRows.map Grid.ofRows
private theorem box27686_17_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1010_right 0 0 1 7 (-80379861973071) true = box27686_17_gram1018_right := by decide +kernel

private def box27686_17_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1018_left.bind (run row27686Orientation.signs 20 0xb398879398739740981097a387a3a0738073a34140313270a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1019_run0 : Option (Grid 12) := box27686_17_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1019_run0_eq : (box27686_17_gram1018_left.bind (run row27686Orientation.signs 20 0xb398879398739740981097a387a3a0738073a34140313270a94087a3a0739143a471a37143717031)) = box27686_17_gram1019_run0 := by decide +kernel

private theorem box27686_17_gram1019_run : box27686_17_gram1018_left.bind (run row27686Orientation.signs 20 0xb398879398739740981097a387a3a0738073a34140313270a94087a3a0739143a471a37143717031) = box27686_17_gram1019_run0 :=
  box27686_17_gram1019_run0_eq

private def box27686_17_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1019_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1019_left : Option (Grid 12) := box27686_17_gram1019_leftRows.map Grid.ofRows
private theorem box27686_17_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1019_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1019_left := by decide +kernel

private def box27686_17_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1019_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1019_right : Option (Grid 12) := box27686_17_gram1019_rightRows.map Grid.ofRows
private theorem box27686_17_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1019_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1019_right := by decide +kernel

private def box27686_17_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1019_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_17_gram1020_run0 : Option (Grid 12) := box27686_17_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1020_run0_eq : (box27686_17_gram1019_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_17_gram1020_run0 := by decide +kernel

private theorem box27686_17_gram1020_run : box27686_17_gram1019_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_17_gram1020_run0 :=
  box27686_17_gram1020_run0_eq

def box27686_17_gram1020 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_17_gram1020_checked : box27686_17_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1019_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1020_run (by decide +kernel)

private def box27686_17_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1019_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7815371b398b198b794917498a397a3b193a98375a1a341a9409140))).map Grid.toRows)
private def box27686_17_gram1021_run0 : Option (Grid 12) := box27686_17_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1021_run0_eq : (box27686_17_gram1019_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7815371b398b198b794917498a397a3b193a98375a1a341a9409140)) = box27686_17_gram1021_run0 := by decide +kernel

private theorem box27686_17_gram1021_run : box27686_17_gram1019_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a2735273ba81b7815371b398b198b794917498a397a3b193a98375a1a341a9409140) = box27686_17_gram1021_run0 :=
  box27686_17_gram1021_run0_eq

def box27686_17_gram1021 : Tree 12 := .close 20 0x52b6b2a3b573a2735273ba81b7815371b398b198b794917498a397a3b193a98375a1a341a9409140
private theorem box27686_17_gram1021_checked : box27686_17_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1019_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1021_run (by decide +kernel)

def box27686_17_gram1019 : Tree 12 := .split 20 0xb398879398739740981097a387a3a0738073a34140313270a94087a3a0739143a471a37143717031 1 10 (126464569001375) box27686_17_gram1020 box27686_17_gram1021
private theorem box27686_17_gram1019_checked : box27686_17_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1018_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1019_run box27686_17_gram1019_left_eq box27686_17_gram1019_right_eq box27686_17_gram1020_checked box27686_17_gram1021_checked

private def box27686_17_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1018_right.bind (run row27686Orientation.signs 32 0x81738741847184a784938741984084a787938493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031))).map Grid.toRows)
private def box27686_17_gram1022_run0 : Option (Grid 12) := box27686_17_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1022_run0_eq : (box27686_17_gram1018_right.bind (run row27686Orientation.signs 32 0x81738741847184a784938741984084a787938493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031)) = box27686_17_gram1022_run0 := by decide +kernel

private def box27686_17_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1022_run0.bind (run row27686Orientation.signs 1 0x8173))).map Grid.toRows)
private def box27686_17_gram1022_run32 : Option (Grid 12) := box27686_17_gram1022_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1022_run32_eq : (box27686_17_gram1022_run0.bind (run row27686Orientation.signs 1 0x8173)) = box27686_17_gram1022_run32 := by decide +kernel

private theorem box27686_17_gram1022_run : box27686_17_gram1018_right.bind (run row27686Orientation.signs 33 0x81738741847184a784938741984084a787938493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031) = box27686_17_gram1022_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x81738741847184a784938741984084a787938493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031 box27686_17_gram1022_run0_eq (box27686_17_gram1022_run32_eq)

private def box27686_17_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1022_run32 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1022_left : Option (Grid 12) := box27686_17_gram1022_leftRows.map Grid.ofRows
private theorem box27686_17_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1022_run32 0 0 1 10 (126464569001375) false = box27686_17_gram1022_left := by decide +kernel

private def box27686_17_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1022_run32 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1022_right : Option (Grid 12) := box27686_17_gram1022_rightRows.map Grid.ofRows
private theorem box27686_17_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1022_run32 0 0 1 10 (126464569001375) true = box27686_17_gram1022_right := by decide +kernel

private def box27686_17_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1022_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273ba81b7818741b398b198b79498a3b193a341a940b39884a7917498a397a387a3a98398738173a07387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1023_run0 : Option (Grid 12) := box27686_17_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1023_run0_eq : (box27686_17_gram1022_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273ba81b7818741b398b198b79498a3b193a341a940b39884a7917498a397a387a3a98398738173a07387a175a1a471a371)) = box27686_17_gram1023_run0 := by decide +kernel

private theorem box27686_17_gram1023_run : box27686_17_gram1022_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273ba81b7818741b398b198b79498a3b193a341a940b39884a7917498a397a387a3a98398738173a07387a175a1a471a371) = box27686_17_gram1023_run0 :=
  box27686_17_gram1023_run0_eq

def box27686_17_gram1023 : Tree 12 := .close 29 0x52b6b2a3b573a2735273ba81b7818741b398b198b79498a3b193a341a940b39884a7917498a397a387a3a98398738173a07387a175a1a471a371
private theorem box27686_17_gram1023_checked : box27686_17_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1022_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1023_run (by decide +kernel)

private def box27686_17_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1022_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a598a38193956296719571a621862192a0a94098409740914096b861a590a382738173807376928471a05187415031a6218621a940984061a587a392a390a3a9839783a27382735273817380735073a6536352847153718741a341a94087a352738173a07375a1a47184718741a341))).map Grid.toRows)
private def box27686_17_gram1024_run0 : Option (Grid 12) := box27686_17_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1024_run0_eq : (box27686_17_gram1022_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a598a38193956296719571a621862192a0a94098409740914096b861a590a382738173807376928471a05187415031a6218621a940984061a587a392a390a3a9839783a27382735273817380735073a6536352847153718741a341a94087a352738173a07375a1a47184718741a341)) = box27686_17_gram1024_run0 := by decide +kernel

private def box27686_17_gram1024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1024_run0.bind (run row27686Orientation.signs 29 0x826186b996b898b696a561a598a38193956296719571a621862192a0a94098409740914096b861a590a382738173807376928471a05187415031))).map Grid.toRows)
private def box27686_17_gram1024_run32 : Option (Grid 12) := box27686_17_gram1024_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1024_run32_eq : (box27686_17_gram1024_run0.bind (run row27686Orientation.signs 29 0x826186b996b898b696a561a598a38193956296719571a621862192a0a94098409740914096b861a590a382738173807376928471a05187415031)) = box27686_17_gram1024_run32 := by decide +kernel

private theorem box27686_17_gram1024_run : box27686_17_gram1022_right.bind (run row27686Orientation.signs 61 0x826186b996b898b696a561a598a38193956296719571a621862192a0a94098409740914096b861a590a382738173807376928471a05187415031a6218621a940984061a587a392a390a3a9839783a27382735273817380735073a6536352847153718741a341a94087a352738173a07375a1a47184718741a341) = box27686_17_gram1024_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x826186b996b898b696a561a598a38193956296719571a621862192a0a94098409740914096b861a590a382738173807376928471a05187415031a6218621a940984061a587a392a390a3a9839783a27382735273817380735073a6536352847153718741a341a94087a352738173a07375a1a47184718741a341 box27686_17_gram1024_run0_eq (box27686_17_gram1024_run32_eq)

def box27686_17_gram1024 : Tree 12 := .close 61 0x826186b996b898b696a561a598a38193956296719571a621862192a0a94098409740914096b861a590a382738173807376928471a05187415031a6218621a940984061a587a392a390a3a9839783a27382735273817380735073a6536352847153718741a341a94087a352738173a07375a1a47184718741a341
private theorem box27686_17_gram1024_checked : box27686_17_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1022_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1024_run (by decide +kernel)

def box27686_17_gram1022 : Tree 12 := .split 33 0x81738741847184a784938741984084a787938493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031 1 10 (126464569001375) box27686_17_gram1023 box27686_17_gram1024
private theorem box27686_17_gram1022_checked : box27686_17_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1018_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1022_run box27686_17_gram1022_left_eq box27686_17_gram1022_right_eq box27686_17_gram1023_checked box27686_17_gram1024_checked

def box27686_17_gram1018 : Tree 12 := .split 0 0x0 1 7 (-80379861973071) box27686_17_gram1019 box27686_17_gram1022
private theorem box27686_17_gram1018_checked : box27686_17_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1010_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1018_run box27686_17_gram1018_left_eq box27686_17_gram1018_right_eq box27686_17_gram1019_checked box27686_17_gram1022_checked

def box27686_17_gram1010 : Tree 12 := .split 2 0x75a1a941 3 7 (28264891903790) box27686_17_gram1011 box27686_17_gram1018
theorem box27686_17_gram1010_checked : box27686_17_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1009_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1010_run box27686_17_gram1010_left_eq box27686_17_gram1010_right_eq box27686_17_gram1011_checked box27686_17_gram1018_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
