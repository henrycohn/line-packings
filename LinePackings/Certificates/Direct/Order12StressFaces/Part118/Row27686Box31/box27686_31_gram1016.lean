module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram1016_run : box27686_31_gram1015_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1015_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1015_left

private def box27686_31_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1015_left 0 0 1 7 (-86448839603444) false).map Grid.toRows)
private def box27686_31_gram1016_left : Option (Grid 12) := box27686_31_gram1016_leftRows.map Grid.ofRows
private theorem box27686_31_gram1016_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1015_left 0 0 1 7 (-86448839603444) false = box27686_31_gram1016_left := by decide +kernel

private def box27686_31_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1015_left 0 0 1 7 (-86448839603444) true).map Grid.toRows)
private def box27686_31_gram1016_right : Option (Grid 12) := box27686_31_gram1016_rightRows.map Grid.ofRows
private theorem box27686_31_gram1016_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1015_left 0 0 1 7 (-86448839603444) true = box27686_31_gram1016_right := by decide +kernel

private def box27686_31_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1016_left.bind (run row27686Orientation.signs 11 0x97314031327084a787a39143a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram1017_run0 : Option (Grid 12) := box27686_31_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1017_run0_eq : (box27686_31_gram1016_left.bind (run row27686Orientation.signs 11 0x97314031327084a787a39143a471a371637143717031)) = box27686_31_gram1017_run0 := by decide +kernel

private theorem box27686_31_gram1017_run : box27686_31_gram1016_left.bind (run row27686Orientation.signs 11 0x97314031327084a787a39143a471a371637143717031) = box27686_31_gram1017_run0 :=
  box27686_31_gram1017_run0_eq

private def box27686_31_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1017_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram1017_left : Option (Grid 12) := box27686_31_gram1017_leftRows.map Grid.ofRows
private theorem box27686_31_gram1017_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1017_run0 0 0 1 10 (152168384766561) false = box27686_31_gram1017_left := by decide +kernel

private def box27686_31_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1017_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram1017_right : Option (Grid 12) := box27686_31_gram1017_rightRows.map Grid.ofRows
private theorem box27686_31_gram1017_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1017_run0 0 0 1 10 (152168384766561) true = box27686_31_gram1017_right := by decide +kernel

private def box27686_31_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1017_left.bind (run row27686Orientation.signs 8 0x9840849384719840807375a1a471a341))).map Grid.toRows)
private def box27686_31_gram1018_run0 : Option (Grid 12) := box27686_31_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1018_run0_eq : (box27686_31_gram1017_left.bind (run row27686Orientation.signs 8 0x9840849384719840807375a1a471a341)) = box27686_31_gram1018_run0 := by decide +kernel

private theorem box27686_31_gram1018_run : box27686_31_gram1017_left.bind (run row27686Orientation.signs 8 0x9840849384719840807375a1a471a341) = box27686_31_gram1018_run0 :=
  box27686_31_gram1018_run0_eq

private def box27686_31_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1018_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram1018_left : Option (Grid 12) := box27686_31_gram1018_leftRows.map Grid.ofRows
private theorem box27686_31_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1018_run0 0 0 3 7 (4662040155617) false = box27686_31_gram1018_left := by decide +kernel

private def box27686_31_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1018_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram1018_right : Option (Grid 12) := box27686_31_gram1018_rightRows.map Grid.ofRows
private theorem box27686_31_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1018_run0 0 0 3 7 (4662040155617) true = box27686_31_gram1018_right := by decide +kernel

private def box27686_31_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1018_left.bind (run row27686Orientation.signs 24 0xa9409740914061a5a653765363526320a67590a3527360525371a34150313270a94075a35273a0739143537143717031))).map Grid.toRows)
private def box27686_31_gram1019_run0 : Option (Grid 12) := box27686_31_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1019_run0_eq : (box27686_31_gram1018_left.bind (run row27686Orientation.signs 24 0xa9409740914061a5a653765363526320a67590a3527360525371a34150313270a94075a35273a0739143537143717031)) = box27686_31_gram1019_run0 := by decide +kernel

private theorem box27686_31_gram1019_run : box27686_31_gram1018_left.bind (run row27686Orientation.signs 24 0xa9409740914061a5a653765363526320a67590a3527360525371a34150313270a94075a35273a0739143537143717031) = box27686_31_gram1019_run0 :=
  box27686_31_gram1019_run0_eq

private def box27686_31_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1019_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram1019_left : Option (Grid 12) := box27686_31_gram1019_leftRows.map Grid.ofRows
private theorem box27686_31_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1019_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram1019_left := by decide +kernel

private def box27686_31_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1019_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram1019_right : Option (Grid 12) := box27686_31_gram1019_rightRows.map Grid.ofRows
private theorem box27686_31_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1019_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram1019_right := by decide +kernel

private def box27686_31_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1019_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673635276325371862176216321974086b961a590a3987396738273527381732173a6537653635240313270974087a396a375a35273a65375a19671a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram1020_run0 : Option (Grid 12) := box27686_31_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1020_run0_eq : (box27686_31_gram1019_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673635276325371862176216321974086b961a590a3987396738273527381732173a6537653635240313270974087a396a375a35273a65375a19671a3716371537143717031)) = box27686_31_gram1020_run0 := by decide +kernel

private def box27686_31_gram1020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1020_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b69873967363527632))).map Grid.toRows)
private def box27686_31_gram1020_run32 : Option (Grid 12) := box27686_31_gram1020_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1020_run32_eq : (box27686_31_gram1020_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b69873967363527632)) = box27686_31_gram1020_run32 := by decide +kernel

private theorem box27686_31_gram1020_run : box27686_31_gram1019_left.bind (run row27686Orientation.signs 39 0x63b8b39898b698739673635276325371862176216321974086b961a590a3987396738273527381732173a6537653635240313270974087a396a375a35273a65375a19671a3716371537143717031) = box27686_31_gram1020_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b8b39898b698739673635276325371862176216321974086b961a590a3987396738273527381732173a6537653635240313270974087a396a375a35273a65375a19671a3716371537143717031 box27686_31_gram1020_run0_eq (box27686_31_gram1020_run32_eq)

def box27686_31_gram1020 : Tree 12 := .close 39 0x63b8b39898b698739673635276325371862176216321974086b961a590a3987396738273527381732173a6537653635240313270974087a396a375a35273a65375a19671a3716371537143717031
private theorem box27686_31_gram1020_checked : box27686_31_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1019_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1020_run (by decide +kernel)

private def box27686_31_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1019_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69652635295715371862186b961a575a392a39873967395738273527381732173a65376926352962192a03270a940974087a396a390a3a27352732173a073914375a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram1021_run0 : Option (Grid 12) := box27686_31_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1021_run0_eq : (box27686_31_gram1019_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69652635295715371862186b961a575a392a39873967395738273527381732173a65376926352962192a03270a940974087a396a390a3a27352732173a073914375a19671a471a3716371537143717031)) = box27686_31_gram1021_run0 := by decide +kernel

private def box27686_31_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1021_run0.bind (run row27686Orientation.signs 11 0x63b8b39898b69652635295715371862186b961a575a3))).map Grid.toRows)
private def box27686_31_gram1021_run32 : Option (Grid 12) := box27686_31_gram1021_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1021_run32_eq : (box27686_31_gram1021_run0.bind (run row27686Orientation.signs 11 0x63b8b39898b69652635295715371862186b961a575a3)) = box27686_31_gram1021_run32 := by decide +kernel

private theorem box27686_31_gram1021_run : box27686_31_gram1019_right.bind (run row27686Orientation.signs 43 0x63b8b39898b69652635295715371862186b961a575a392a39873967395738273527381732173a65376926352962192a03270a940974087a396a390a3a27352732173a073914375a19671a471a3716371537143717031) = box27686_31_gram1021_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b8b39898b69652635295715371862186b961a575a392a39873967395738273527381732173a65376926352962192a03270a940974087a396a390a3a27352732173a073914375a19671a471a3716371537143717031 box27686_31_gram1021_run0_eq (box27686_31_gram1021_run32_eq)

def box27686_31_gram1021 : Tree 12 := .close 43 0x63b8b39898b69652635295715371862186b961a575a392a39873967395738273527381732173a65376926352962192a03270a940974087a396a390a3a27352732173a073914375a19671a471a3716371537143717031
private theorem box27686_31_gram1021_checked : box27686_31_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1019_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1021_run (by decide +kernel)

def box27686_31_gram1019 : Tree 12 := .split 24 0xa9409740914061a5a653765363526320a67590a3527360525371a34150313270a94075a35273a0739143537143717031 1 7 (-92051113150989) box27686_31_gram1020 box27686_31_gram1021
private theorem box27686_31_gram1019_checked : box27686_31_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1018_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1019_run box27686_31_gram1019_left_eq box27686_31_gram1019_right_eq box27686_31_gram1020_checked box27686_31_gram1021_checked

private def box27686_31_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1018_right.bind (run row27686Orientation.signs 31 0x61a5a62161a5a621a940974061a590a3a6537653635291406320a675a2735273217360525371503140313270a94087a375a35273a0739143537143717031))).map Grid.toRows)
private def box27686_31_gram1022_run0 : Option (Grid 12) := box27686_31_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1022_run0_eq : (box27686_31_gram1018_right.bind (run row27686Orientation.signs 31 0x61a5a62161a5a621a940974061a590a3a6537653635291406320a675a2735273217360525371503140313270a94087a375a35273a0739143537143717031)) = box27686_31_gram1022_run0 := by decide +kernel

private theorem box27686_31_gram1022_run : box27686_31_gram1018_right.bind (run row27686Orientation.signs 31 0x61a5a62161a5a621a940974061a590a3a6537653635291406320a675a2735273217360525371503140313270a94087a375a35273a0739143537143717031) = box27686_31_gram1022_run0 :=
  box27686_31_gram1022_run0_eq

private def box27686_31_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1022_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram1022_left : Option (Grid 12) := box27686_31_gram1022_leftRows.map Grid.ofRows
private theorem box27686_31_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1022_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram1022_left := by decide +kernel

private def box27686_31_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1022_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram1022_right : Option (Grid 12) := box27686_31_gram1022_rightRows.map Grid.ofRows
private theorem box27686_31_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1022_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram1022_right := by decide +kernel

private def box27686_31_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1022_left.bind (run row27686Orientation.signs 32 0x63a996b898b698739673635286217621a940974086b961a5a67590a3987396738273527381732173a073765363525371a3414031a6213270a940974061a596a375a390a35273217375a19671a4716371537143717031a621))).map Grid.toRows)
private def box27686_31_gram1023_run0 : Option (Grid 12) := box27686_31_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1023_run0_eq : (box27686_31_gram1022_left.bind (run row27686Orientation.signs 32 0x63a996b898b698739673635286217621a940974086b961a5a67590a3987396738273527381732173a073765363525371a3414031a6213270a940974061a596a375a390a35273217375a19671a4716371537143717031a621)) = box27686_31_gram1023_run0 := by decide +kernel

private def box27686_31_gram1023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1023_run0.bind (run row27686Orientation.signs 12 0x63a996b898b698739673635286217621a940974086b961a5))).map Grid.toRows)
private def box27686_31_gram1023_run32 : Option (Grid 12) := box27686_31_gram1023_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1023_run32_eq : (box27686_31_gram1023_run0.bind (run row27686Orientation.signs 12 0x63a996b898b698739673635286217621a940974086b961a5)) = box27686_31_gram1023_run32 := by decide +kernel

private theorem box27686_31_gram1023_run : box27686_31_gram1022_left.bind (run row27686Orientation.signs 44 0x63a996b898b698739673635286217621a940974086b961a5a67590a3987396738273527381732173a073765363525371a3414031a6213270a940974061a596a375a390a35273217375a19671a4716371537143717031a621) = box27686_31_gram1023_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63a996b898b698739673635286217621a940974086b961a5a67590a3987396738273527381732173a073765363525371a3414031a6213270a940974061a596a375a390a35273217375a19671a4716371537143717031a621 box27686_31_gram1023_run0_eq (box27686_31_gram1023_run32_eq)

def box27686_31_gram1023 : Tree 12 := .close 44 0x63a996b898b698739673635286217621a940974086b961a5a67590a3987396738273527381732173a073765363525371a3414031a6213270a940974061a596a375a390a35273217375a19671a4716371537143717031a621
private theorem box27686_31_gram1023_checked : box27686_31_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1022_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1023_run (by decide +kernel)

private def box27686_31_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1022_right.bind (run row27686Orientation.signs 32 0x96b898b698739652957186219740914086b961a592a398739673a2738273527381732173a653769263524031962192a03270a940974087a396a390a35273a073914375a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram1024_run0 : Option (Grid 12) := box27686_31_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1024_run0_eq : (box27686_31_gram1022_right.bind (run row27686Orientation.signs 32 0x96b898b698739652957186219740914086b961a592a398739673a2738273527381732173a653769263524031962192a03270a940974087a396a390a35273a073914375a19671a471a3716371537143717031)) = box27686_31_gram1024_run0 := by decide +kernel

private def box27686_31_gram1024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1024_run0.bind (run row27686Orientation.signs 9 0x96b898b698739652957186219740914086b9))).map Grid.toRows)
private def box27686_31_gram1024_run32 : Option (Grid 12) := box27686_31_gram1024_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1024_run32_eq : (box27686_31_gram1024_run0.bind (run row27686Orientation.signs 9 0x96b898b698739652957186219740914086b9)) = box27686_31_gram1024_run32 := by decide +kernel

private theorem box27686_31_gram1024_run : box27686_31_gram1022_right.bind (run row27686Orientation.signs 41 0x96b898b698739652957186219740914086b961a592a398739673a2738273527381732173a653769263524031962192a03270a940974087a396a390a35273a073914375a19671a471a3716371537143717031) = box27686_31_gram1024_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b698739652957186219740914086b961a592a398739673a2738273527381732173a653769263524031962192a03270a940974087a396a390a35273a073914375a19671a471a3716371537143717031 box27686_31_gram1024_run0_eq (box27686_31_gram1024_run32_eq)

def box27686_31_gram1024 : Tree 12 := .close 41 0x96b898b698739652957186219740914086b961a592a398739673a2738273527381732173a653769263524031962192a03270a940974087a396a390a35273a073914375a19671a471a3716371537143717031
private theorem box27686_31_gram1024_checked : box27686_31_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1022_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1024_run (by decide +kernel)

def box27686_31_gram1022 : Tree 12 := .split 31 0x61a5a62161a5a621a940974061a590a3a6537653635291406320a675a2735273217360525371503140313270a94087a375a35273a0739143537143717031 1 7 (-92051113150989) box27686_31_gram1023 box27686_31_gram1024
private theorem box27686_31_gram1022_checked : box27686_31_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1018_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1022_run box27686_31_gram1022_left_eq box27686_31_gram1022_right_eq box27686_31_gram1023_checked box27686_31_gram1024_checked

def box27686_31_gram1018 : Tree 12 := .split 8 0x9840849384719840807375a1a471a341 3 7 (4662040155617) box27686_31_gram1019 box27686_31_gram1022
private theorem box27686_31_gram1018_checked : box27686_31_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1017_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1018_run box27686_31_gram1018_left_eq box27686_31_gram1018_right_eq box27686_31_gram1019_checked box27686_31_gram1022_checked

private def box27686_31_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1017_right.bind (run row27686Orientation.signs 32 0x96a3635232a092a3a273527332a097a375a3a273a653635254715371503196a092a032a0a9409840a67575a390a380a3a2735273605284715371a031503132a0a94087a375a381a390a3a2735273a07363725371a341a03132a0a94075a3a273a07375a1a471a341a031))).map Grid.toRows)
private def box27686_31_gram1025_run0 : Option (Grid 12) := box27686_31_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1025_run0_eq : (box27686_31_gram1017_right.bind (run row27686Orientation.signs 32 0x96a3635232a092a3a273527332a097a375a3a273a653635254715371503196a092a032a0a9409840a67575a390a380a3a2735273605284715371a031503132a0a94087a375a381a390a3a2735273a07363725371a341a03132a0a94075a3a273a07375a1a471a341a031)) = box27686_31_gram1025_run0 := by decide +kernel

private def box27686_31_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1025_run0.bind (run row27686Orientation.signs 21 0x96a3635232a092a3a273527332a097a375a3a273a653635254715371503196a092a032a0a9409840a675))).map Grid.toRows)
private def box27686_31_gram1025_run32 : Option (Grid 12) := box27686_31_gram1025_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1025_run32_eq : (box27686_31_gram1025_run0.bind (run row27686Orientation.signs 21 0x96a3635232a092a3a273527332a097a375a3a273a653635254715371503196a092a032a0a9409840a675)) = box27686_31_gram1025_run32 := by decide +kernel

private theorem box27686_31_gram1025_run : box27686_31_gram1017_right.bind (run row27686Orientation.signs 53 0x96a3635232a092a3a273527332a097a375a3a273a653635254715371503196a092a032a0a9409840a67575a390a380a3a2735273605284715371a031503132a0a94087a375a381a390a3a2735273a07363725371a341a03132a0a94075a3a273a07375a1a471a341a031) = box27686_31_gram1025_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x96a3635232a092a3a273527332a097a375a3a273a653635254715371503196a092a032a0a9409840a67575a390a380a3a2735273605284715371a031503132a0a94087a375a381a390a3a2735273a07363725371a341a03132a0a94075a3a273a07375a1a471a341a031 box27686_31_gram1025_run0_eq (box27686_31_gram1025_run32_eq)

private def box27686_31_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1025_run32 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram1025_left : Option (Grid 12) := box27686_31_gram1025_leftRows.map Grid.ofRows
private theorem box27686_31_gram1025_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1025_run32 0 0 3 7 (4662040155617) false = box27686_31_gram1025_left := by decide +kernel

private def box27686_31_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1025_run32 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram1025_right : Option (Grid 12) := box27686_31_gram1025_rightRows.map Grid.ofRows
private theorem box27686_31_gram1025_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1025_run32 0 0 3 7 (4662040155617) true = box27686_31_gram1025_right := by decide +kernel

private def box27686_31_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1025_left.bind (run row27686Orientation.signs 32 0x975475a354939753956296525471537192a0a940954096b875a392a390a39873a27352735073956254715371a34150314031862192a032a0a940974086b961a587a396a375a390a39873a273827352732173a073a6536352537143717031))).map Grid.toRows)
private def box27686_31_gram1026_run0 : Option (Grid 12) := box27686_31_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1026_run0_eq : (box27686_31_gram1025_left.bind (run row27686Orientation.signs 32 0x975475a354939753956296525471537192a0a940954096b875a392a390a39873a27352735073956254715371a34150314031862192a032a0a940974086b961a587a396a375a390a39873a273827352732173a073a6536352537143717031)) = box27686_31_gram1026_run0 := by decide +kernel

private def box27686_31_gram1026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1026_run0.bind (run row27686Orientation.signs 15 0x975475a354939753956296525471537192a0a940954096b875a392a390a3))).map Grid.toRows)
private def box27686_31_gram1026_run32 : Option (Grid 12) := box27686_31_gram1026_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1026_run32_eq : (box27686_31_gram1026_run0.bind (run row27686Orientation.signs 15 0x975475a354939753956296525471537192a0a940954096b875a392a390a3)) = box27686_31_gram1026_run32 := by decide +kernel

private theorem box27686_31_gram1026_run : box27686_31_gram1025_left.bind (run row27686Orientation.signs 47 0x975475a354939753956296525471537192a0a940954096b875a392a390a39873a27352735073956254715371a34150314031862192a032a0a940974086b961a587a396a375a390a39873a273827352732173a073a6536352537143717031) = box27686_31_gram1026_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x975475a354939753956296525471537192a0a940954096b875a392a390a39873a27352735073956254715371a34150314031862192a032a0a940974086b961a587a396a375a390a39873a273827352732173a073a6536352537143717031 box27686_31_gram1026_run0_eq (box27686_31_gram1026_run32_eq)

def box27686_31_gram1026 : Tree 12 := .close 47 0x975475a354939753956296525471537192a0a940954096b875a392a390a39873a27352735073956254715371a34150314031862192a032a0a940974086b961a587a396a375a390a39873a273827352732173a073a6536352537143717031
private theorem box27686_31_gram1026_checked : box27686_31_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1025_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1026_run (by decide +kernel)

private def box27686_31_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1025_right.bind (run row27686Orientation.signs 32 0x715475a35493956296525471537192a0a940954096b898b675a392a390a39873a27352735073956296525471537150314031862192a032a0a940954086b943a761a597a387a396a375a392a390a39873a273827352732173a0735073a65395626352637153717031))).map Grid.toRows)
private def box27686_31_gram1027_run0 : Option (Grid 12) := box27686_31_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1027_run0_eq : (box27686_31_gram1025_right.bind (run row27686Orientation.signs 32 0x715475a35493956296525471537192a0a940954096b898b675a392a390a39873a27352735073956296525471537150314031862192a032a0a940954086b943a761a597a387a396a375a392a390a39873a273827352732173a0735073a65395626352637153717031)) = box27686_31_gram1027_run0 := by decide +kernel

private def box27686_31_gram1027_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1027_run0.bind (run row27686Orientation.signs 20 0x715475a35493956296525471537192a0a940954096b898b675a392a390a39873a273527350739562))).map Grid.toRows)
private def box27686_31_gram1027_run32 : Option (Grid 12) := box27686_31_gram1027_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1027_run32_eq : (box27686_31_gram1027_run0.bind (run row27686Orientation.signs 20 0x715475a35493956296525471537192a0a940954096b898b675a392a390a39873a273527350739562)) = box27686_31_gram1027_run32 := by decide +kernel

private theorem box27686_31_gram1027_run : box27686_31_gram1025_right.bind (run row27686Orientation.signs 52 0x715475a35493956296525471537192a0a940954096b898b675a392a390a39873a27352735073956296525471537150314031862192a032a0a940954086b943a761a597a387a396a375a392a390a39873a273827352732173a0735073a65395626352637153717031) = box27686_31_gram1027_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x715475a35493956296525471537192a0a940954096b898b675a392a390a39873a27352735073956296525471537150314031862192a032a0a940954086b943a761a597a387a396a375a392a390a39873a273827352732173a0735073a65395626352637153717031 box27686_31_gram1027_run0_eq (box27686_31_gram1027_run32_eq)

def box27686_31_gram1027 : Tree 12 := .close 52 0x715475a35493956296525471537192a0a940954096b898b675a392a390a39873a27352735073956296525471537150314031862192a032a0a940954086b943a761a597a387a396a375a392a390a39873a273827352732173a0735073a65395626352637153717031
private theorem box27686_31_gram1027_checked : box27686_31_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1025_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1027_run (by decide +kernel)

def box27686_31_gram1025 : Tree 12 := .split 53 0x96a3635232a092a3a273527332a097a375a3a273a653635254715371503196a092a032a0a9409840a67575a390a380a3a2735273605284715371a031503132a0a94087a375a381a390a3a2735273a07363725371a341a03132a0a94075a3a273a07375a1a471a341a031 3 7 (4662040155617) box27686_31_gram1026 box27686_31_gram1027
private theorem box27686_31_gram1025_checked : box27686_31_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1017_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1025_run box27686_31_gram1025_left_eq box27686_31_gram1025_right_eq box27686_31_gram1026_checked box27686_31_gram1027_checked

def box27686_31_gram1017 : Tree 12 := .split 11 0x97314031327084a787a39143a471a371637143717031 1 10 (152168384766561) box27686_31_gram1018 box27686_31_gram1025
private theorem box27686_31_gram1017_checked : box27686_31_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1016_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1017_run box27686_31_gram1017_left_eq box27686_31_gram1017_right_eq box27686_31_gram1018_checked box27686_31_gram1025_checked

private def box27686_31_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1016_right.bind (run row27686Orientation.signs 14 0x63725371645140313270a94084a787a375a3a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1028_run0 : Option (Grid 12) := box27686_31_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1028_run0_eq : (box27686_31_gram1016_right.bind (run row27686Orientation.signs 14 0x63725371645140313270a94084a787a375a3a073a471a37143717031)) = box27686_31_gram1028_run0 := by decide +kernel

private theorem box27686_31_gram1028_run : box27686_31_gram1016_right.bind (run row27686Orientation.signs 14 0x63725371645140313270a94084a787a375a3a073a471a37143717031) = box27686_31_gram1028_run0 :=
  box27686_31_gram1028_run0_eq

private def box27686_31_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1028_run0 0 0 1 10 (151925941126984) false).map Grid.toRows)
private def box27686_31_gram1028_left : Option (Grid 12) := box27686_31_gram1028_leftRows.map Grid.ofRows
private theorem box27686_31_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1028_run0 0 0 1 10 (151925941126984) false = box27686_31_gram1028_left := by decide +kernel

private def box27686_31_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1028_run0 0 0 1 10 (151925941126984) true).map Grid.toRows)
private def box27686_31_gram1028_right : Option (Grid 12) := box27686_31_gram1028_rightRows.map Grid.ofRows
private theorem box27686_31_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1028_run0 0 0 1 10 (151925941126984) true = box27686_31_gram1028_right := by decide +kernel

private def box27686_31_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1028_left.bind (run row27686Orientation.signs 24 0x32a0a940984075a390a3a273605287a18471a031503132a0a940a2735273a341a03132a0a273807375a1a471a341a031))).map Grid.toRows)
private def box27686_31_gram1029_run0 : Option (Grid 12) := box27686_31_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1029_run0_eq : (box27686_31_gram1028_left.bind (run row27686Orientation.signs 24 0x32a0a940984075a390a3a273605287a18471a031503132a0a940a2735273a341a03132a0a273807375a1a471a341a031)) = box27686_31_gram1029_run0 := by decide +kernel

private theorem box27686_31_gram1029_run : box27686_31_gram1028_left.bind (run row27686Orientation.signs 24 0x32a0a940984075a390a3a273605287a18471a031503132a0a940a2735273a341a03132a0a273807375a1a471a341a031) = box27686_31_gram1029_run0 :=
  box27686_31_gram1029_run0_eq

private def box27686_31_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1029_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram1029_left : Option (Grid 12) := box27686_31_gram1029_leftRows.map Grid.ofRows
private theorem box27686_31_gram1029_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1029_run0 0 0 3 7 (4662040155617) false = box27686_31_gram1029_left := by decide +kernel

private def box27686_31_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1029_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram1029_right : Option (Grid 12) := box27686_31_gram1029_rightRows.map Grid.ofRows
private theorem box27686_31_gram1029_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1029_run0 0 0 3 7 (4662040155617) true = box27686_31_gram1029_right := by decide +kernel

private def box27686_31_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1029_left.bind (run row27686Orientation.signs 32 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a1537170515031a621862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173507387a15371a031403196a032a0a9409840a67587a375a390a380a38493a2738173a0738073a371537143717031))).map Grid.toRows)
private def box27686_31_gram1030_run0 : Option (Grid 12) := box27686_31_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1030_run0_eq : (box27686_31_gram1029_left.bind (run row27686Orientation.signs 32 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a1537170515031a621862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173507387a15371a031403196a032a0a9409840a67587a375a390a380a38493a2738173a0738073a371537143717031)) = box27686_31_gram1030_run0 := by decide +kernel

private def box27686_31_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1030_run0.bind (run row27686Orientation.signs 32 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a1537170515031a621862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0))).map Grid.toRows)
private def box27686_31_gram1030_run32 : Option (Grid 12) := box27686_31_gram1030_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1030_run32_eq : (box27686_31_gram1030_run0.bind (run row27686Orientation.signs 32 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a1537170515031a621862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0)) = box27686_31_gram1030_run32 := by decide +kernel

private def box27686_31_gram1030_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1030_run32.bind (run row27686Orientation.signs 32 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a153717051))).map Grid.toRows)
private def box27686_31_gram1030_run64 : Option (Grid 12) := box27686_31_gram1030_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1030_run64_eq : (box27686_31_gram1030_run32.bind (run row27686Orientation.signs 32 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a153717051)) = box27686_31_gram1030_run64 := by decide +kernel

private def box27686_31_gram1030_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1030_run64.bind (run row27686Orientation.signs 10 0x956060a996b898b6a67590a398735073a9539562))).map Grid.toRows)
private def box27686_31_gram1030_run96 : Option (Grid 12) := box27686_31_gram1030_run96Rows.map Grid.ofRows
private theorem box27686_31_gram1030_run96_eq : (box27686_31_gram1030_run64.bind (run row27686Orientation.signs 10 0x956060a996b898b6a67590a398735073a9539562)) = box27686_31_gram1030_run96 := by decide +kernel

private theorem box27686_31_gram1030_run : box27686_31_gram1029_left.bind (run row27686Orientation.signs 106 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a1537170515031a621862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173507387a15371a031403196a032a0a9409840a67587a375a390a380a38493a2738173a0738073a371537143717031) = box27686_31_gram1030_run96 :=
  run_from_eq row27686Orientation.signs 32 74 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a1537170515031a621862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173507387a15371a031403196a032a0a9409840a67587a375a390a380a38493a2738173a0738073a371537143717031 box27686_31_gram1030_run0_eq (run_from_eq row27686Orientation.signs 32 42 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a1537170515031a621862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0 box27686_31_gram1030_run32_eq (run_from_eq row27686Orientation.signs 32 10 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a153717051 box27686_31_gram1030_run64_eq (box27686_31_gram1030_run96_eq)))

def box27686_31_gram1030 : Tree 12 := .close 106 0x956060a996b898b6a67590a398735073a953956296526052763270515031a621862192a032a0a940954086b996b898b661a597a375a392a390a39873a2738273527381732173507395629652635287a1537170515031a621862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173507387a15371a031403196a032a0a9409840a67587a375a390a380a38493a2738173a0738073a371537143717031
private theorem box27686_31_gram1030_checked : box27686_31_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1029_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1030_run (by decide +kernel)

private def box27686_31_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1029_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a6757632a62161a5a273827321736352a62132a061a5a27352732173a62132a0a94091402173a05132a061a590a3a273507387a170515031a62132a0a9409840974061a575a3a273817321738073a6537653635287a15371a051403132a087a375a390a3a27352738173a07350739143537143717031))).map Grid.toRows)
private def box27686_31_gram1031_run0 : Option (Grid 12) := box27686_31_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1031_run0_eq : (box27686_31_gram1029_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a6757632a62161a5a273827321736352a62132a061a5a27352732173a62132a0a94091402173a05132a061a590a3a273507387a170515031a62132a0a9409840974061a575a3a273817321738073a6537653635287a15371a051403132a087a375a390a3a27352738173a07350739143537143717031)) = box27686_31_gram1031_run0 := by decide +kernel

private def box27686_31_gram1031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1031_run0.bind (run row27686Orientation.signs 30 0x61a5a62161a5a6757632a62161a5a273827321736352a62132a061a5a27352732173a62132a0a94091402173a05132a061a590a3a273507387a17051))).map Grid.toRows)
private def box27686_31_gram1031_run32 : Option (Grid 12) := box27686_31_gram1031_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1031_run32_eq : (box27686_31_gram1031_run0.bind (run row27686Orientation.signs 30 0x61a5a62161a5a6757632a62161a5a273827321736352a62132a061a5a27352732173a62132a0a94091402173a05132a061a590a3a273507387a17051)) = box27686_31_gram1031_run32 := by decide +kernel

private theorem box27686_31_gram1031_run : box27686_31_gram1029_right.bind (run row27686Orientation.signs 62 0x61a5a62161a5a6757632a62161a5a273827321736352a62132a061a5a27352732173a62132a0a94091402173a05132a061a590a3a273507387a170515031a62132a0a9409840974061a575a3a273817321738073a6537653635287a15371a051403132a087a375a390a3a27352738173a07350739143537143717031) = box27686_31_gram1031_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x61a5a62161a5a6757632a62161a5a273827321736352a62132a061a5a27352732173a62132a0a94091402173a05132a061a590a3a273507387a170515031a62132a0a9409840974061a575a3a273817321738073a6537653635287a15371a051403132a087a375a390a3a27352738173a07350739143537143717031 box27686_31_gram1031_run0_eq (box27686_31_gram1031_run32_eq)

private def box27686_31_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1031_run32 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram1031_left : Option (Grid 12) := box27686_31_gram1031_leftRows.map Grid.ofRows
private theorem box27686_31_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1031_run32 0 0 1 7 (-80846566055899) false = box27686_31_gram1031_left := by decide +kernel

private def box27686_31_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1031_run32 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram1031_right : Option (Grid 12) := box27686_31_gram1031_rightRows.map Grid.ofRows
private theorem box27686_31_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1031_run32 0 0 1 7 (-80846566055899) true = box27686_31_gram1031_right := by decide +kernel

private def box27686_31_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1031_left.bind (run row27686Orientation.signs 32 0x64a0a6906490645060a996b898b6a67575a390a39873507396526052763295715471537150314031862192a03270a94097409540914086b961a587a396a375a390a39873a273527381732173a07350739143635275a19671a4715471a37163715371437197417031a621))).map Grid.toRows)
private def box27686_31_gram1032_run0 : Option (Grid 12) := box27686_31_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1032_run0_eq : (box27686_31_gram1031_left.bind (run row27686Orientation.signs 32 0x64a0a6906490645060a996b898b6a67575a390a39873507396526052763295715471537150314031862192a03270a94097409540914086b961a587a396a375a390a39873a273527381732173a07350739143635275a19671a4715471a37163715371437197417031a621)) = box27686_31_gram1032_run0 := by decide +kernel

private def box27686_31_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1032_run0.bind (run row27686Orientation.signs 21 0x64a0a6906490645060a996b898b6a67575a390a398735073965260527632957154715371503140318621))).map Grid.toRows)
private def box27686_31_gram1032_run32 : Option (Grid 12) := box27686_31_gram1032_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1032_run32_eq : (box27686_31_gram1032_run0.bind (run row27686Orientation.signs 21 0x64a0a6906490645060a996b898b6a67575a390a398735073965260527632957154715371503140318621)) = box27686_31_gram1032_run32 := by decide +kernel

private theorem box27686_31_gram1032_run : box27686_31_gram1031_left.bind (run row27686Orientation.signs 53 0x64a0a6906490645060a996b898b6a67575a390a39873507396526052763295715471537150314031862192a03270a94097409540914086b961a587a396a375a390a39873a273527381732173a07350739143635275a19671a4715471a37163715371437197417031a621) = box27686_31_gram1032_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x64a0a6906490645060a996b898b6a67575a390a39873507396526052763295715471537150314031862192a03270a94097409540914086b961a587a396a375a390a39873a273527381732173a07350739143635275a19671a4715471a37163715371437197417031a621 box27686_31_gram1032_run0_eq (box27686_31_gram1032_run32_eq)

def box27686_31_gram1032 : Tree 12 := .close 53 0x64a0a6906490645060a996b898b6a67575a390a39873507396526052763295715471537150314031862192a03270a94097409540914086b961a587a396a375a390a39873a273527381732173a07350739143635275a19671a4715471a37163715371437197417031a621
private theorem box27686_31_gram1032_checked : box27686_31_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1031_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1032_run (by decide +kernel)

private def box27686_31_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1031_right.bind (run row27686Orientation.signs 27 0x529692a3a2735273954396529671957154715371973192a032a0a9409740914075a390a3a2735273a073914375a1a371537143717031))).map Grid.toRows)
private def box27686_31_gram1033_run0 : Option (Grid 12) := box27686_31_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1033_run0_eq : (box27686_31_gram1031_right.bind (run row27686Orientation.signs 27 0x529692a3a2735273954396529671957154715371973192a032a0a9409740914075a390a3a2735273a073914375a1a371537143717031)) = box27686_31_gram1033_run0 := by decide +kernel

private theorem box27686_31_gram1033_run : box27686_31_gram1031_right.bind (run row27686Orientation.signs 27 0x529692a3a2735273954396529671957154715371973192a032a0a9409740914075a390a3a2735273a073914375a1a371537143717031) = box27686_31_gram1033_run0 :=
  box27686_31_gram1033_run0_eq

def box27686_31_gram1033 : Tree 12 := .close 27 0x529692a3a2735273954396529671957154715371973192a032a0a9409740914075a390a3a2735273a073914375a1a371537143717031
private theorem box27686_31_gram1033_checked : box27686_31_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1031_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1033_run (by decide +kernel)

def box27686_31_gram1031 : Tree 12 := .split 62 0x61a5a62161a5a6757632a62161a5a273827321736352a62132a061a5a27352732173a62132a0a94091402173a05132a061a590a3a273507387a170515031a62132a0a9409840974061a575a3a273817321738073a6537653635287a15371a051403132a087a375a390a3a27352738173a07350739143537143717031 1 7 (-80846566055899) box27686_31_gram1032 box27686_31_gram1033
private theorem box27686_31_gram1031_checked : box27686_31_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1029_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1031_run box27686_31_gram1031_left_eq box27686_31_gram1031_right_eq box27686_31_gram1032_checked box27686_31_gram1033_checked

def box27686_31_gram1029 : Tree 12 := .split 24 0x32a0a940984075a390a3a273605287a18471a031503132a0a940a2735273a341a03132a0a273807375a1a471a341a031 3 7 (4662040155617) box27686_31_gram1030 box27686_31_gram1031
private theorem box27686_31_gram1029_checked : box27686_31_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1028_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1029_run box27686_31_gram1029_left_eq box27686_31_gram1029_right_eq box27686_31_gram1030_checked box27686_31_gram1031_checked

private def box27686_31_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1028_right.bind (run row27686Orientation.signs 32 0x5296957475a392a3527397539562965275a154715371a34196a092a032a0a9409540a67595a375a392a371a390a350a3a2735273a173a0735073605275a1a4715471a37153714371a0317031403132a0a94043a775a371a390a3a2735273a173a073507375a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram1034_run0 : Option (Grid 12) := box27686_31_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1034_run0_eq : (box27686_31_gram1028_right.bind (run row27686Orientation.signs 32 0x5296957475a392a3527397539562965275a154715371a34196a092a032a0a9409540a67595a375a392a371a390a350a3a2735273a173a0735073605275a1a4715471a37153714371a0317031403132a0a94043a775a371a390a3a2735273a173a073507375a1a471a371a031)) = box27686_31_gram1034_run0 := by decide +kernel

private def box27686_31_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1034_run0.bind (run row27686Orientation.signs 22 0x5296957475a392a3527397539562965275a154715371a34196a092a032a0a9409540a67595a375a392a371a3))).map Grid.toRows)
private def box27686_31_gram1034_run32 : Option (Grid 12) := box27686_31_gram1034_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1034_run32_eq : (box27686_31_gram1034_run0.bind (run row27686Orientation.signs 22 0x5296957475a392a3527397539562965275a154715371a34196a092a032a0a9409540a67595a375a392a371a3)) = box27686_31_gram1034_run32 := by decide +kernel

private theorem box27686_31_gram1034_run : box27686_31_gram1028_right.bind (run row27686Orientation.signs 54 0x5296957475a392a3527397539562965275a154715371a34196a092a032a0a9409540a67595a375a392a371a390a350a3a2735273a173a0735073605275a1a4715471a37153714371a0317031403132a0a94043a775a371a390a3a2735273a173a073507375a1a471a371a031) = box27686_31_gram1034_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x5296957475a392a3527397539562965275a154715371a34196a092a032a0a9409540a67595a375a392a371a390a350a3a2735273a173a0735073605275a1a4715471a37153714371a0317031403132a0a94043a775a371a390a3a2735273a173a073507375a1a471a371a031 box27686_31_gram1034_run0_eq (box27686_31_gram1034_run32_eq)

def box27686_31_gram1034 : Tree 12 := .close 54 0x5296957475a392a3527397539562965275a154715371a34196a092a032a0a9409540a67595a375a392a371a390a350a3a2735273a173a0735073605275a1a4715471a37153714371a0317031403132a0a94043a775a371a390a3a2735273a173a073507375a1a471a371a031
private theorem box27686_31_gram1034_checked : box27686_31_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1028_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1034_run (by decide +kernel)

def box27686_31_gram1028 : Tree 12 := .split 14 0x63725371645140313270a94084a787a375a3a073a471a37143717031 1 10 (151925941126984) box27686_31_gram1029 box27686_31_gram1034
private theorem box27686_31_gram1028_checked : box27686_31_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1016_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1028_run box27686_31_gram1028_left_eq box27686_31_gram1028_right_eq box27686_31_gram1029_checked box27686_31_gram1034_checked

def box27686_31_gram1016 : Tree 12 := .split 0 0x0 1 7 (-86448839603444) box27686_31_gram1017 box27686_31_gram1028
theorem box27686_31_gram1016_checked : box27686_31_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1015_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1016_run box27686_31_gram1016_left_eq box27686_31_gram1016_right_eq box27686_31_gram1017_checked box27686_31_gram1028_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
