module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2165_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_27_gram2166_run0 : Option (Grid 12) := box27686_27_gram2166_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2166_run0_eq : (box27686_27_gram2165_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_27_gram2166_run0 := by decide +kernel

private theorem box27686_27_gram2166_run : box27686_27_gram2165_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_27_gram2166_run0 :=
  box27686_27_gram2166_run0_eq

private def box27686_27_gram2166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2166_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2166_left : Option (Grid 12) := box27686_27_gram2166_leftRows.map Grid.ofRows
private theorem box27686_27_gram2166_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2166_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2166_left := by decide +kernel

private def box27686_27_gram2166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2166_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2166_right : Option (Grid 12) := box27686_27_gram2166_rightRows.map Grid.ofRows
private theorem box27686_27_gram2166_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2166_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2166_right := by decide +kernel

private def box27686_27_gram2167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2166_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_27_gram2167_run0 : Option (Grid 12) := box27686_27_gram2167_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2167_run0_eq : (box27686_27_gram2166_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_27_gram2167_run0 := by decide +kernel

private theorem box27686_27_gram2167_run : box27686_27_gram2166_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_27_gram2167_run0 :=
  box27686_27_gram2167_run0_eq

private def box27686_27_gram2167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2167_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2167_left : Option (Grid 12) := box27686_27_gram2167_leftRows.map Grid.ofRows
private theorem box27686_27_gram2167_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2167_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2167_left := by decide +kernel

private def box27686_27_gram2167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2167_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2167_right : Option (Grid 12) := box27686_27_gram2167_rightRows.map Grid.ofRows
private theorem box27686_27_gram2167_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2167_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2167_right := by decide +kernel

private def box27686_27_gram2168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2167_left.bind (run row27686Orientation.signs 26 0x984084a780738493637287a170515031537150419731403132709810a67587a380a3a073914375a154a1a471a371637143717031))).map Grid.toRows)
private def box27686_27_gram2168_run0 : Option (Grid 12) := box27686_27_gram2168_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2168_run0_eq : (box27686_27_gram2167_left.bind (run row27686Orientation.signs 26 0x984084a780738493637287a170515031537150419731403132709810a67587a380a3a073914375a154a1a471a371637143717031)) = box27686_27_gram2168_run0 := by decide +kernel

private theorem box27686_27_gram2168_run : box27686_27_gram2167_left.bind (run row27686Orientation.signs 26 0x984084a780738493637287a170515031537150419731403132709810a67587a380a3a073914375a154a1a471a371637143717031) = box27686_27_gram2168_run0 :=
  box27686_27_gram2168_run0_eq

private def box27686_27_gram2168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2168_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2168_left : Option (Grid 12) := box27686_27_gram2168_leftRows.map Grid.ofRows
private theorem box27686_27_gram2168_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2168_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2168_left := by decide +kernel

private def box27686_27_gram2168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2168_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2168_right : Option (Grid 12) := box27686_27_gram2168_rightRows.map Grid.ofRows
private theorem box27686_27_gram2168_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2168_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2168_right := by decide +kernel

private def box27686_27_gram2169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2168_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193827396718741a6218621762186b996b861a598a396a38193a273827321736352967184718741a62186213270a94098409740914061a5819397839873a273827352732173a0738073a6537653984390436352847170515031403132709740914087a38493a983527391439043a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2169_run0 : Option (Grid 12) := box27686_27_gram2169_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2169_run0_eq : (box27686_27_gram2168_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193827396718741a6218621762186b996b861a598a396a38193a273827321736352967184718741a62186213270a94098409740914061a5819397839873a273827352732173a0738073a6537653984390436352847170515031403132709740914087a38493a983527391439043a3715371437170313270)) = box27686_27_gram2169_run0 := by decide +kernel

private def box27686_27_gram2169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2169_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193827396718741a6218621762186b996b861a598a396a38193a273827321736352967184718741a62186213270a94098409740914061a5))).map Grid.toRows)
private def box27686_27_gram2169_run32 : Option (Grid 12) := box27686_27_gram2169_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2169_run32_eq : (box27686_27_gram2169_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193827396718741a6218621762186b996b861a598a396a38193a273827321736352967184718741a62186213270a94098409740914061a5)) = box27686_27_gram2169_run32 := by decide +kernel

private def box27686_27_gram2169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2169_run32.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_27_gram2169_run64 : Option (Grid 12) := box27686_27_gram2169_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2169_run64_eq : (box27686_27_gram2169_run32.bind (run row27686Orientation.signs 1 0x8621)) = box27686_27_gram2169_run64 := by decide +kernel

private theorem box27686_27_gram2169_run : box27686_27_gram2168_left.bind (run row27686Orientation.signs 65 0x862186b996b898b661a58193827396718741a6218621762186b996b861a598a396a38193a273827321736352967184718741a62186213270a94098409740914061a5819397839873a273827352732173a0738073a6537653984390436352847170515031403132709740914087a38493a983527391439043a3715371437170313270) = box27686_27_gram2169_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x862186b996b898b661a58193827396718741a6218621762186b996b861a598a396a38193a273827321736352967184718741a62186213270a94098409740914061a5819397839873a273827352732173a0738073a6537653984390436352847170515031403132709740914087a38493a983527391439043a3715371437170313270 box27686_27_gram2169_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x862186b996b898b661a58193827396718741a6218621762186b996b861a598a396a38193a273827321736352967184718741a62186213270a94098409740914061a5 box27686_27_gram2169_run32_eq (box27686_27_gram2169_run64_eq))

def box27686_27_gram2169 : Tree 12 := .close 65 0x862186b996b898b661a58193827396718741a6218621762186b996b861a598a396a38193a273827321736352967184718741a62186213270a94098409740914061a5819397839873a273827352732173a0738073a6537653984390436352847170515031403132709740914087a38493a983527391439043a3715371437170313270
private theorem box27686_27_gram2169_checked : box27686_27_gram2169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2168_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2169_run (by decide +kernel)

private def box27686_27_gram2170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2168_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a273a682a38261828261a621862186b996b86175819396718621762161a598a38193827376928741a62192a0a94098409740914061a592a381939783a27321738073a653984390436352847140313270a94087a38493a98352738173a07391439043a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2170_run0 : Option (Grid 12) := box27686_27_gram2170_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2170_run0_eq : (box27686_27_gram2168_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a273a682a38261828261a621862186b996b86175819396718621762161a598a38193827376928741a62192a0a94098409740914061a592a381939783a27321738073a653984390436352847140313270a94087a38493a98352738173a07391439043a3715371437170313270)) = box27686_27_gram2170_run0 := by decide +kernel

private def box27686_27_gram2170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2170_run0.bind (run row27686Orientation.signs 26 0x218661a5216582a3a273a682a38261828261a621862186b996b86175819396718621762161a598a38193827376928741a62192a0))).map Grid.toRows)
private def box27686_27_gram2170_run32 : Option (Grid 12) := box27686_27_gram2170_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2170_run32_eq : (box27686_27_gram2170_run0.bind (run row27686Orientation.signs 26 0x218661a5216582a3a273a682a38261828261a621862186b996b86175819396718621762161a598a38193827376928741a62192a0)) = box27686_27_gram2170_run32 := by decide +kernel

private theorem box27686_27_gram2170_run : box27686_27_gram2168_right.bind (run row27686Orientation.signs 58 0x218661a5216582a3a273a682a38261828261a621862186b996b86175819396718621762161a598a38193827376928741a62192a0a94098409740914061a592a381939783a27321738073a653984390436352847140313270a94087a38493a98352738173a07391439043a3715371437170313270) = box27686_27_gram2170_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x218661a5216582a3a273a682a38261828261a621862186b996b86175819396718621762161a598a38193827376928741a62192a0a94098409740914061a592a381939783a27321738073a653984390436352847140313270a94087a38493a98352738173a07391439043a3715371437170313270 box27686_27_gram2170_run0_eq (box27686_27_gram2170_run32_eq)

def box27686_27_gram2170 : Tree 12 := .close 58 0x218661a5216582a3a273a682a38261828261a621862186b996b86175819396718621762161a598a38193827376928741a62192a0a94098409740914061a592a381939783a27321738073a653984390436352847140313270a94087a38493a98352738173a07391439043a3715371437170313270
private theorem box27686_27_gram2170_checked : box27686_27_gram2170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2168_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2170_run (by decide +kernel)

def box27686_27_gram2168 : Tree 12 := .split 26 0x984084a780738493637287a170515031537150419731403132709810a67587a380a3a073914375a154a1a471a371637143717031 3 7 (49972887551607) box27686_27_gram2169 box27686_27_gram2170
private theorem box27686_27_gram2168_checked : box27686_27_gram2168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2167_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2168_run box27686_27_gram2168_left_eq box27686_27_gram2168_right_eq box27686_27_gram2169_checked box27686_27_gram2170_checked

private def box27686_27_gram2171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2167_right.bind (run row27686Orientation.signs 10 0x87a1817363724031327087a375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2171_run0 : Option (Grid 12) := box27686_27_gram2171_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2171_run0_eq : (box27686_27_gram2167_right.bind (run row27686Orientation.signs 10 0x87a1817363724031327087a375a1a471a3717031)) = box27686_27_gram2171_run0 := by decide +kernel

private theorem box27686_27_gram2171_run : box27686_27_gram2167_right.bind (run row27686Orientation.signs 10 0x87a1817363724031327087a375a1a471a3717031) = box27686_27_gram2171_run0 :=
  box27686_27_gram2171_run0_eq

private def box27686_27_gram2171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2171_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2171_left : Option (Grid 12) := box27686_27_gram2171_leftRows.map Grid.ofRows
private theorem box27686_27_gram2171_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2171_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2171_left := by decide +kernel

private def box27686_27_gram2171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2171_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2171_right : Option (Grid 12) := box27686_27_gram2171_rightRows.map Grid.ofRows
private theorem box27686_27_gram2171_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2171_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2171_right := by decide +kernel

private def box27686_27_gram2172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2171_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b8617596719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2172_run0 : Option (Grid 12) := box27686_27_gram2172_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2172_run0_eq : (box27686_27_gram2171_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b8617596719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270)) = box27686_27_gram2172_run0 := by decide +kernel

private def box27686_27_gram2172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2172_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696718621762186b996b861759671))).map Grid.toRows)
private def box27686_27_gram2172_run32 : Option (Grid 12) := box27686_27_gram2172_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2172_run32_eq : (box27686_27_gram2172_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b696718621762186b996b861759671)) = box27686_27_gram2172_run32 := by decide +kernel

private theorem box27686_27_gram2172_run : box27686_27_gram2171_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b696718621762186b996b8617596719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270) = box27686_27_gram2172_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b696718621762186b996b8617596719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270 box27686_27_gram2172_run0_eq (box27686_27_gram2172_run32_eq)

def box27686_27_gram2172 : Tree 12 := .close 43 0x63b996b8b39898b696718621762186b996b8617596719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270
private theorem box27686_27_gram2172_checked : box27686_27_gram2172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2171_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2172_run (by decide +kernel)

private def box27686_27_gram2173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2171_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621984086b996b86175827387a1967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2173_run0 : Option (Grid 12) := box27686_27_gram2173_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2173_run0_eq : (box27686_27_gram2171_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621984086b996b86175827387a1967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270)) = box27686_27_gram2173_run0 := by decide +kernel

private def box27686_27_gram2173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2173_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6967186217621984086b996b86175827387a196718471))).map Grid.toRows)
private def box27686_27_gram2173_run32 : Option (Grid 12) := box27686_27_gram2173_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2173_run32_eq : (box27686_27_gram2173_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6967186217621984086b996b86175827387a196718471)) = box27686_27_gram2173_run32 := by decide +kernel

private theorem box27686_27_gram2173_run : box27686_27_gram2171_right.bind (run row27686Orientation.signs 47 0x63b996b8b39898b6967186217621984086b996b86175827387a1967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270) = box27686_27_gram2173_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b6967186217621984086b996b86175827387a1967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270 box27686_27_gram2173_run0_eq (box27686_27_gram2173_run32_eq)

def box27686_27_gram2173 : Tree 12 := .close 47 0x63b996b8b39898b6967186217621984086b996b86175827387a1967184719731862176219840914061a584938273817321738073a653765391439043635287a1847140313270984084a743a787a3527381738073a3715371437170313270
private theorem box27686_27_gram2173_checked : box27686_27_gram2173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2171_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2173_run (by decide +kernel)

def box27686_27_gram2171 : Tree 12 := .split 10 0x87a1817363724031327087a375a1a471a3717031 3 7 (49972887551607) box27686_27_gram2172 box27686_27_gram2173
private theorem box27686_27_gram2171_checked : box27686_27_gram2171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2167_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2171_run box27686_27_gram2171_left_eq box27686_27_gram2171_right_eq box27686_27_gram2172_checked box27686_27_gram2173_checked

def box27686_27_gram2167 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-61789466856046) box27686_27_gram2168 box27686_27_gram2171
private theorem box27686_27_gram2167_checked : box27686_27_gram2167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2166_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2167_run box27686_27_gram2167_left_eq box27686_27_gram2167_right_eq box27686_27_gram2168_checked box27686_27_gram2171_checked

private def box27686_27_gram2174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2166_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_27_gram2174_run0 : Option (Grid 12) := box27686_27_gram2174_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2174_run0_eq : (box27686_27_gram2166_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_27_gram2174_run0 := by decide +kernel

private theorem box27686_27_gram2174_run : box27686_27_gram2166_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_27_gram2174_run0 :=
  box27686_27_gram2174_run0_eq

private def box27686_27_gram2174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2174_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2174_left : Option (Grid 12) := box27686_27_gram2174_leftRows.map Grid.ofRows
private theorem box27686_27_gram2174_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2174_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2174_left := by decide +kernel

private def box27686_27_gram2174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2174_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2174_right : Option (Grid 12) := box27686_27_gram2174_rightRows.map Grid.ofRows
private theorem box27686_27_gram2174_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2174_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2174_right := by decide +kernel

private def box27686_27_gram2175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2174_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2175_run0 : Option (Grid 12) := box27686_27_gram2175_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2175_run0_eq : (box27686_27_gram2174_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031)) = box27686_27_gram2175_run0 := by decide +kernel

private theorem box27686_27_gram2175_run : box27686_27_gram2174_left.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031) = box27686_27_gram2175_run0 :=
  box27686_27_gram2175_run0_eq

private def box27686_27_gram2175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2175_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2175_left : Option (Grid 12) := box27686_27_gram2175_leftRows.map Grid.ofRows
private theorem box27686_27_gram2175_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2175_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2175_left := by decide +kernel

private def box27686_27_gram2175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2175_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2175_right : Option (Grid 12) := box27686_27_gram2175_rightRows.map Grid.ofRows
private theorem box27686_27_gram2175_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2175_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2175_right := by decide +kernel

private def box27686_27_gram2176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2175_left.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a5849382a184719731a62198409740914061a5a2738273817321738073a653765391439043635297314031327084a743a787a352739143a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2176_run0 : Option (Grid 12) := box27686_27_gram2176_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2176_run0_eq : (box27686_27_gram2175_left.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a5849382a184719731a62198409740914061a5a2738273817321738073a653765391439043635297314031327084a743a787a352739143a3715371437170313270)) = box27686_27_gram2176_run0 := by decide +kernel

private def box27686_27_gram2176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2176_run0.bind (run row27686Orientation.signs 20 0x108380728162826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a5))).map Grid.toRows)
private def box27686_27_gram2176_run32 : Option (Grid 12) := box27686_27_gram2176_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2176_run32_eq : (box27686_27_gram2176_run0.bind (run row27686Orientation.signs 20 0x108380728162826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a5)) = box27686_27_gram2176_run32 := by decide +kernel

private theorem box27686_27_gram2176_run : box27686_27_gram2175_left.bind (run row27686Orientation.signs 52 0x108380728162826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a5849382a184719731a62198409740914061a5a2738273817321738073a653765391439043635297314031327084a743a787a352739143a3715371437170313270) = box27686_27_gram2176_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x108380728162826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a5849382a184719731a62198409740914061a5a2738273817321738073a653765391439043635297314031327084a743a787a352739143a3715371437170313270 box27686_27_gram2176_run0_eq (box27686_27_gram2176_run32_eq)

def box27686_27_gram2176 : Tree 12 := .close 52 0x108380728162826186b996b898b661a59671a6218621762186b961a581939671a6217621984061a5849382a184719731a62198409740914061a5a2738273817321738073a653765391439043635297314031327084a743a787a352739143a3715371437170313270
private theorem box27686_27_gram2176_checked : box27686_27_gram2176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2175_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2176_run (by decide +kernel)

private def box27686_27_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2175_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a581939671a62186217621984061a58471a62161a5849381939873a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2177_run0 : Option (Grid 12) := box27686_27_gram2177_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2177_run0_eq : (box27686_27_gram2175_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a581939671a62186217621984061a58471a62161a5849381939873a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a0739143a3715371437170313270)) = box27686_27_gram2177_run0 := by decide +kernel

private def box27686_27_gram2177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2177_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696718621762186b996b861a581939671a62186217621984061a58471a62161a584938193))).map Grid.toRows)
private def box27686_27_gram2177_run32 : Option (Grid 12) := box27686_27_gram2177_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2177_run32_eq : (box27686_27_gram2177_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696718621762186b996b861a581939671a62186217621984061a58471a62161a584938193)) = box27686_27_gram2177_run32 := by decide +kernel

private theorem box27686_27_gram2177_run : box27686_27_gram2175_right.bind (run row27686Orientation.signs 53 0x86b996b898b696718621762186b996b861a581939671a62186217621984061a58471a62161a5849381939873a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a0739143a3715371437170313270) = box27686_27_gram2177_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b696718621762186b996b861a581939671a62186217621984061a58471a62161a5849381939873a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a0739143a3715371437170313270 box27686_27_gram2177_run0_eq (box27686_27_gram2177_run32_eq)

def box27686_27_gram2177 : Tree 12 := .close 53 0x86b996b898b696718621762186b996b861a581939671a62186217621984061a58471a62161a5849381939873a62198409740914061a58493a273827321738073a6537653914390436352973140313270984084a743a787a380a35273a0739143a3715371437170313270
private theorem box27686_27_gram2177_checked : box27686_27_gram2177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2175_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2177_run (by decide +kernel)

def box27686_27_gram2175 : Tree 12 := .split 7 0x6372327043a775a1a471a3717031 3 7 (49972887551607) box27686_27_gram2176 box27686_27_gram2177
private theorem box27686_27_gram2175_checked : box27686_27_gram2175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2174_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2175_run box27686_27_gram2175_left_eq box27686_27_gram2175_right_eq box27686_27_gram2176_checked box27686_27_gram2177_checked

private def box27686_27_gram2178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2174_right.bind (run row27686Orientation.signs 15 0x70515273507370515031507363725371327043a787a175a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2178_run0 : Option (Grid 12) := box27686_27_gram2178_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2178_run0_eq : (box27686_27_gram2174_right.bind (run row27686Orientation.signs 15 0x70515273507370515031507363725371327043a787a175a1a471a3717031)) = box27686_27_gram2178_run0 := by decide +kernel

private theorem box27686_27_gram2178_run : box27686_27_gram2174_right.bind (run row27686Orientation.signs 15 0x70515273507370515031507363725371327043a787a175a1a471a3717031) = box27686_27_gram2178_run0 :=
  box27686_27_gram2178_run0_eq

private def box27686_27_gram2178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2178_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2178_left : Option (Grid 12) := box27686_27_gram2178_leftRows.map Grid.ofRows
private theorem box27686_27_gram2178_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2178_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2178_left := by decide +kernel

private def box27686_27_gram2178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2178_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2178_right : Option (Grid 12) := box27686_27_gram2178_rightRows.map Grid.ofRows
private theorem box27686_27_gram2178_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2178_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2178_right := by decide +kernel

private def box27686_27_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2178_left.bind (run row27686Orientation.signs 32 0x61a5a621762161a582732173a621327061a5a27321737051a6213270a94061a5a0735073914390437051973150314031a62143a761a587a3a27321735073a65376539143a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2179_run0 : Option (Grid 12) := box27686_27_gram2179_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2179_run0_eq : (box27686_27_gram2178_left.bind (run row27686Orientation.signs 32 0x61a5a621762161a582732173a621327061a5a27321737051a6213270a94061a5a0735073914390437051973150314031a62143a761a587a3a27321735073a65376539143a0726352a3715371437170313270)) = box27686_27_gram2179_run0 := by decide +kernel

private def box27686_27_gram2179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2179_run0.bind (run row27686Orientation.signs 9 0x61a5a621762161a582732173a621327061a5))).map Grid.toRows)
private def box27686_27_gram2179_run32 : Option (Grid 12) := box27686_27_gram2179_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2179_run32_eq : (box27686_27_gram2179_run0.bind (run row27686Orientation.signs 9 0x61a5a621762161a582732173a621327061a5)) = box27686_27_gram2179_run32 := by decide +kernel

private theorem box27686_27_gram2179_run : box27686_27_gram2178_left.bind (run row27686Orientation.signs 41 0x61a5a621762161a582732173a621327061a5a27321737051a6213270a94061a5a0735073914390437051973150314031a62143a761a587a3a27321735073a65376539143a0726352a3715371437170313270) = box27686_27_gram2179_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5a621762161a582732173a621327061a5a27321737051a6213270a94061a5a0735073914390437051973150314031a62143a761a587a3a27321735073a65376539143a0726352a3715371437170313270 box27686_27_gram2179_run0_eq (box27686_27_gram2179_run32_eq)

private def box27686_27_gram2179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2179_run32 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2179_left : Option (Grid 12) := box27686_27_gram2179_leftRows.map Grid.ofRows
private theorem box27686_27_gram2179_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2179_run32 0 0 1 10 (135538463514766) false = box27686_27_gram2179_left := by decide +kernel

private def box27686_27_gram2179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2179_run32 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2179_right : Option (Grid 12) := box27686_27_gram2179_rightRows.map Grid.ofRows
private theorem box27686_27_gram2179_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2179_run32 0 0 1 10 (135538463514766) true = box27686_27_gram2179_right := by decide +kernel

private def box27686_27_gram2180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2179_left.bind (run row27686Orientation.signs 24 0x8162826186b996b898b686a561a585738273817396715371a621984084a761a587a380a3a273807375a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2180_run0 : Option (Grid 12) := box27686_27_gram2180_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2180_run0_eq : (box27686_27_gram2179_left.bind (run row27686Orientation.signs 24 0x8162826186b996b898b686a561a585738273817396715371a621984084a761a587a380a3a273807375a1a471a371a621)) = box27686_27_gram2180_run0 := by decide +kernel

private theorem box27686_27_gram2180_run : box27686_27_gram2179_left.bind (run row27686Orientation.signs 24 0x8162826186b996b898b686a561a585738273817396715371a621984084a761a587a380a3a273807375a1a471a371a621) = box27686_27_gram2180_run0 :=
  box27686_27_gram2180_run0_eq

def box27686_27_gram2180 : Tree 12 := .close 24 0x8162826186b996b898b686a561a585738273817396715371a621984084a761a587a380a3a273807375a1a471a371a621
private theorem box27686_27_gram2180_checked : box27686_27_gram2180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2179_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2180_run (by decide +kernel)

private def box27686_27_gram2181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2179_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596719731862176219840914086b984a798b661a590a38273817321738073914387a196715371705197314031a621862132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_27_gram2181_run0 : Option (Grid 12) := box27686_27_gram2181_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2181_run0_eq : (box27686_27_gram2179_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596719731862176219840914086b984a798b661a590a38273817321738073914387a196715371705197314031a621862132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a182a1a471a371a051a621)) = box27686_27_gram2181_run0 := by decide +kernel

private def box27686_27_gram2181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2181_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6637596719731862176219840914086b984a798b661a590a382738173))).map Grid.toRows)
private def box27686_27_gram2181_run32 : Option (Grid 12) := box27686_27_gram2181_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2181_run32_eq : (box27686_27_gram2181_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6637596719731862176219840914086b984a798b661a590a382738173)) = box27686_27_gram2181_run32 := by decide +kernel

private theorem box27686_27_gram2181_run : box27686_27_gram2179_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b6637596719731862176219840914086b984a798b661a590a38273817321738073914387a196715371705197314031a621862132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a182a1a471a371a051a621) = box27686_27_gram2181_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b6637596719731862176219840914086b984a798b661a590a38273817321738073914387a196715371705197314031a621862132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a182a1a471a371a051a621 box27686_27_gram2181_run0_eq (box27686_27_gram2181_run32_eq)

def box27686_27_gram2181 : Tree 12 := .close 50 0x63b996b8b39898b6637596719731862176219840914086b984a798b661a590a38273817321738073914387a196715371705197314031a621862132a0a9409840914084a743a761a587a390a380a3a2738173a073807387a175a182a1a471a371a051a621
private theorem box27686_27_gram2181_checked : box27686_27_gram2181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2179_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2181_run (by decide +kernel)

def box27686_27_gram2179 : Tree 12 := .split 41 0x61a5a621762161a582732173a621327061a5a27321737051a6213270a94061a5a0735073914390437051973150314031a62143a761a587a3a27321735073a65376539143a0726352a3715371437170313270 1 10 (135538463514766) box27686_27_gram2180 box27686_27_gram2181
private theorem box27686_27_gram2179_checked : box27686_27_gram2179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2178_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2179_run box27686_27_gram2179_left_eq box27686_27_gram2179_right_eq box27686_27_gram2180_checked box27686_27_gram2181_checked

private def box27686_27_gram2182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2178_right.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b661a5a621862186b996b898b661a596718261a62186217621984086b984a798b661a5817387a19671a6218621762186b998b661a59671a62186217621984084a761a5a273827381732173807387a182a19731a62132706175a27381732173914390437051503140317621327043a761a587a32173a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2182_run0 : Option (Grid 12) := box27686_27_gram2182_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2182_run0_eq : (box27686_27_gram2178_right.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b661a5a621862186b996b898b661a596718261a62186217621984086b984a798b661a5817387a19671a6218621762186b998b661a59671a62186217621984084a761a5a273827381732173807387a182a19731a62132706175a27381732173914390437051503140317621327043a761a587a32173a65376536352a3715371437170313270)) = box27686_27_gram2182_run0 := by decide +kernel

private def box27686_27_gram2182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2182_run0.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b661a5a621862186b996b898b661a596718261a62186217621984086b984a798b661a5817387a19671a6218621762186b998b661a59671a62186217621984084a761a5a273))).map Grid.toRows)
private def box27686_27_gram2182_run32 : Option (Grid 12) := box27686_27_gram2182_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2182_run32_eq : (box27686_27_gram2182_run0.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b661a5a621862186b996b898b661a596718261a62186217621984086b984a798b661a5817387a19671a6218621762186b998b661a59671a62186217621984084a761a5a273)) = box27686_27_gram2182_run32 := by decide +kernel

private def box27686_27_gram2182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2182_run32.bind (run row27686Orientation.signs 10 0x769196719761763163b996b8b39898b661a5a621))).map Grid.toRows)
private def box27686_27_gram2182_run64 : Option (Grid 12) := box27686_27_gram2182_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2182_run64_eq : (box27686_27_gram2182_run32.bind (run row27686Orientation.signs 10 0x769196719761763163b996b8b39898b661a5a621)) = box27686_27_gram2182_run64 := by decide +kernel

private theorem box27686_27_gram2182_run : box27686_27_gram2178_right.bind (run row27686Orientation.signs 74 0x769196719761763163b996b8b39898b661a5a621862186b996b898b661a596718261a62186217621984086b984a798b661a5817387a19671a6218621762186b998b661a59671a62186217621984084a761a5a273827381732173807387a182a19731a62132706175a27381732173914390437051503140317621327043a761a587a32173a65376536352a3715371437170313270) = box27686_27_gram2182_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x769196719761763163b996b8b39898b661a5a621862186b996b898b661a596718261a62186217621984086b984a798b661a5817387a19671a6218621762186b998b661a59671a62186217621984084a761a5a273827381732173807387a182a19731a62132706175a27381732173914390437051503140317621327043a761a587a32173a65376536352a3715371437170313270 box27686_27_gram2182_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x769196719761763163b996b8b39898b661a5a621862186b996b898b661a596718261a62186217621984086b984a798b661a5817387a19671a6218621762186b998b661a59671a62186217621984084a761a5a273 box27686_27_gram2182_run32_eq (box27686_27_gram2182_run64_eq))

def box27686_27_gram2182 : Tree 12 := .close 74 0x769196719761763163b996b8b39898b661a5a621862186b996b898b661a596718261a62186217621984086b984a798b661a5817387a19671a6218621762186b998b661a59671a62186217621984084a761a5a273827381732173807387a182a19731a62132706175a27381732173914390437051503140317621327043a761a587a32173a65376536352a3715371437170313270
private theorem box27686_27_gram2182_checked : box27686_27_gram2182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2178_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2182_run (by decide +kernel)

def box27686_27_gram2178 : Tree 12 := .split 15 0x70515273507370515031507363725371327043a787a175a1a471a3717031 3 7 (49972887551607) box27686_27_gram2179 box27686_27_gram2182
private theorem box27686_27_gram2178_checked : box27686_27_gram2178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2174_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2178_run box27686_27_gram2178_left_eq box27686_27_gram2178_right_eq box27686_27_gram2179_checked box27686_27_gram2182_checked

def box27686_27_gram2174 : Tree 12 := .split 1 0x87a1 1 7 (-61789466856046) box27686_27_gram2175 box27686_27_gram2178
private theorem box27686_27_gram2174_checked : box27686_27_gram2174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2166_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2174_run box27686_27_gram2174_left_eq box27686_27_gram2174_right_eq box27686_27_gram2175_checked box27686_27_gram2178_checked

def box27686_27_gram2166 : Tree 12 := .split 3 0x923032707031 1 10 (129890654105473) box27686_27_gram2167 box27686_27_gram2174
theorem box27686_27_gram2166_checked : box27686_27_gram2166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2165_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2166_run box27686_27_gram2166_left_eq box27686_27_gram2166_right_eq box27686_27_gram2167_checked box27686_27_gram2174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
