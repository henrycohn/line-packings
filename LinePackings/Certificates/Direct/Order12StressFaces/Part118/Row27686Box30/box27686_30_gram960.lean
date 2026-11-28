module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram948_right.bind (run row27686Orientation.signs 6 0x973132709143637143717031))).map Grid.toRows)
private def box27686_30_gram960_run0 : Option (Grid 12) := box27686_30_gram960_run0Rows.map Grid.ofRows
private theorem box27686_30_gram960_run0_eq : (box27686_30_gram948_right.bind (run row27686Orientation.signs 6 0x973132709143637143717031)) = box27686_30_gram960_run0 := by decide +kernel

private theorem box27686_30_gram960_run : box27686_30_gram948_right.bind (run row27686Orientation.signs 6 0x973132709143637143717031) = box27686_30_gram960_run0 :=
  box27686_30_gram960_run0_eq

private def box27686_30_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram960_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram960_left : Option (Grid 12) := box27686_30_gram960_leftRows.map Grid.ofRows
private theorem box27686_30_gram960_left_eq : splitChild? row27686Orientation.signs box27686_30_gram960_run0 0 0 1 10 (130499680364681) false = box27686_30_gram960_left := by decide +kernel

private def box27686_30_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram960_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram960_right : Option (Grid 12) := box27686_30_gram960_rightRows.map Grid.ofRows
private theorem box27686_30_gram960_right_eq : splitChild? row27686Orientation.signs box27686_30_gram960_run0 0 0 1 10 (130499680364681) true = box27686_30_gram960_right := by decide +kernel

private def box27686_30_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram960_left.bind (run row27686Orientation.signs 26 0x984063208493605287a1847170515031a940981087a352738173a073807350735371a34184a7a67587a387a175a1a471a371a341))).map Grid.toRows)
private def box27686_30_gram961_run0 : Option (Grid 12) := box27686_30_gram961_run0Rows.map Grid.ofRows
private theorem box27686_30_gram961_run0_eq : (box27686_30_gram960_left.bind (run row27686Orientation.signs 26 0x984063208493605287a1847170515031a940981087a352738173a073807350735371a34184a7a67587a387a175a1a471a371a341)) = box27686_30_gram961_run0 := by decide +kernel

private theorem box27686_30_gram961_run : box27686_30_gram960_left.bind (run row27686Orientation.signs 26 0x984063208493605287a1847170515031a940981087a352738173a073807350735371a34184a7a67587a387a175a1a471a371a341) = box27686_30_gram961_run0 :=
  box27686_30_gram961_run0_eq

private def box27686_30_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram961_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram961_left : Option (Grid 12) := box27686_30_gram961_leftRows.map Grid.ofRows
private theorem box27686_30_gram961_left_eq : splitChild? row27686Orientation.signs box27686_30_gram961_run0 0 0 3 7 (15942756206754) false = box27686_30_gram961_left := by decide +kernel

private def box27686_30_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram961_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram961_right : Option (Grid 12) := box27686_30_gram961_rightRows.map Grid.ofRows
private theorem box27686_30_gram961_right_eq : splitChild? row27686Orientation.signs box27686_30_gram961_run0 0 0 3 7 (15942756206754) true = box27686_30_gram961_right := by decide +kernel

private def box27686_30_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram961_left.bind (run row27686Orientation.signs 32 0x529696a5a69395626352957196b8862192a0a94098409740914086b996b861a596a392a390a39873a27382735273817321738073a653635296718471874186213270a940974061a587a390a3a98397838273527381732173a073a653765363527051a3414031327087a38493527350739143a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram962_run0 : Option (Grid 12) := box27686_30_gram962_run0Rows.map Grid.ofRows
private theorem box27686_30_gram962_run0_eq : (box27686_30_gram961_left.bind (run row27686Orientation.signs 32 0x529696a5a69395626352957196b8862192a0a94098409740914086b996b861a596a392a390a39873a27382735273817321738073a653635296718471874186213270a940974061a587a390a3a98397838273527381732173a073a653765363527051a3414031327087a38493527350739143a3715371437170313270)) = box27686_30_gram962_run0 := by decide +kernel

private def box27686_30_gram962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram962_run0.bind (run row27686Orientation.signs 30 0x529696a5a69395626352957196b8862192a0a94098409740914086b996b861a596a392a390a39873a27382735273817321738073a653635296718471))).map Grid.toRows)
private def box27686_30_gram962_run32 : Option (Grid 12) := box27686_30_gram962_run32Rows.map Grid.ofRows
private theorem box27686_30_gram962_run32_eq : (box27686_30_gram962_run0.bind (run row27686Orientation.signs 30 0x529696a5a69395626352957196b8862192a0a94098409740914086b996b861a596a392a390a39873a27382735273817321738073a653635296718471)) = box27686_30_gram962_run32 := by decide +kernel

private theorem box27686_30_gram962_run : box27686_30_gram961_left.bind (run row27686Orientation.signs 62 0x529696a5a69395626352957196b8862192a0a94098409740914086b996b861a596a392a390a39873a27382735273817321738073a653635296718471874186213270a940974061a587a390a3a98397838273527381732173a073a653765363527051a3414031327087a38493527350739143a3715371437170313270) = box27686_30_gram962_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x529696a5a69395626352957196b8862192a0a94098409740914086b996b861a596a392a390a39873a27382735273817321738073a653635296718471874186213270a940974061a587a390a3a98397838273527381732173a073a653765363527051a3414031327087a38493527350739143a3715371437170313270 box27686_30_gram962_run0_eq (box27686_30_gram962_run32_eq)

def box27686_30_gram962 : Tree 12 := .close 62 0x529696a5a69395626352957196b8862192a0a94098409740914086b996b861a596a392a390a39873a27382735273817321738073a653635296718471874186213270a940974061a587a390a3a98397838273527381732173a073a653765363527051a3414031327087a38493527350739143a3715371437170313270
private theorem box27686_30_gram962_checked : box27686_30_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram961_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram962_run (by decide +kernel)

private def box27686_30_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram961_right.bind (run row27686Orientation.signs 32 0x7632769196719761769063a960a996b861a5a68598a390a3987376926052a6218621a9409740914086b996b861a596a392a390a398738573a2738273527381732173a073a6536352967185717051874186213270a940974061a590a397838273527381732173a0735073a6537653635284717051874140313270a94087a390a38493a98352738173a07350739143a37163715371437170313270))).map Grid.toRows)
private def box27686_30_gram963_run0 : Option (Grid 12) := box27686_30_gram963_run0Rows.map Grid.ofRows
private theorem box27686_30_gram963_run0_eq : (box27686_30_gram961_right.bind (run row27686Orientation.signs 32 0x7632769196719761769063a960a996b861a5a68598a390a3987376926052a6218621a9409740914086b996b861a596a392a390a398738573a2738273527381732173a073a6536352967185717051874186213270a940974061a590a397838273527381732173a0735073a6537653635284717051874140313270a94087a390a38493a98352738173a07350739143a37163715371437170313270)) = box27686_30_gram963_run0 := by decide +kernel

private def box27686_30_gram963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram963_run0.bind (run row27686Orientation.signs 32 0x7632769196719761769063a960a996b861a5a68598a390a3987376926052a6218621a9409740914086b996b861a596a392a390a398738573a2738273527381732173a073a6536352967185717051874186213270a940974061a5))).map Grid.toRows)
private def box27686_30_gram963_run32 : Option (Grid 12) := box27686_30_gram963_run32Rows.map Grid.ofRows
private theorem box27686_30_gram963_run32_eq : (box27686_30_gram963_run0.bind (run row27686Orientation.signs 32 0x7632769196719761769063a960a996b861a5a68598a390a3987376926052a6218621a9409740914086b996b861a596a392a390a398738573a2738273527381732173a073a6536352967185717051874186213270a940974061a5)) = box27686_30_gram963_run32 := by decide +kernel

private def box27686_30_gram963_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram963_run32.bind (run row27686Orientation.signs 13 0x7632769196719761769063a960a996b861a5a68598a390a39873))).map Grid.toRows)
private def box27686_30_gram963_run64 : Option (Grid 12) := box27686_30_gram963_run64Rows.map Grid.ofRows
private theorem box27686_30_gram963_run64_eq : (box27686_30_gram963_run32.bind (run row27686Orientation.signs 13 0x7632769196719761769063a960a996b861a5a68598a390a39873)) = box27686_30_gram963_run64 := by decide +kernel

private theorem box27686_30_gram963_run : box27686_30_gram961_right.bind (run row27686Orientation.signs 77 0x7632769196719761769063a960a996b861a5a68598a390a3987376926052a6218621a9409740914086b996b861a596a392a390a398738573a2738273527381732173a073a6536352967185717051874186213270a940974061a590a397838273527381732173a0735073a6537653635284717051874140313270a94087a390a38493a98352738173a07350739143a37163715371437170313270) = box27686_30_gram963_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x7632769196719761769063a960a996b861a5a68598a390a3987376926052a6218621a9409740914086b996b861a596a392a390a398738573a2738273527381732173a073a6536352967185717051874186213270a940974061a590a397838273527381732173a0735073a6537653635284717051874140313270a94087a390a38493a98352738173a07350739143a37163715371437170313270 box27686_30_gram963_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x7632769196719761769063a960a996b861a5a68598a390a3987376926052a6218621a9409740914086b996b861a596a392a390a398738573a2738273527381732173a073a6536352967185717051874186213270a940974061a5 box27686_30_gram963_run32_eq (box27686_30_gram963_run64_eq))

def box27686_30_gram963 : Tree 12 := .close 77 0x7632769196719761769063a960a996b861a5a68598a390a3987376926052a6218621a9409740914086b996b861a596a392a390a398738573a2738273527381732173a073a6536352967185717051874186213270a940974061a590a397838273527381732173a0735073a6537653635284717051874140313270a94087a390a38493a98352738173a07350739143a37163715371437170313270
private theorem box27686_30_gram963_checked : box27686_30_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram961_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram963_run (by decide +kernel)

def box27686_30_gram961 : Tree 12 := .split 26 0x984063208493605287a1847170515031a940981087a352738173a073807350735371a34184a7a67587a387a175a1a471a371a341 3 7 (15942756206754) box27686_30_gram962 box27686_30_gram963
private theorem box27686_30_gram961_checked : box27686_30_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram960_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram961_run box27686_30_gram961_left_eq box27686_30_gram961_right_eq box27686_30_gram962_checked box27686_30_gram963_checked

private def box27686_30_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram960_right.bind (run row27686Orientation.signs 12 0x60525031527384715371a34184a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_30_gram964_run0 : Option (Grid 12) := box27686_30_gram964_run0Rows.map Grid.ofRows
private theorem box27686_30_gram964_run0_eq : (box27686_30_gram960_right.bind (run row27686Orientation.signs 12 0x60525031527384715371a34184a787a387a175a1a471a341)) = box27686_30_gram964_run0 := by decide +kernel

private theorem box27686_30_gram964_run : box27686_30_gram960_right.bind (run row27686Orientation.signs 12 0x60525031527384715371a34184a787a387a175a1a471a341) = box27686_30_gram964_run0 :=
  box27686_30_gram964_run0_eq

private def box27686_30_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram964_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram964_left : Option (Grid 12) := box27686_30_gram964_leftRows.map Grid.ofRows
private theorem box27686_30_gram964_left_eq : splitChild? row27686Orientation.signs box27686_30_gram964_run0 0 0 3 7 (15942756206754) false = box27686_30_gram964_left := by decide +kernel

private def box27686_30_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram964_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram964_right : Option (Grid 12) := box27686_30_gram964_rightRows.map Grid.ofRows
private theorem box27686_30_gram964_right_eq : splitChild? row27686Orientation.signs box27686_30_gram964_run0 0 0 3 7 (15942756206754) true = box27686_30_gram964_right := by decide +kernel

private def box27686_30_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram964_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62161a5a62161a5a62161a5a621984061a58493a273527321738073a6536352a341403132709840632087a352738073a371537143717031))).map Grid.toRows)
private def box27686_30_gram965_run0 : Option (Grid 12) := box27686_30_gram965_run0Rows.map Grid.ofRows
private theorem box27686_30_gram965_run0_eq : (box27686_30_gram964_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62161a5a62161a5a62161a5a621984061a58493a273527321738073a6536352a341403132709840632087a352738073a371537143717031)) = box27686_30_gram965_run0 := by decide +kernel

private theorem box27686_30_gram965_run : box27686_30_gram964_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62161a5a62161a5a62161a5a621984061a58493a273527321738073a6536352a341403132709840632087a352738073a371537143717031) = box27686_30_gram965_run0 :=
  box27686_30_gram965_run0_eq

private def box27686_30_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram965_run0 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram965_left : Option (Grid 12) := box27686_30_gram965_leftRows.map Grid.ofRows
private theorem box27686_30_gram965_left_eq : splitChild? row27686Orientation.signs box27686_30_gram965_run0 0 0 1 7 (-80399494131144) false = box27686_30_gram965_left := by decide +kernel

private def box27686_30_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram965_run0 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram965_right : Option (Grid 12) := box27686_30_gram965_rightRows.map Grid.ofRows
private theorem box27686_30_gram965_right_eq : splitChild? row27686Orientation.signs box27686_30_gram965_run0 0 0 1 7 (-80399494131144) true = box27686_30_gram965_right := by decide +kernel

private def box27686_30_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram965_left.bind (run row27686Orientation.signs 30 0x98b698739671862176219740914086b961a590a3987382738173217396714031a6213270a940974087a32173a073765391439043a371537143717031))).map Grid.toRows)
private def box27686_30_gram966_run0 : Option (Grid 12) := box27686_30_gram966_run0Rows.map Grid.ofRows
private theorem box27686_30_gram966_run0_eq : (box27686_30_gram965_left.bind (run row27686Orientation.signs 30 0x98b698739671862176219740914086b961a590a3987382738173217396714031a6213270a940974087a32173a073765391439043a371537143717031)) = box27686_30_gram966_run0 := by decide +kernel

private theorem box27686_30_gram966_run : box27686_30_gram965_left.bind (run row27686Orientation.signs 30 0x98b698739671862176219740914086b961a590a3987382738173217396714031a6213270a940974087a32173a073765391439043a371537143717031) = box27686_30_gram966_run0 :=
  box27686_30_gram966_run0_eq

def box27686_30_gram966 : Tree 12 := .close 30 0x98b698739671862176219740914086b961a590a3987382738173217396714031a6213270a940974087a32173a073765391439043a371537143717031
private theorem box27686_30_gram966_checked : box27686_30_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram965_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram966_run (by decide +kernel)

private def box27686_30_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram965_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696526352957153718621914086b961a592a390a39873a2738273527381732173967197414031a621762192a03270a940974061a587a32173a073765391439043635287a175a1a471a371537143717031a621))).map Grid.toRows)
private def box27686_30_gram967_run0 : Option (Grid 12) := box27686_30_gram967_run0Rows.map Grid.ofRows
private theorem box27686_30_gram967_run0_eq : (box27686_30_gram965_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696526352957153718621914086b961a592a390a39873a2738273527381732173967197414031a621762192a03270a940974061a587a32173a073765391439043635287a175a1a471a371537143717031a621)) = box27686_30_gram967_run0 := by decide +kernel

private def box27686_30_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram967_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b696526352957153718621914086b961a592a3))).map Grid.toRows)
private def box27686_30_gram967_run32 : Option (Grid 12) := box27686_30_gram967_run32Rows.map Grid.ofRows
private theorem box27686_30_gram967_run32_eq : (box27686_30_gram967_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b696526352957153718621914086b961a592a3)) = box27686_30_gram967_run32 := by decide +kernel

private theorem box27686_30_gram967_run : box27686_30_gram965_right.bind (run row27686Orientation.signs 44 0x63b8b39898b696526352957153718621914086b961a592a390a39873a2738273527381732173967197414031a621762192a03270a940974061a587a32173a073765391439043635287a175a1a471a371537143717031a621) = box27686_30_gram967_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b696526352957153718621914086b961a592a390a39873a2738273527381732173967197414031a621762192a03270a940974061a587a32173a073765391439043635287a175a1a471a371537143717031a621 box27686_30_gram967_run0_eq (box27686_30_gram967_run32_eq)

def box27686_30_gram967 : Tree 12 := .close 44 0x63b8b39898b696526352957153718621914086b961a592a390a39873a2738273527381732173967197414031a621762192a03270a940974061a587a32173a073765391439043635287a175a1a471a371537143717031a621
private theorem box27686_30_gram967_checked : box27686_30_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram965_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram967_run (by decide +kernel)

def box27686_30_gram965 : Tree 12 := .split 31 0x61a5a62161a5a62161a5a62161a5a62161a5a621984061a58493a273527321738073a6536352a341403132709840632087a352738073a371537143717031 1 7 (-80399494131144) box27686_30_gram966 box27686_30_gram967
private theorem box27686_30_gram965_checked : box27686_30_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram964_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram965_run box27686_30_gram965_left_eq box27686_30_gram965_right_eq box27686_30_gram966_checked box27686_30_gram967_checked

private def box27686_30_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram964_right.bind (run row27686Orientation.signs 32 0x61a5a62161a576a2a62161a5a62161a5a621a94061a590a39873a621a940974061a590a3a62161a5a62161a582a1a621a940984061a590a38493a983a273827321738073a6536352847140313270a9409840632087a35273a07380739143a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram968_run0 : Option (Grid 12) := box27686_30_gram968_run0Rows.map Grid.ofRows
private theorem box27686_30_gram968_run0_eq : (box27686_30_gram964_right.bind (run row27686Orientation.signs 32 0x61a5a62161a576a2a62161a5a62161a5a621a94061a590a39873a621a940974061a590a3a62161a5a62161a582a1a621a940984061a590a38493a983a273827321738073a6536352847140313270a9409840632087a35273a07380739143a3715371437170313270)) = box27686_30_gram968_run0 := by decide +kernel

private def box27686_30_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram968_run0.bind (run row27686Orientation.signs 20 0x61a5a62161a576a2a62161a5a62161a5a621a94061a590a39873a621a940974061a590a3a62161a5))).map Grid.toRows)
private def box27686_30_gram968_run32 : Option (Grid 12) := box27686_30_gram968_run32Rows.map Grid.ofRows
private theorem box27686_30_gram968_run32_eq : (box27686_30_gram968_run0.bind (run row27686Orientation.signs 20 0x61a5a62161a576a2a62161a5a62161a5a621a94061a590a39873a621a940974061a590a3a62161a5)) = box27686_30_gram968_run32 := by decide +kernel

private theorem box27686_30_gram968_run : box27686_30_gram964_right.bind (run row27686Orientation.signs 52 0x61a5a62161a576a2a62161a5a62161a5a621a94061a590a39873a621a940974061a590a3a62161a5a62161a582a1a621a940984061a590a38493a983a273827321738073a6536352847140313270a9409840632087a35273a07380739143a3715371437170313270) = box27686_30_gram968_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61a5a62161a576a2a62161a5a62161a5a621a94061a590a39873a621a940974061a590a3a62161a5a62161a582a1a621a940984061a590a38493a983a273827321738073a6536352847140313270a9409840632087a35273a07380739143a3715371437170313270 box27686_30_gram968_run0_eq (box27686_30_gram968_run32_eq)

private def box27686_30_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram968_run32 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram968_left : Option (Grid 12) := box27686_30_gram968_leftRows.map Grid.ofRows
private theorem box27686_30_gram968_left_eq : splitChild? row27686Orientation.signs box27686_30_gram968_run32 0 0 1 7 (-80399494131144) false = box27686_30_gram968_left := by decide +kernel

private def box27686_30_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram968_run32 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram968_right : Option (Grid 12) := box27686_30_gram968_rightRows.map Grid.ofRows
private theorem box27686_30_gram968_right_eq : splitChild? row27686Orientation.signs box27686_30_gram968_run32 0 0 1 7 (-80399494131144) true = box27686_30_gram968_right := by decide +kernel

private def box27686_30_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram968_left.bind (run row27686Orientation.signs 32 0x817381628732826186b996b861a587a382a39873a273827381732173967197418741a341a62186217621827032709740914084a761a587a390a380a38493a983a2732173a07380739143a471a37143717031a621))).map Grid.toRows)
private def box27686_30_gram969_run0 : Option (Grid 12) := box27686_30_gram969_run0Rows.map Grid.ofRows
private theorem box27686_30_gram969_run0_eq : (box27686_30_gram968_left.bind (run row27686Orientation.signs 32 0x817381628732826186b996b861a587a382a39873a273827381732173967197418741a341a62186217621827032709740914084a761a587a390a380a38493a983a2732173a07380739143a471a37143717031a621)) = box27686_30_gram969_run0 := by decide +kernel

private def box27686_30_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram969_run0.bind (run row27686Orientation.signs 10 0x817381628732826186b996b861a587a382a39873))).map Grid.toRows)
private def box27686_30_gram969_run32 : Option (Grid 12) := box27686_30_gram969_run32Rows.map Grid.ofRows
private theorem box27686_30_gram969_run32_eq : (box27686_30_gram969_run0.bind (run row27686Orientation.signs 10 0x817381628732826186b996b861a587a382a39873)) = box27686_30_gram969_run32 := by decide +kernel

private theorem box27686_30_gram969_run : box27686_30_gram968_left.bind (run row27686Orientation.signs 42 0x817381628732826186b996b861a587a382a39873a273827381732173967197418741a341a62186217621827032709740914084a761a587a390a380a38493a983a2732173a07380739143a471a37143717031a621) = box27686_30_gram969_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x817381628732826186b996b861a587a382a39873a273827381732173967197418741a341a62186217621827032709740914084a761a587a390a380a38493a983a2732173a07380739143a471a37143717031a621 box27686_30_gram969_run0_eq (box27686_30_gram969_run32_eq)

def box27686_30_gram969 : Tree 12 := .close 42 0x817381628732826186b996b861a587a382a39873a273827381732173967197418741a341a62186217621827032709740914084a761a587a390a380a38493a983a2732173a07380739143a471a37143717031a621
private theorem box27686_30_gram969_checked : box27686_30_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram968_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram969_run (by decide +kernel)

private def box27686_30_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram968_right.bind (run row27686Orientation.signs 32 0x218661a582a3a2738173a382618287328261a62186b996b861a59873a2738273817321739671a6218621762182703270974086b987a390a380a3a983a273827381732173a0738073914387a19671a371437170317621))).map Grid.toRows)
private def box27686_30_gram970_run0 : Option (Grid 12) := box27686_30_gram970_run0Rows.map Grid.ofRows
private theorem box27686_30_gram970_run0_eq : (box27686_30_gram968_right.bind (run row27686Orientation.signs 32 0x218661a582a3a2738173a382618287328261a62186b996b861a59873a2738273817321739671a6218621762182703270974086b987a390a380a3a983a273827381732173a0738073914387a19671a371437170317621)) = box27686_30_gram970_run0 := by decide +kernel

private def box27686_30_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram970_run0.bind (run row27686Orientation.signs 11 0x218661a582a3a2738173a382618287328261a62186b9))).map Grid.toRows)
private def box27686_30_gram970_run32 : Option (Grid 12) := box27686_30_gram970_run32Rows.map Grid.ofRows
private theorem box27686_30_gram970_run32_eq : (box27686_30_gram970_run0.bind (run row27686Orientation.signs 11 0x218661a582a3a2738173a382618287328261a62186b9)) = box27686_30_gram970_run32 := by decide +kernel

private theorem box27686_30_gram970_run : box27686_30_gram968_right.bind (run row27686Orientation.signs 43 0x218661a582a3a2738173a382618287328261a62186b996b861a59873a2738273817321739671a6218621762182703270974086b987a390a380a3a983a273827381732173a0738073914387a19671a371437170317621) = box27686_30_gram970_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x218661a582a3a2738173a382618287328261a62186b996b861a59873a2738273817321739671a6218621762182703270974086b987a390a380a3a983a273827381732173a0738073914387a19671a371437170317621 box27686_30_gram970_run0_eq (box27686_30_gram970_run32_eq)

def box27686_30_gram970 : Tree 12 := .close 43 0x218661a582a3a2738173a382618287328261a62186b996b861a59873a2738273817321739671a6218621762182703270974086b987a390a380a3a983a273827381732173a0738073914387a19671a371437170317621
private theorem box27686_30_gram970_checked : box27686_30_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram968_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram970_run (by decide +kernel)

def box27686_30_gram968 : Tree 12 := .split 52 0x61a5a62161a576a2a62161a5a62161a5a621a94061a590a39873a621a940974061a590a3a62161a5a62161a582a1a621a940984061a590a38493a983a273827321738073a6536352847140313270a9409840632087a35273a07380739143a3715371437170313270 1 7 (-80399494131144) box27686_30_gram969 box27686_30_gram970
private theorem box27686_30_gram968_checked : box27686_30_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram964_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram968_run box27686_30_gram968_left_eq box27686_30_gram968_right_eq box27686_30_gram969_checked box27686_30_gram970_checked

def box27686_30_gram964 : Tree 12 := .split 12 0x60525031527384715371a34184a787a387a175a1a471a341 3 7 (15942756206754) box27686_30_gram965 box27686_30_gram968
private theorem box27686_30_gram964_checked : box27686_30_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram960_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram964_run box27686_30_gram964_left_eq box27686_30_gram964_right_eq box27686_30_gram965_checked box27686_30_gram968_checked

def box27686_30_gram960 : Tree 12 := .split 6 0x973132709143637143717031 1 10 (130499680364681) box27686_30_gram961 box27686_30_gram964
theorem box27686_30_gram960_checked : box27686_30_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram948_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram960_run box27686_30_gram960_left_eq box27686_30_gram960_right_eq box27686_30_gram961_checked box27686_30_gram964_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
