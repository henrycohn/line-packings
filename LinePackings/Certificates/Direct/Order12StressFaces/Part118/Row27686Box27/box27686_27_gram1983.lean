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
private def box27686_27_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1982_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_27_gram1983_run0 : Option (Grid 12) := box27686_27_gram1983_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1983_run0_eq : (box27686_27_gram1982_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_27_gram1983_run0 := by decide +kernel

private theorem box27686_27_gram1983_run : box27686_27_gram1982_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_27_gram1983_run0 :=
  box27686_27_gram1983_run0_eq

private def box27686_27_gram1983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1983_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram1983_left : Option (Grid 12) := box27686_27_gram1983_leftRows.map Grid.ofRows
private theorem box27686_27_gram1983_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1983_run0 0 0 1 10 (152481891742644) false = box27686_27_gram1983_left := by decide +kernel

private def box27686_27_gram1983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1983_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram1983_right : Option (Grid 12) := box27686_27_gram1983_rightRows.map Grid.ofRows
private theorem box27686_27_gram1983_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1983_run0 0 0 1 10 (152481891742644) true = box27686_27_gram1983_right := by decide +kernel

private theorem box27686_27_gram1984_run : box27686_27_gram1983_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1983_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1983_left

private def box27686_27_gram1984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1983_left 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1984_left : Option (Grid 12) := box27686_27_gram1984_leftRows.map Grid.ofRows
private theorem box27686_27_gram1984_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1983_left 0 0 1 7 (-84162388267941) false = box27686_27_gram1984_left := by decide +kernel

private def box27686_27_gram1984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1983_left 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1984_right : Option (Grid 12) := box27686_27_gram1984_rightRows.map Grid.ofRows
private theorem box27686_27_gram1984_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1983_left 0 0 1 7 (-84162388267941) true = box27686_27_gram1984_right := by decide +kernel

private def box27686_27_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1984_left.bind (run row27686Orientation.signs 14 0x984084a787a380a3a073a051a3414031507375a1a471637143717031))).map Grid.toRows)
private def box27686_27_gram1985_run0 : Option (Grid 12) := box27686_27_gram1985_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1985_run0_eq : (box27686_27_gram1984_left.bind (run row27686Orientation.signs 14 0x984084a787a380a3a073a051a3414031507375a1a471637143717031)) = box27686_27_gram1985_run0 := by decide +kernel

private theorem box27686_27_gram1985_run : box27686_27_gram1984_left.bind (run row27686Orientation.signs 14 0x984084a787a380a3a073a051a3414031507375a1a471637143717031) = box27686_27_gram1985_run0 :=
  box27686_27_gram1985_run0_eq

private def box27686_27_gram1985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1985_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram1985_left : Option (Grid 12) := box27686_27_gram1985_leftRows.map Grid.ofRows
private theorem box27686_27_gram1985_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1985_run0 0 0 3 7 (49972887551607) false = box27686_27_gram1985_left := by decide +kernel

private def box27686_27_gram1985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1985_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram1985_right : Option (Grid 12) := box27686_27_gram1985_rightRows.map Grid.ofRows
private theorem box27686_27_gram1985_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1985_run0 0 0 3 7 (49972887551607) true = box27686_27_gram1985_right := by decide +kernel

private def box27686_27_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1985_left.bind (run row27686Orientation.signs 11 0x403132a03270a9402173a07363725371437170313270))).map Grid.toRows)
private def box27686_27_gram1986_run0 : Option (Grid 12) := box27686_27_gram1986_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1986_run0_eq : (box27686_27_gram1985_left.bind (run row27686Orientation.signs 11 0x403132a03270a9402173a07363725371437170313270)) = box27686_27_gram1986_run0 := by decide +kernel

private theorem box27686_27_gram1986_run : box27686_27_gram1985_left.bind (run row27686Orientation.signs 11 0x403132a03270a9402173a07363725371437170313270) = box27686_27_gram1986_run0 :=
  box27686_27_gram1986_run0_eq

private def box27686_27_gram1986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1986_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram1986_left : Option (Grid 12) := box27686_27_gram1986_leftRows.map Grid.ofRows
private theorem box27686_27_gram1986_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1986_run0 0 0 1 10 (146834082333351) false = box27686_27_gram1986_left := by decide +kernel

private def box27686_27_gram1986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1986_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram1986_right : Option (Grid 12) := box27686_27_gram1986_rightRows.map Grid.ofRows
private theorem box27686_27_gram1986_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1986_run0 0 0 1 10 (146834082333351) true = box27686_27_gram1986_right := by decide +kernel

private def box27686_27_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1986_left.bind (run row27686Orientation.signs 32 0x98b698a396a36352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1987_run0 : Option (Grid 12) := box27686_27_gram1987_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1987_run0_eq : (box27686_27_gram1986_left.bind (run row27686Orientation.signs 32 0x98b698a396a36352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341)) = box27686_27_gram1987_run0 := by decide +kernel

private def box27686_27_gram1987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1987_run0.bind (run row27686Orientation.signs 8 0x98b698a396a36352a341a6218621a940))).map Grid.toRows)
private def box27686_27_gram1987_run32 : Option (Grid 12) := box27686_27_gram1987_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1987_run32_eq : (box27686_27_gram1987_run0.bind (run row27686Orientation.signs 8 0x98b698a396a36352a341a6218621a940)) = box27686_27_gram1987_run32 := by decide +kernel

private theorem box27686_27_gram1987_run : box27686_27_gram1986_left.bind (run row27686Orientation.signs 40 0x98b698a396a36352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341) = box27686_27_gram1987_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b698a396a36352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341 box27686_27_gram1987_run0_eq (box27686_27_gram1987_run32_eq)

def box27686_27_gram1987 : Tree 12 := .close 40 0x98b698a396a36352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_27_gram1987_checked : box27686_27_gram1987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1986_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1987_run (by decide +kernel)

private def box27686_27_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1986_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a9839873957363529571a341a621862132a09740914086b943a761a587a396a390a38193a9839873a273827352732173a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1988_run0 : Option (Grid 12) := box27686_27_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1988_run0_eq : (box27686_27_gram1986_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a9839873957363529571a341a621862132a09740914086b943a761a587a396a390a38193a9839873a273827352732173a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a182a1a471a051a341)) = box27686_27_gram1988_run0 := by decide +kernel

private def box27686_27_gram1988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1988_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696a5a9839873957363529571a341a621862132a09740914086b943a761a587a3))).map Grid.toRows)
private def box27686_27_gram1988_run32 : Option (Grid 12) := box27686_27_gram1988_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1988_run32_eq : (box27686_27_gram1988_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696a5a9839873957363529571a341a621862132a09740914086b943a761a587a3)) = box27686_27_gram1988_run32 := by decide +kernel

private theorem box27686_27_gram1988_run : box27686_27_gram1986_right.bind (run row27686Orientation.signs 52 0x63b996b8b39898b696a5a9839873957363529571a341a621862132a09740914086b943a761a587a396a390a38193a9839873a273827352732173a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a182a1a471a051a341) = box27686_27_gram1988_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b696a5a9839873957363529571a341a621862132a09740914086b943a761a587a396a390a38193a9839873a273827352732173a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a182a1a471a051a341 box27686_27_gram1988_run0_eq (box27686_27_gram1988_run32_eq)

def box27686_27_gram1988 : Tree 12 := .close 52 0x63b996b8b39898b696a5a9839873957363529571a341a621862132a09740914086b943a761a587a396a390a38193a9839873a273827352732173a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a182a1a471a051a341
private theorem box27686_27_gram1988_checked : box27686_27_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1986_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1988_run (by decide +kernel)

def box27686_27_gram1986 : Tree 12 := .split 11 0x403132a03270a9402173a07363725371437170313270 1 10 (146834082333351) box27686_27_gram1987 box27686_27_gram1988
private theorem box27686_27_gram1986_checked : box27686_27_gram1986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1985_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1986_run box27686_27_gram1986_left_eq box27686_27_gram1986_right_eq box27686_27_gram1987_checked box27686_27_gram1988_checked

private def box27686_27_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1985_right.bind (run row27686Orientation.signs 17 0xa94087939073974090739740403132a032702173a073637263715371437170313270))).map Grid.toRows)
private def box27686_27_gram1989_run0 : Option (Grid 12) := box27686_27_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1989_run0_eq : (box27686_27_gram1985_right.bind (run row27686Orientation.signs 17 0xa94087939073974090739740403132a032702173a073637263715371437170313270)) = box27686_27_gram1989_run0 := by decide +kernel

private theorem box27686_27_gram1989_run : box27686_27_gram1985_right.bind (run row27686Orientation.signs 17 0xa94087939073974090739740403132a032702173a073637263715371437170313270) = box27686_27_gram1989_run0 :=
  box27686_27_gram1989_run0_eq

private def box27686_27_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1989_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram1989_left : Option (Grid 12) := box27686_27_gram1989_leftRows.map Grid.ofRows
private theorem box27686_27_gram1989_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1989_run0 0 0 1 10 (146834082333351) false = box27686_27_gram1989_left := by decide +kernel

private def box27686_27_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1989_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram1989_right : Option (Grid 12) := box27686_27_gram1989_rightRows.map Grid.ofRows
private theorem box27686_27_gram1989_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1989_run0 0 0 1 10 (146834082333351) true = box27686_27_gram1989_right := by decide +kernel

private def box27686_27_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1989_left.bind (run row27686Orientation.signs 32 0x98b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1990_run0 : Option (Grid 12) := box27686_27_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1990_run0_eq : (box27686_27_gram1989_left.bind (run row27686Orientation.signs 32 0x98b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a390a3a9835273a07375a1a471a051a341)) = box27686_27_gram1990_run0 := by decide +kernel

private def box27686_27_gram1990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1990_run0.bind (run row27686Orientation.signs 13 0x98b698a396a3a9836352a341a621862132a021a0a94086b943a7))).map Grid.toRows)
private def box27686_27_gram1990_run32 : Option (Grid 12) := box27686_27_gram1990_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1990_run32_eq : (box27686_27_gram1990_run0.bind (run row27686Orientation.signs 13 0x98b698a396a3a9836352a341a621862132a021a0a94086b943a7)) = box27686_27_gram1990_run32 := by decide +kernel

private theorem box27686_27_gram1990_run : box27686_27_gram1989_left.bind (run row27686Orientation.signs 45 0x98b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a390a3a9835273a07375a1a471a051a341) = box27686_27_gram1990_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a390a3a9835273a07375a1a471a051a341 box27686_27_gram1990_run0_eq (box27686_27_gram1990_run32_eq)

def box27686_27_gram1990 : Tree 12 := .close 45 0x98b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_27_gram1990_checked : box27686_27_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1989_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1990_run (by decide +kernel)

private def box27686_27_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1989_right.bind (run row27686Orientation.signs 32 0x96b898b6967597a39873957395718621762121a0974086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a94043a7a67587a3a273527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1991_run0 : Option (Grid 12) := box27686_27_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1991_run0_eq : (box27686_27_gram1989_right.bind (run row27686Orientation.signs 32 0x96b898b6967597a39873957395718621762121a0974086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a94043a7a67587a3a273527375a182a1a471a051a341)) = box27686_27_gram1991_run0 := by decide +kernel

private def box27686_27_gram1991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1991_run0.bind (run row27686Orientation.signs 9 0x96b898b6967597a398739573957186217621))).map Grid.toRows)
private def box27686_27_gram1991_run32 : Option (Grid 12) := box27686_27_gram1991_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1991_run32_eq : (box27686_27_gram1991_run0.bind (run row27686Orientation.signs 9 0x96b898b6967597a398739573957186217621)) = box27686_27_gram1991_run32 := by decide +kernel

private theorem box27686_27_gram1991_run : box27686_27_gram1989_right.bind (run row27686Orientation.signs 41 0x96b898b6967597a39873957395718621762121a0974086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a94043a7a67587a3a273527375a182a1a471a051a341) = box27686_27_gram1991_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b6967597a39873957395718621762121a0974086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a94043a7a67587a3a273527375a182a1a471a051a341 box27686_27_gram1991_run0_eq (box27686_27_gram1991_run32_eq)

def box27686_27_gram1991 : Tree 12 := .close 41 0x96b898b6967597a39873957395718621762121a0974086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a94043a7a67587a3a273527375a182a1a471a051a341
private theorem box27686_27_gram1991_checked : box27686_27_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1989_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1991_run (by decide +kernel)

def box27686_27_gram1989 : Tree 12 := .split 17 0xa94087939073974090739740403132a032702173a073637263715371437170313270 1 10 (146834082333351) box27686_27_gram1990 box27686_27_gram1991
private theorem box27686_27_gram1989_checked : box27686_27_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1985_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1989_run box27686_27_gram1989_left_eq box27686_27_gram1989_right_eq box27686_27_gram1990_checked box27686_27_gram1991_checked

def box27686_27_gram1985 : Tree 12 := .split 14 0x984084a787a380a3a073a051a3414031507375a1a471637143717031 3 7 (49972887551607) box27686_27_gram1986 box27686_27_gram1989
private theorem box27686_27_gram1985_checked : box27686_27_gram1985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1984_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1985_run box27686_27_gram1985_left_eq box27686_27_gram1985_right_eq box27686_27_gram1986_checked box27686_27_gram1989_checked

private def box27686_27_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1984_right.bind (run row27686Orientation.signs 14 0xa34143a7a34143a7a341403143a7a34143a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1992_run0 : Option (Grid 12) := box27686_27_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1992_run0_eq : (box27686_27_gram1984_right.bind (run row27686Orientation.signs 14 0xa34143a7a34143a7a341403143a7a34143a7507375a1a471a3717031)) = box27686_27_gram1992_run0 := by decide +kernel

private theorem box27686_27_gram1992_run : box27686_27_gram1984_right.bind (run row27686Orientation.signs 14 0xa34143a7a34143a7a341403143a7a34143a7507375a1a471a3717031) = box27686_27_gram1992_run0 :=
  box27686_27_gram1992_run0_eq

private def box27686_27_gram1992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1992_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram1992_left : Option (Grid 12) := box27686_27_gram1992_leftRows.map Grid.ofRows
private theorem box27686_27_gram1992_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1992_run0 0 0 3 7 (49972887551607) false = box27686_27_gram1992_left := by decide +kernel

private def box27686_27_gram1992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1992_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram1992_right : Option (Grid 12) := box27686_27_gram1992_rightRows.map Grid.ofRows
private theorem box27686_27_gram1992_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1992_run0 0 0 3 7 (49972887551607) true = box27686_27_gram1992_right := by decide +kernel

private def box27686_27_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1992_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a392a381939873a273827387a19671a341a6217621a9409740914061a59143904376a24031a62143a761a581939873a62192a0a9409740914061a587a3a273a3414031a621984084a743a761a587a38493a27321738073a653914390436352a0519741a3415031403132709840914084a743a787a3527380736372537170313270))).map Grid.toRows)
private def box27686_27_gram1993_run0 : Option (Grid 12) := box27686_27_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1993_run0_eq : (box27686_27_gram1992_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a392a381939873a273827387a19671a341a6217621a9409740914061a59143904376a24031a62143a761a581939873a62192a0a9409740914061a587a3a273a3414031a621984084a743a761a587a38493a27321738073a653914390436352a0519741a3415031403132709840914084a743a787a3527380736372537170313270)) = box27686_27_gram1993_run0 := by decide +kernel

private def box27686_27_gram1993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1993_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a392a381939873a273827387a19671a341a6217621a9409740914061a59143904376a24031a62143a761a581939873a62192a0a9409740914061a587a3a273a341))).map Grid.toRows)
private def box27686_27_gram1993_run32 : Option (Grid 12) := box27686_27_gram1993_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1993_run32_eq : (box27686_27_gram1993_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a392a381939873a273827387a19671a341a6217621a9409740914061a59143904376a24031a62143a761a581939873a62192a0a9409740914061a587a3a273a341)) = box27686_27_gram1993_run32 := by decide +kernel

private def box27686_27_gram1993_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1993_run32.bind (run row27686Orientation.signs 18 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a3))).map Grid.toRows)
private def box27686_27_gram1993_run64 : Option (Grid 12) := box27686_27_gram1993_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1993_run64_eq : (box27686_27_gram1993_run32.bind (run row27686Orientation.signs 18 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a3)) = box27686_27_gram1993_run64 := by decide +kernel

private theorem box27686_27_gram1993_run : box27686_27_gram1992_left.bind (run row27686Orientation.signs 82 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a392a381939873a273827387a19671a341a6217621a9409740914061a59143904376a24031a62143a761a581939873a62192a0a9409740914061a587a3a273a3414031a621984084a743a761a587a38493a27321738073a653914390436352a0519741a3415031403132709840914084a743a787a3527380736372537170313270) = box27686_27_gram1993_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a392a381939873a273827387a19671a341a6217621a9409740914061a59143904376a24031a62143a761a581939873a62192a0a9409740914061a587a3a273a3414031a621984084a743a761a587a38493a27321738073a653914390436352a0519741a3415031403132709840914084a743a787a3527380736372537170313270 box27686_27_gram1993_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a392a381939873a273827387a19671a341a6217621a9409740914061a59143904376a24031a62143a761a581939873a62192a0a9409740914061a587a3a273a341 box27686_27_gram1993_run32_eq (box27686_27_gram1993_run64_eq))

def box27686_27_gram1993 : Tree 12 := .close 82 0x9762769196719761762196b898b661a5987391439671a6218621762186b943a761a587a392a381939873a273827387a19671a341a6217621a9409740914061a59143904376a24031a62143a761a581939873a62192a0a9409740914061a587a3a273a3414031a621984084a743a761a587a38493a27321738073a653914390436352a0519741a3415031403132709840914084a743a787a3527380736372537170313270
private theorem box27686_27_gram1993_checked : box27686_27_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1992_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1993_run (by decide +kernel)

private def box27686_27_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1992_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b943a761a587a38193987382739143904387a19671a3414031a62176219740914043a761a587a381939873a2739143904376a2a3414031a6219740914043a761a587a3a2739043a3414031a621984084a743a761a587a38493a27321738073a6536352a3413270984084a743a787a35273807390436372a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram1994_run0 : Option (Grid 12) := box27686_27_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1994_run0_eq : (box27686_27_gram1992_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b943a761a587a38193987382739143904387a19671a3414031a62176219740914043a761a587a381939873a2739143904376a2a3414031a6219740914043a761a587a3a2739043a3414031a621984084a743a761a587a38493a27321738073a6536352a3413270984084a743a787a35273807390436372a3715371437170313270)) = box27686_27_gram1994_run0 := by decide +kernel

private def box27686_27_gram1994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1994_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b943a761a587a38193987382739143904387a19671a3414031a62176219740914043a761a587a381939873a2739143904376a2a3414031a6219740914043a761a5))).map Grid.toRows)
private def box27686_27_gram1994_run32 : Option (Grid 12) := box27686_27_gram1994_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1994_run32_eq : (box27686_27_gram1994_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b943a761a587a38193987382739143904387a19671a3414031a62176219740914043a761a587a381939873a2739143904376a2a3414031a6219740914043a761a5)) = box27686_27_gram1994_run32 := by decide +kernel

private def box27686_27_gram1994_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1994_run32.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b9))).map Grid.toRows)
private def box27686_27_gram1994_run64 : Option (Grid 12) := box27686_27_gram1994_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1994_run64_eq : (box27686_27_gram1994_run32.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b9)) = box27686_27_gram1994_run64 := by decide +kernel

private theorem box27686_27_gram1994_run : box27686_27_gram1992_right.bind (run row27686Orientation.signs 88 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b943a761a587a38193987382739143904387a19671a3414031a62176219740914043a761a587a381939873a2739143904376a2a3414031a6219740914043a761a587a3a2739043a3414031a621984084a743a761a587a38493a27321738073a6536352a3413270984084a743a787a35273807390436372a3715371437170313270) = box27686_27_gram1994_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b943a761a587a38193987382739143904387a19671a3414031a62176219740914043a761a587a381939873a2739143904376a2a3414031a6219740914043a761a587a3a2739043a3414031a621984084a743a761a587a38493a27321738073a6536352a3413270984084a743a787a35273807390436372a3715371437170313270 box27686_27_gram1994_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b943a761a587a38193987382739143904387a19671a3414031a62176219740914043a761a587a381939873a2739143904376a2a3414031a6219740914043a761a5 box27686_27_gram1994_run32_eq (box27686_27_gram1994_run64_eq))

def box27686_27_gram1994 : Tree 12 := .close 88 0x63b996b8b39898b6967186217621632186b996b898b661a5819398738273914396718261a621862176219740914086b943a761a587a38193987382739143904387a19671a3414031a62176219740914043a761a587a381939873a2739143904376a2a3414031a6219740914043a761a587a3a2739043a3414031a621984084a743a761a587a38493a27321738073a6536352a3413270984084a743a787a35273807390436372a3715371437170313270
private theorem box27686_27_gram1994_checked : box27686_27_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1992_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1994_run (by decide +kernel)

def box27686_27_gram1992 : Tree 12 := .split 14 0xa34143a7a34143a7a341403143a7a34143a7507375a1a471a3717031 3 7 (49972887551607) box27686_27_gram1993 box27686_27_gram1994
private theorem box27686_27_gram1992_checked : box27686_27_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1984_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1992_run box27686_27_gram1992_left_eq box27686_27_gram1992_right_eq box27686_27_gram1993_checked box27686_27_gram1994_checked

def box27686_27_gram1984 : Tree 12 := .split 0 0x0 1 7 (-84162388267941) box27686_27_gram1985 box27686_27_gram1992
private theorem box27686_27_gram1984_checked : box27686_27_gram1984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1983_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1984_run box27686_27_gram1984_left_eq box27686_27_gram1984_right_eq box27686_27_gram1985_checked box27686_27_gram1992_checked

private def box27686_27_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1983_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341))).map Grid.toRows)
private def box27686_27_gram1995_run0 : Option (Grid 12) := box27686_27_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1995_run0_eq : (box27686_27_gram1983_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341)) = box27686_27_gram1995_run0 := by decide +kernel

private theorem box27686_27_gram1995_run : box27686_27_gram1983_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341) = box27686_27_gram1995_run0 :=
  box27686_27_gram1995_run0_eq

private def box27686_27_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1995_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1995_left : Option (Grid 12) := box27686_27_gram1995_leftRows.map Grid.ofRows
private theorem box27686_27_gram1995_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1995_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1995_left := by decide +kernel

private def box27686_27_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1995_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1995_right : Option (Grid 12) := box27686_27_gram1995_rightRows.map Grid.ofRows
private theorem box27686_27_gram1995_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1995_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1995_right := by decide +kernel

private def box27686_27_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1995_left.bind (run row27686Orientation.signs 19 0xa273a34132a043a7a2735371a051a3413270984084a743a7a6758073507375a1a47163717031))).map Grid.toRows)
private def box27686_27_gram1996_run0 : Option (Grid 12) := box27686_27_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1996_run0_eq : (box27686_27_gram1995_left.bind (run row27686Orientation.signs 19 0xa273a34132a043a7a2735371a051a3413270984084a743a7a6758073507375a1a47163717031)) = box27686_27_gram1996_run0 := by decide +kernel

private theorem box27686_27_gram1996_run : box27686_27_gram1995_left.bind (run row27686Orientation.signs 19 0xa273a34132a043a7a2735371a051a3413270984084a743a7a6758073507375a1a47163717031) = box27686_27_gram1996_run0 :=
  box27686_27_gram1996_run0_eq

private def box27686_27_gram1996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1996_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram1996_left : Option (Grid 12) := box27686_27_gram1996_leftRows.map Grid.ofRows
private theorem box27686_27_gram1996_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1996_run0 0 0 3 7 (49972887551607) false = box27686_27_gram1996_left := by decide +kernel

private def box27686_27_gram1996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1996_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram1996_right : Option (Grid 12) := box27686_27_gram1996_rightRows.map Grid.ofRows
private theorem box27686_27_gram1996_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1996_run0 0 0 3 7 (49972887551607) true = box27686_27_gram1996_right := by decide +kernel

private def box27686_27_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1996_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a59671a6218621762186b961a57692a62161a596a392a381939873a2738273a65391436352a9409740914087a390a3527321736372a341403132a03270a94043a7a0737031))).map Grid.toRows)
private def box27686_27_gram1997_run0 : Option (Grid 12) := box27686_27_gram1997_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1997_run0_eq : (box27686_27_gram1996_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a59671a6218621762186b961a57692a62161a596a392a381939873a2738273a65391436352a9409740914087a390a3527321736372a341403132a03270a94043a7a0737031)) = box27686_27_gram1997_run0 := by decide +kernel

private def box27686_27_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1997_run0.bind (run row27686Orientation.signs 8 0x98b69671862186b996b861a59671a621))).map Grid.toRows)
private def box27686_27_gram1997_run32 : Option (Grid 12) := box27686_27_gram1997_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1997_run32_eq : (box27686_27_gram1997_run0.bind (run row27686Orientation.signs 8 0x98b69671862186b996b861a59671a621)) = box27686_27_gram1997_run32 := by decide +kernel

private theorem box27686_27_gram1997_run : box27686_27_gram1996_left.bind (run row27686Orientation.signs 40 0x98b69671862186b996b861a59671a6218621762186b961a57692a62161a596a392a381939873a2738273a65391436352a9409740914087a390a3527321736372a341403132a03270a94043a7a0737031) = box27686_27_gram1997_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b69671862186b996b861a59671a6218621762186b961a57692a62161a596a392a381939873a2738273a65391436352a9409740914087a390a3527321736372a341403132a03270a94043a7a0737031 box27686_27_gram1997_run0_eq (box27686_27_gram1997_run32_eq)

def box27686_27_gram1997 : Tree 12 := .close 40 0x98b69671862186b996b861a59671a6218621762186b961a57692a62161a596a392a381939873a2738273a65391436352a9409740914087a390a3527321736372a341403132a03270a94043a7a0737031
private theorem box27686_27_gram1997_checked : box27686_27_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1996_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1997_run (by decide +kernel)

private def box27686_27_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1996_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a381939873a07396714031a62186217621a9409740914086b943a761a587a396a390a381939873a2738273217391436352a341a62132a0a9409740914043a761a587a3a27352732173a653765390436352a341403132a043a7a2735273a0736372637153713271703132a0))).map Grid.toRows)
private def box27686_27_gram1998_run0 : Option (Grid 12) := box27686_27_gram1998_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1998_run0_eq : (box27686_27_gram1996_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a381939873a07396714031a62186217621a9409740914086b943a761a587a396a390a381939873a2738273217391436352a341a62132a0a9409740914043a761a587a3a27352732173a653765390436352a341403132a043a7a2735273a0736372637153713271703132a0)) = box27686_27_gram1998_run0 := by decide +kernel

private def box27686_27_gram1998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1998_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a381939873a07396714031a62186217621a9409740914086b943a761a587a396a390a381939873a2738273))).map Grid.toRows)
private def box27686_27_gram1998_run32 : Option (Grid 12) := box27686_27_gram1998_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1998_run32_eq : (box27686_27_gram1998_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a381939873a07396714031a62186217621a9409740914086b943a761a587a396a390a381939873a2738273)) = box27686_27_gram1998_run32 := by decide +kernel

private def box27686_27_gram1998_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1998_run32.bind (run row27686Orientation.signs 4 0x63b8b39898b69873))).map Grid.toRows)
private def box27686_27_gram1998_run64 : Option (Grid 12) := box27686_27_gram1998_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1998_run64_eq : (box27686_27_gram1998_run32.bind (run row27686Orientation.signs 4 0x63b8b39898b69873)) = box27686_27_gram1998_run64 := by decide +kernel

private theorem box27686_27_gram1998_run : box27686_27_gram1996_right.bind (run row27686Orientation.signs 68 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a381939873a07396714031a62186217621a9409740914086b943a761a587a396a390a381939873a2738273217391436352a341a62132a0a9409740914043a761a587a3a27352732173a653765390436352a341403132a043a7a2735273a0736372637153713271703132a0) = box27686_27_gram1998_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a381939873a07396714031a62186217621a9409740914086b943a761a587a396a390a381939873a2738273217391436352a341a62132a0a9409740914043a761a587a3a27352732173a653765390436352a341403132a043a7a2735273a0736372637153713271703132a0 box27686_27_gram1998_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a381939873a07396714031a62186217621a9409740914086b943a761a587a396a390a381939873a2738273 box27686_27_gram1998_run32_eq (box27686_27_gram1998_run64_eq))

def box27686_27_gram1998 : Tree 12 := .close 68 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a381939873a07396714031a62186217621a9409740914086b943a761a587a396a390a381939873a2738273217391436352a341a62132a0a9409740914043a761a587a3a27352732173a653765390436352a341403132a043a7a2735273a0736372637153713271703132a0
private theorem box27686_27_gram1998_checked : box27686_27_gram1998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1996_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1998_run (by decide +kernel)

def box27686_27_gram1996 : Tree 12 := .split 19 0xa273a34132a043a7a2735371a051a3413270984084a743a7a6758073507375a1a47163717031 3 7 (49972887551607) box27686_27_gram1997 box27686_27_gram1998
private theorem box27686_27_gram1996_checked : box27686_27_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1995_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1996_run box27686_27_gram1996_left_eq box27686_27_gram1996_right_eq box27686_27_gram1997_checked box27686_27_gram1998_checked

private def box27686_27_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1995_right.bind (run row27686Orientation.signs 18 0xa34143a7a341984084a743a787a380a3a051a341a675507387a175a1a471637143717031))).map Grid.toRows)
private def box27686_27_gram1999_run0 : Option (Grid 12) := box27686_27_gram1999_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1999_run0_eq : (box27686_27_gram1995_right.bind (run row27686Orientation.signs 18 0xa34143a7a341984084a743a787a380a3a051a341a675507387a175a1a471637143717031)) = box27686_27_gram1999_run0 := by decide +kernel

private theorem box27686_27_gram1999_run : box27686_27_gram1995_right.bind (run row27686Orientation.signs 18 0xa34143a7a341984084a743a787a380a3a051a341a675507387a175a1a471637143717031) = box27686_27_gram1999_run0 :=
  box27686_27_gram1999_run0_eq

private def box27686_27_gram1999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1999_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram1999_left : Option (Grid 12) := box27686_27_gram1999_leftRows.map Grid.ofRows
private theorem box27686_27_gram1999_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1999_run0 0 0 3 7 (49972887551607) false = box27686_27_gram1999_left := by decide +kernel

private def box27686_27_gram1999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1999_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram1999_right : Option (Grid 12) := box27686_27_gram1999_rightRows.map Grid.ofRows
private theorem box27686_27_gram1999_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1999_run0 0 0 3 7 (49972887551607) true = box27686_27_gram1999_right := by decide +kernel

private def box27686_27_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1999_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a592a3987391439671a621862176219740914086b943a796a561a587a396a381939873a27382739143904376929571a3414031a62192a0a9409740914043a761a587a3a2732173a073a653914390436352a051a34150314031327043a752736372537170313270))).map Grid.toRows)
private def box27686_27_gram2000_run0 : Option (Grid 12) := box27686_27_gram2000_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2000_run0_eq : (box27686_27_gram1999_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a592a3987391439671a621862176219740914086b943a796a561a587a396a381939873a27382739143904376929571a3414031a62192a0a9409740914043a761a587a3a2732173a073a653914390436352a051a34150314031327043a752736372537170313270)) = box27686_27_gram2000_run0 := by decide +kernel

private def box27686_27_gram2000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2000_run0.bind (run row27686Orientation.signs 27 0x9762769196719761762196b898b661a592a3987391439671a621862176219740914086b943a796a561a587a396a381939873a2738273))).map Grid.toRows)
private def box27686_27_gram2000_run32 : Option (Grid 12) := box27686_27_gram2000_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2000_run32_eq : (box27686_27_gram2000_run0.bind (run row27686Orientation.signs 27 0x9762769196719761762196b898b661a592a3987391439671a621862176219740914086b943a796a561a587a396a381939873a2738273)) = box27686_27_gram2000_run32 := by decide +kernel

private theorem box27686_27_gram2000_run : box27686_27_gram1999_left.bind (run row27686Orientation.signs 59 0x9762769196719761762196b898b661a592a3987391439671a621862176219740914086b943a796a561a587a396a381939873a27382739143904376929571a3414031a62192a0a9409740914043a761a587a3a2732173a073a653914390436352a051a34150314031327043a752736372537170313270) = box27686_27_gram2000_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9762769196719761762196b898b661a592a3987391439671a621862176219740914086b943a796a561a587a396a381939873a27382739143904376929571a3414031a62192a0a9409740914043a761a587a3a2732173a073a653914390436352a051a34150314031327043a752736372537170313270 box27686_27_gram2000_run0_eq (box27686_27_gram2000_run32_eq)

def box27686_27_gram2000 : Tree 12 := .close 59 0x9762769196719761762196b898b661a592a3987391439671a621862176219740914086b943a796a561a587a396a381939873a27382739143904376929571a3414031a62192a0a9409740914043a761a587a3a2732173a073a653914390436352a051a34150314031327043a752736372537170313270
private theorem box27686_27_gram2000_checked : box27686_27_gram2000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1999_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2000_run (by decide +kernel)

private def box27686_27_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1999_right.bind (run row27686Orientation.signs 32 0x9873986363727691976186b963a996b898b661a59671a62186217621974086b996a561a58193987382739143904376929571a62192a0a940974043a761a587a396a3a2732173a073a653914390436352a341403132a03270a94043a75273a0736372537170313270))).map Grid.toRows)
private def box27686_27_gram2001_run0 : Option (Grid 12) := box27686_27_gram2001_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2001_run0_eq : (box27686_27_gram1999_right.bind (run row27686Orientation.signs 32 0x9873986363727691976186b963a996b898b661a59671a62186217621974086b996a561a58193987382739143904376929571a62192a0a940974043a761a587a396a3a2732173a073a653914390436352a341403132a03270a94043a75273a0736372537170313270)) = box27686_27_gram2001_run0 := by decide +kernel

private def box27686_27_gram2001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2001_run0.bind (run row27686Orientation.signs 20 0x9873986363727691976186b963a996b898b661a59671a62186217621974086b996a561a581939873))).map Grid.toRows)
private def box27686_27_gram2001_run32 : Option (Grid 12) := box27686_27_gram2001_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2001_run32_eq : (box27686_27_gram2001_run0.bind (run row27686Orientation.signs 20 0x9873986363727691976186b963a996b898b661a59671a62186217621974086b996a561a581939873)) = box27686_27_gram2001_run32 := by decide +kernel

private theorem box27686_27_gram2001_run : box27686_27_gram1999_right.bind (run row27686Orientation.signs 52 0x9873986363727691976186b963a996b898b661a59671a62186217621974086b996a561a58193987382739143904376929571a62192a0a940974043a761a587a396a3a2732173a073a653914390436352a341403132a03270a94043a75273a0736372537170313270) = box27686_27_gram2001_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x9873986363727691976186b963a996b898b661a59671a62186217621974086b996a561a58193987382739143904376929571a62192a0a940974043a761a587a396a3a2732173a073a653914390436352a341403132a03270a94043a75273a0736372537170313270 box27686_27_gram2001_run0_eq (box27686_27_gram2001_run32_eq)

def box27686_27_gram2001 : Tree 12 := .close 52 0x9873986363727691976186b963a996b898b661a59671a62186217621974086b996a561a58193987382739143904376929571a62192a0a940974043a761a587a396a3a2732173a073a653914390436352a341403132a03270a94043a75273a0736372537170313270
private theorem box27686_27_gram2001_checked : box27686_27_gram2001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1999_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2001_run (by decide +kernel)

def box27686_27_gram1999 : Tree 12 := .split 18 0xa34143a7a341984084a743a787a380a3a051a341a675507387a175a1a471637143717031 3 7 (49972887551607) box27686_27_gram2000 box27686_27_gram2001
private theorem box27686_27_gram1999_checked : box27686_27_gram1999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1995_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1999_run box27686_27_gram1999_left_eq box27686_27_gram1999_right_eq box27686_27_gram2000_checked box27686_27_gram2001_checked

def box27686_27_gram1995 : Tree 12 := .split 8 0x403143a787a3a34143a787a1a471a341 1 7 (-84162388267941) box27686_27_gram1996 box27686_27_gram1999
private theorem box27686_27_gram1995_checked : box27686_27_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1983_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1995_run box27686_27_gram1995_left_eq box27686_27_gram1995_right_eq box27686_27_gram1996_checked box27686_27_gram1999_checked

def box27686_27_gram1983 : Tree 12 := .split 3 0x923032707031 1 10 (152481891742644) box27686_27_gram1984 box27686_27_gram1995
theorem box27686_27_gram1983_checked : box27686_27_gram1983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1982_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1983_run box27686_27_gram1983_left_eq box27686_27_gram1983_right_eq box27686_27_gram1984_checked box27686_27_gram1995_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
