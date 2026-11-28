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
private def box27686_30_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram797_left.bind (run row27686Orientation.signs 7 0x5031327087a3a371537143717031))).map Grid.toRows)
private def box27686_30_gram798_run0 : Option (Grid 12) := box27686_30_gram798_run0Rows.map Grid.ofRows
private theorem box27686_30_gram798_run0_eq : (box27686_30_gram797_left.bind (run row27686Orientation.signs 7 0x5031327087a3a371537143717031)) = box27686_30_gram798_run0 := by decide +kernel

private theorem box27686_30_gram798_run : box27686_30_gram797_left.bind (run row27686Orientation.signs 7 0x5031327087a3a371537143717031) = box27686_30_gram798_run0 :=
  box27686_30_gram798_run0_eq

private def box27686_30_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram798_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram798_left : Option (Grid 12) := box27686_30_gram798_leftRows.map Grid.ofRows
private theorem box27686_30_gram798_left_eq : splitChild? row27686Orientation.signs box27686_30_gram798_run0 0 0 1 10 (130499680364681) false = box27686_30_gram798_left := by decide +kernel

private def box27686_30_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram798_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram798_right : Option (Grid 12) := box27686_30_gram798_rightRows.map Grid.ofRows
private theorem box27686_30_gram798_right_eq : splitChild? row27686Orientation.signs box27686_30_gram798_run0 0 0 1 10 (130499680364681) true = box27686_30_gram798_right := by decide +kernel

private def box27686_30_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram798_left.bind (run row27686Orientation.signs 29 0xa940a983a05198408493984084939840632080735073605284717051503187a38493527350739853954354715371a341847387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram799_run0 : Option (Grid 12) := box27686_30_gram799_run0Rows.map Grid.ofRows
private theorem box27686_30_gram799_run0_eq : (box27686_30_gram798_left.bind (run row27686Orientation.signs 29 0xa940a983a05198408493984084939840632080735073605284717051503187a38493527350739853954354715371a341847387a175a1a471a371)) = box27686_30_gram799_run0 := by decide +kernel

private theorem box27686_30_gram799_run : box27686_30_gram798_left.bind (run row27686Orientation.signs 29 0xa940a983a05198408493984084939840632080735073605284717051503187a38493527350739853954354715371a341847387a175a1a471a371) = box27686_30_gram799_run0 :=
  box27686_30_gram799_run0_eq

private def box27686_30_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram799_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram799_left : Option (Grid 12) := box27686_30_gram799_leftRows.map Grid.ofRows
private theorem box27686_30_gram799_left_eq : splitChild? row27686Orientation.signs box27686_30_gram799_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram799_left := by decide +kernel

private def box27686_30_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram799_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram799_right : Option (Grid 12) := box27686_30_gram799_rightRows.map Grid.ofRows
private theorem box27686_30_gram799_right_eq : splitChild? row27686Orientation.signs box27686_30_gram799_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram799_right := by decide +kernel

private def box27686_30_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram799_left.bind (run row27686Orientation.signs 32 0x76329670a675987376536072635260527632974090a38493a9835273765363529731503140313270a940984087a390a380a35273a07380739143a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram800_run0 : Option (Grid 12) := box27686_30_gram800_run0Rows.map Grid.ofRows
private theorem box27686_30_gram800_run0_eq : (box27686_30_gram799_left.bind (run row27686Orientation.signs 32 0x76329670a675987376536072635260527632974090a38493a9835273765363529731503140313270a940984087a390a380a35273a07380739143a3715371437170313270)) = box27686_30_gram800_run0 := by decide +kernel

private def box27686_30_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram800_run0.bind (run row27686Orientation.signs 2 0x76329670))).map Grid.toRows)
private def box27686_30_gram800_run32 : Option (Grid 12) := box27686_30_gram800_run32Rows.map Grid.ofRows
private theorem box27686_30_gram800_run32_eq : (box27686_30_gram800_run0.bind (run row27686Orientation.signs 2 0x76329670)) = box27686_30_gram800_run32 := by decide +kernel

private theorem box27686_30_gram800_run : box27686_30_gram799_left.bind (run row27686Orientation.signs 34 0x76329670a675987376536072635260527632974090a38493a9835273765363529731503140313270a940984087a390a380a35273a07380739143a3715371437170313270) = box27686_30_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x76329670a675987376536072635260527632974090a38493a9835273765363529731503140313270a940984087a390a380a35273a07380739143a3715371437170313270 box27686_30_gram800_run0_eq (box27686_30_gram800_run32_eq)

private def box27686_30_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram800_run32 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram800_left : Option (Grid 12) := box27686_30_gram800_leftRows.map Grid.ofRows
private theorem box27686_30_gram800_left_eq : splitChild? row27686Orientation.signs box27686_30_gram800_run32 0 0 1 7 (-91626854615042) false = box27686_30_gram800_left := by decide +kernel

private def box27686_30_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram800_run32 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram800_right : Option (Grid 12) := box27686_30_gram800_rightRows.map Grid.ofRows
private theorem box27686_30_gram800_right_eq : splitChild? row27686Orientation.signs box27686_30_gram800_run32 0 0 1 7 (-91626854615042) true = box27686_30_gram800_right := by decide +kernel

private def box27686_30_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram800_left.bind (run row27686Orientation.signs 32 0x98b696a5957498a397839873a65363525471537186213270a94086b961a5a67587a396a395a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031))).map Grid.toRows)
private def box27686_30_gram801_run0 : Option (Grid 12) := box27686_30_gram801_run0Rows.map Grid.ofRows
private theorem box27686_30_gram801_run0_eq : (box27686_30_gram800_left.bind (run row27686Orientation.signs 32 0x98b696a5957498a397839873a65363525471537186213270a94086b961a5a67587a396a395a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031)) = box27686_30_gram801_run0 := by decide +kernel

private def box27686_30_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram801_run0.bind (run row27686Orientation.signs 4 0x98b696a5957498a3))).map Grid.toRows)
private def box27686_30_gram801_run32 : Option (Grid 12) := box27686_30_gram801_run32Rows.map Grid.ofRows
private theorem box27686_30_gram801_run32_eq : (box27686_30_gram801_run0.bind (run row27686Orientation.signs 4 0x98b696a5957498a3)) = box27686_30_gram801_run32 := by decide +kernel

private theorem box27686_30_gram801_run : box27686_30_gram800_left.bind (run row27686Orientation.signs 36 0x98b696a5957498a397839873a65363525471537186213270a94086b961a5a67587a396a395a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031) = box27686_30_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b696a5957498a397839873a65363525471537186213270a94086b961a5a67587a396a395a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031 box27686_30_gram801_run0_eq (box27686_30_gram801_run32_eq)

def box27686_30_gram801 : Tree 12 := .close 36 0x98b696a5957498a397839873a65363525471537186213270a94086b961a5a67587a396a395a382a3a983a2738273527381732173a073a653635275a1a471a3716371537187417031
private theorem box27686_30_gram801_checked : box27686_30_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram801_run (by decide +kernel)

private def box27686_30_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram800_right.bind (run row27686Orientation.signs 32 0x76907680974086b960a996b896a5a675957498a396a3978398738073a65363526052763296a180415031403186213270a94061a587a395a382a390a38493a983a2738273527381732173a073a653635275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram802_run0 : Option (Grid 12) := box27686_30_gram802_run0Rows.map Grid.ofRows
private theorem box27686_30_gram802_run0_eq : (box27686_30_gram800_right.bind (run row27686Orientation.signs 32 0x76907680974086b960a996b896a5a675957498a396a3978398738073a65363526052763296a180415031403186213270a94061a587a395a382a390a38493a983a2738273527381732173a073a653635275a1a4715471a3716371537143717031)) = box27686_30_gram802_run0 := by decide +kernel

private def box27686_30_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram802_run0.bind (run row27686Orientation.signs 16 0x76907680974086b960a996b896a5a675957498a396a3978398738073a6536352))).map Grid.toRows)
private def box27686_30_gram802_run32 : Option (Grid 12) := box27686_30_gram802_run32Rows.map Grid.ofRows
private theorem box27686_30_gram802_run32_eq : (box27686_30_gram802_run0.bind (run row27686Orientation.signs 16 0x76907680974086b960a996b896a5a675957498a396a3978398738073a6536352)) = box27686_30_gram802_run32 := by decide +kernel

private theorem box27686_30_gram802_run : box27686_30_gram800_right.bind (run row27686Orientation.signs 48 0x76907680974086b960a996b896a5a675957498a396a3978398738073a65363526052763296a180415031403186213270a94061a587a395a382a390a38493a983a2738273527381732173a073a653635275a1a4715471a3716371537143717031) = box27686_30_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x76907680974086b960a996b896a5a675957498a396a3978398738073a65363526052763296a180415031403186213270a94061a587a395a382a390a38493a983a2738273527381732173a073a653635275a1a4715471a3716371537143717031 box27686_30_gram802_run0_eq (box27686_30_gram802_run32_eq)

def box27686_30_gram802 : Tree 12 := .close 48 0x76907680974086b960a996b896a5a675957498a396a3978398738073a65363526052763296a180415031403186213270a94061a587a395a382a390a38493a983a2738273527381732173a073a653635275a1a4715471a3716371537143717031
private theorem box27686_30_gram802_checked : box27686_30_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram802_run (by decide +kernel)

def box27686_30_gram800 : Tree 12 := .split 34 0x76329670a675987376536072635260527632974090a38493a9835273765363529731503140313270a940984087a390a380a35273a07380739143a3715371437170313270 1 7 (-91626854615042) box27686_30_gram801 box27686_30_gram802
private theorem box27686_30_gram800_checked : box27686_30_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram799_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram800_run box27686_30_gram800_left_eq box27686_30_gram800_right_eq box27686_30_gram801_checked box27686_30_gram802_checked

private def box27686_30_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram799_right.bind (run row27686Orientation.signs 32 0x967096b8a675b78387418621b39861a5987382738173a6537653635260528741a940974090a38493a98352738173217340313270a9409840b79497a387a390a380a3a073a37143717031))).map Grid.toRows)
private def box27686_30_gram803_run0 : Option (Grid 12) := box27686_30_gram803_run0Rows.map Grid.ofRows
private theorem box27686_30_gram803_run0_eq : (box27686_30_gram799_right.bind (run row27686Orientation.signs 32 0x967096b8a675b78387418621b39861a5987382738173a6537653635260528741a940974090a38493a98352738173217340313270a9409840b79497a387a390a380a3a073a37143717031)) = box27686_30_gram803_run0 := by decide +kernel

private def box27686_30_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram803_run0.bind (run row27686Orientation.signs 5 0x967096b8a675b7838741))).map Grid.toRows)
private def box27686_30_gram803_run32 : Option (Grid 12) := box27686_30_gram803_run32Rows.map Grid.ofRows
private theorem box27686_30_gram803_run32_eq : (box27686_30_gram803_run0.bind (run row27686Orientation.signs 5 0x967096b8a675b7838741)) = box27686_30_gram803_run32 := by decide +kernel

private theorem box27686_30_gram803_run : box27686_30_gram799_right.bind (run row27686Orientation.signs 37 0x967096b8a675b78387418621b39861a5987382738173a6537653635260528741a940974090a38493a98352738173217340313270a9409840b79497a387a390a380a3a073a37143717031) = box27686_30_gram803_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x967096b8a675b78387418621b39861a5987382738173a6537653635260528741a940974090a38493a98352738173217340313270a9409840b79497a387a390a380a3a073a37143717031 box27686_30_gram803_run0_eq (box27686_30_gram803_run32_eq)

private def box27686_30_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram803_run32 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram803_left : Option (Grid 12) := box27686_30_gram803_leftRows.map Grid.ofRows
private theorem box27686_30_gram803_left_eq : splitChild? row27686Orientation.signs box27686_30_gram803_run32 0 0 1 7 (-91626854615042) false = box27686_30_gram803_left := by decide +kernel

private def box27686_30_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram803_run32 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram803_right : Option (Grid 12) := box27686_30_gram803_rightRows.map Grid.ofRows
private theorem box27686_30_gram803_right_eq : splitChild? row27686Orientation.signs box27686_30_gram803_run32 0 0 1 7 (-91626854615042) true = box27686_30_gram803_right := by decide +kernel

private def box27686_30_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram803_left.bind (run row27686Orientation.signs 32 0x865285718261874186b985b996b8b59895b6529696a561a5a675957498a397a387a396a395a385a392a382a38493a983b5738573a2735273a653635275a185715471a371637153718741))).map Grid.toRows)
private def box27686_30_gram804_run0 : Option (Grid 12) := box27686_30_gram804_run0Rows.map Grid.ofRows
private theorem box27686_30_gram804_run0_eq : (box27686_30_gram803_left.bind (run row27686Orientation.signs 32 0x865285718261874186b985b996b8b59895b6529696a561a5a675957498a397a387a396a395a385a392a382a38493a983b5738573a2735273a653635275a185715471a371637153718741)) = box27686_30_gram804_run0 := by decide +kernel

private def box27686_30_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram804_run0.bind (run row27686Orientation.signs 5 0x865285718261874186b9))).map Grid.toRows)
private def box27686_30_gram804_run32 : Option (Grid 12) := box27686_30_gram804_run32Rows.map Grid.ofRows
private theorem box27686_30_gram804_run32_eq : (box27686_30_gram804_run0.bind (run row27686Orientation.signs 5 0x865285718261874186b9)) = box27686_30_gram804_run32 := by decide +kernel

private theorem box27686_30_gram804_run : box27686_30_gram803_left.bind (run row27686Orientation.signs 37 0x865285718261874186b985b996b8b59895b6529696a561a5a675957498a397a387a396a395a385a392a382a38493a983b5738573a2735273a653635275a185715471a371637153718741) = box27686_30_gram804_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x865285718261874186b985b996b8b59895b6529696a561a5a675957498a397a387a396a395a385a392a382a38493a983b5738573a2735273a653635275a185715471a371637153718741 box27686_30_gram804_run0_eq (box27686_30_gram804_run32_eq)

def box27686_30_gram804 : Tree 12 := .close 37 0x865285718261874186b985b996b8b59895b6529696a561a5a675957498a397a387a396a395a385a392a382a38493a983b5738573a2735273a653635275a185715471a371637153718741
private theorem box27686_30_gram804_checked : box27686_30_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram804_run (by decide +kernel)

private def box27686_30_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram803_right.bind (run row27686Orientation.signs 32 0x769396837683867376826352763282613270974086b963b996b8b39896a561a598a387a396a395a382a3a983a273527381732173a6539543635275a15471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram805_run0 : Option (Grid 12) := box27686_30_gram805_run0Rows.map Grid.ofRows
private theorem box27686_30_gram805_run0_eq : (box27686_30_gram803_right.bind (run row27686Orientation.signs 32 0x769396837683867376826352763282613270974086b963b996b8b39896a561a598a387a396a395a382a3a983a273527381732173a6539543635275a15471a3716371537143717031)) = box27686_30_gram805_run0 := by decide +kernel

private def box27686_30_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram805_run0.bind (run row27686Orientation.signs 4 0x7693968376838673))).map Grid.toRows)
private def box27686_30_gram805_run32 : Option (Grid 12) := box27686_30_gram805_run32Rows.map Grid.ofRows
private theorem box27686_30_gram805_run32_eq : (box27686_30_gram805_run0.bind (run row27686Orientation.signs 4 0x7693968376838673)) = box27686_30_gram805_run32 := by decide +kernel

private theorem box27686_30_gram805_run : box27686_30_gram803_right.bind (run row27686Orientation.signs 36 0x769396837683867376826352763282613270974086b963b996b8b39896a561a598a387a396a395a382a3a983a273527381732173a6539543635275a15471a3716371537143717031) = box27686_30_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x769396837683867376826352763282613270974086b963b996b8b39896a561a598a387a396a395a382a3a983a273527381732173a6539543635275a15471a3716371537143717031 box27686_30_gram805_run0_eq (box27686_30_gram805_run32_eq)

def box27686_30_gram805 : Tree 12 := .close 36 0x769396837683867376826352763282613270974086b963b996b8b39896a561a598a387a396a395a382a3a983a273527381732173a6539543635275a15471a3716371537143717031
private theorem box27686_30_gram805_checked : box27686_30_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram805_run (by decide +kernel)

def box27686_30_gram803 : Tree 12 := .split 37 0x967096b8a675b78387418621b39861a5987382738173a6537653635260528741a940974090a38493a98352738173217340313270a9409840b79497a387a390a380a3a073a37143717031 1 7 (-91626854615042) box27686_30_gram804 box27686_30_gram805
private theorem box27686_30_gram803_checked : box27686_30_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram799_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram803_run box27686_30_gram803_left_eq box27686_30_gram803_right_eq box27686_30_gram804_checked box27686_30_gram805_checked

def box27686_30_gram799 : Tree 12 := .split 29 0xa940a983a05198408493984084939840632080735073605284717051503187a38493527350739853954354715371a341847387a175a1a471a371 3 7 (-7520441791939) box27686_30_gram800 box27686_30_gram803
private theorem box27686_30_gram799_checked : box27686_30_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram798_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram799_run box27686_30_gram799_left_eq box27686_30_gram799_right_eq box27686_30_gram800_checked box27686_30_gram803_checked

private def box27686_30_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram798_right.bind (run row27686Orientation.signs 10 0x632098539543605285718473527375a154a1a471))).map Grid.toRows)
private def box27686_30_gram806_run0 : Option (Grid 12) := box27686_30_gram806_run0Rows.map Grid.ofRows
private theorem box27686_30_gram806_run0_eq : (box27686_30_gram798_right.bind (run row27686Orientation.signs 10 0x632098539543605285718473527375a154a1a471)) = box27686_30_gram806_run0 := by decide +kernel

private theorem box27686_30_gram806_run : box27686_30_gram798_right.bind (run row27686Orientation.signs 10 0x632098539543605285718473527375a154a1a471) = box27686_30_gram806_run0 :=
  box27686_30_gram806_run0_eq

private def box27686_30_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram806_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram806_left : Option (Grid 12) := box27686_30_gram806_leftRows.map Grid.ofRows
private theorem box27686_30_gram806_left_eq : splitChild? row27686Orientation.signs box27686_30_gram806_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram806_left := by decide +kernel

private def box27686_30_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram806_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram806_right : Option (Grid 12) := box27686_30_gram806_rightRows.map Grid.ofRows
private theorem box27686_30_gram806_right_eq : splitChild? row27686Orientation.signs box27686_30_gram806_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram806_right := by decide +kernel

private def box27686_30_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram806_left.bind (run row27686Orientation.signs 14 0xa940984084935273807384714031327087a375a3a073a37143717031))).map Grid.toRows)
private def box27686_30_gram807_run0 : Option (Grid 12) := box27686_30_gram807_run0Rows.map Grid.ofRows
private theorem box27686_30_gram807_run0_eq : (box27686_30_gram806_left.bind (run row27686Orientation.signs 14 0xa940984084935273807384714031327087a375a3a073a37143717031)) = box27686_30_gram807_run0 := by decide +kernel

private theorem box27686_30_gram807_run : box27686_30_gram806_left.bind (run row27686Orientation.signs 14 0xa940984084935273807384714031327087a375a3a073a37143717031) = box27686_30_gram807_run0 :=
  box27686_30_gram807_run0_eq

private def box27686_30_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram807_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram807_left : Option (Grid 12) := box27686_30_gram807_leftRows.map Grid.ofRows
private theorem box27686_30_gram807_left_eq : splitChild? row27686Orientation.signs box27686_30_gram807_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram807_left := by decide +kernel

private def box27686_30_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram807_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram807_right : Option (Grid 12) := box27686_30_gram807_rightRows.map Grid.ofRows
private theorem box27686_30_gram807_right_eq : splitChild? row27686Orientation.signs box27686_30_gram807_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram807_right := by decide +kernel

private def box27686_30_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram807_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a675987396737692635276328621632192a0a940974086b961a596a392a39873a2738273527381732173a65363529671537140313270a9409840974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram808_run0 : Option (Grid 12) := box27686_30_gram808_run0Rows.map Grid.ofRows
private theorem box27686_30_gram808_run0_eq : (box27686_30_gram807_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a675987396737692635276328621632192a0a940974086b961a596a392a39873a2738273527381732173a65363529671537140313270a9409840974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_30_gram808_run0 := by decide +kernel

private def box27686_30_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram808_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a675987396737692635276328621632192a0a940974086b961a596a392a39873a2738273))).map Grid.toRows)
private def box27686_30_gram808_run32 : Option (Grid 12) := box27686_30_gram808_run32Rows.map Grid.ofRows
private theorem box27686_30_gram808_run32_eq : (box27686_30_gram808_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a675987396737692635276328621632192a0a940974086b961a596a392a39873a2738273)) = box27686_30_gram808_run32 := by decide +kernel

private theorem box27686_30_gram808_run : box27686_30_gram807_left.bind (run row27686Orientation.signs 53 0x63a996b898b6a675987396737692635276328621632192a0a940974086b961a596a392a39873a2738273527381732173a65363529671537140313270a9409840974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_30_gram808_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63a996b898b6a675987396737692635276328621632192a0a940974086b961a596a392a39873a2738273527381732173a65363529671537140313270a9409840974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_30_gram808_run0_eq (box27686_30_gram808_run32_eq)

def box27686_30_gram808 : Tree 12 := .close 53 0x63a996b898b6a675987396737692635276328621632192a0a940974086b961a596a392a39873a2738273527381732173a65363529671537140313270a9409840974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_30_gram808_checked : box27686_30_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram807_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram808_run (by decide +kernel)

private def box27686_30_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram807_right.bind (run row27686Orientation.signs 32 0x9265957492a3a953975395629652529692a396739573a27352733270a9409740961061a575a390a3a65376536072635260527632547153717051503140313270a94097a375a390a3a9835273a073507376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram809_run0 : Option (Grid 12) := box27686_30_gram809_run0Rows.map Grid.ofRows
private theorem box27686_30_gram809_run0_eq : (box27686_30_gram807_right.bind (run row27686Orientation.signs 32 0x9265957492a3a953975395629652529692a396739573a27352733270a9409740961061a575a390a3a65376536072635260527632547153717051503140313270a94097a375a390a3a9835273a073507376539143635275a1a471a3716371537143717031)) = box27686_30_gram809_run0 := by decide +kernel

private def box27686_30_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram809_run0.bind (run row27686Orientation.signs 18 0x9265957492a3a953975395629652529692a396739573a27352733270a9409740961061a5))).map Grid.toRows)
private def box27686_30_gram809_run32 : Option (Grid 12) := box27686_30_gram809_run32Rows.map Grid.ofRows
private theorem box27686_30_gram809_run32_eq : (box27686_30_gram809_run0.bind (run row27686Orientation.signs 18 0x9265957492a3a953975395629652529692a396739573a27352733270a9409740961061a5)) = box27686_30_gram809_run32 := by decide +kernel

private theorem box27686_30_gram809_run : box27686_30_gram807_right.bind (run row27686Orientation.signs 50 0x9265957492a3a953975395629652529692a396739573a27352733270a9409740961061a575a390a3a65376536072635260527632547153717051503140313270a94097a375a390a3a9835273a073507376539143635275a1a471a3716371537143717031) = box27686_30_gram809_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x9265957492a3a953975395629652529692a396739573a27352733270a9409740961061a575a390a3a65376536072635260527632547153717051503140313270a94097a375a390a3a9835273a073507376539143635275a1a471a3716371537143717031 box27686_30_gram809_run0_eq (box27686_30_gram809_run32_eq)

def box27686_30_gram809 : Tree 12 := .close 50 0x9265957492a3a953975395629652529692a396739573a27352733270a9409740961061a575a390a3a65376536072635260527632547153717051503140313270a94097a375a390a3a9835273a073507376539143635275a1a471a3716371537143717031
private theorem box27686_30_gram809_checked : box27686_30_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram809_run (by decide +kernel)

def box27686_30_gram807 : Tree 12 := .split 14 0xa940984084935273807384714031327087a375a3a073a37143717031 1 7 (-91626854615042) box27686_30_gram808 box27686_30_gram809
private theorem box27686_30_gram807_checked : box27686_30_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram806_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram807_run box27686_30_gram807_left_eq box27686_30_gram807_right_eq box27686_30_gram808_checked box27686_30_gram809_checked

private def box27686_30_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram806_right.bind (run row27686Orientation.signs 13 0xa940984084935273807384714031327087a3a073a37143717031))).map Grid.toRows)
private def box27686_30_gram810_run0 : Option (Grid 12) := box27686_30_gram810_run0Rows.map Grid.ofRows
private theorem box27686_30_gram810_run0_eq : (box27686_30_gram806_right.bind (run row27686Orientation.signs 13 0xa940984084935273807384714031327087a3a073a37143717031)) = box27686_30_gram810_run0 := by decide +kernel

private theorem box27686_30_gram810_run : box27686_30_gram806_right.bind (run row27686Orientation.signs 13 0xa940984084935273807384714031327087a3a073a37143717031) = box27686_30_gram810_run0 :=
  box27686_30_gram810_run0_eq

private def box27686_30_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram810_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram810_left : Option (Grid 12) := box27686_30_gram810_leftRows.map Grid.ofRows
private theorem box27686_30_gram810_left_eq : splitChild? row27686Orientation.signs box27686_30_gram810_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram810_left := by decide +kernel

private def box27686_30_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram810_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram810_right : Option (Grid 12) := box27686_30_gram810_rightRows.map Grid.ofRows
private theorem box27686_30_gram810_right_eq : splitChild? row27686Orientation.signs box27686_30_gram810_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram810_right := by decide +kernel

private def box27686_30_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram810_left.bind (run row27686Orientation.signs 32 0x98b6968363525371862186b961a596a398738273527381732173a653635282a196713270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635275a1a371637153717031))).map Grid.toRows)
private def box27686_30_gram811_run0 : Option (Grid 12) := box27686_30_gram811_run0Rows.map Grid.ofRows
private theorem box27686_30_gram811_run0_eq : (box27686_30_gram810_left.bind (run row27686Orientation.signs 32 0x98b6968363525371862186b961a596a398738273527381732173a653635282a196713270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635275a1a371637153717031)) = box27686_30_gram811_run0 := by decide +kernel

private def box27686_30_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram811_run0.bind (run row27686Orientation.signs 8 0x98b6968363525371862186b961a596a3))).map Grid.toRows)
private def box27686_30_gram811_run32 : Option (Grid 12) := box27686_30_gram811_run32Rows.map Grid.ofRows
private theorem box27686_30_gram811_run32_eq : (box27686_30_gram811_run0.bind (run row27686Orientation.signs 8 0x98b6968363525371862186b961a596a3)) = box27686_30_gram811_run32 := by decide +kernel

private theorem box27686_30_gram811_run : box27686_30_gram810_left.bind (run row27686Orientation.signs 40 0x98b6968363525371862186b961a596a398738273527381732173a653635282a196713270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635275a1a371637153717031) = box27686_30_gram811_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6968363525371862186b961a596a398738273527381732173a653635282a196713270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635275a1a371637153717031 box27686_30_gram811_run0_eq (box27686_30_gram811_run32_eq)

def box27686_30_gram811 : Tree 12 := .close 40 0x98b6968363525371862186b961a596a398738273527381732173a653635282a196713270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635275a1a371637153717031
private theorem box27686_30_gram811_checked : box27686_30_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram810_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram811_run (by decide +kernel)

private def box27686_30_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram810_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598739652635276329571537196218621a9409740914086b961a596a392a39873a2738273527381732173a653635282a19671403192a03270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram812_run0 : Option (Grid 12) := box27686_30_gram812_run0Rows.map Grid.ofRows
private theorem box27686_30_gram812_run0_eq : (box27686_30_gram810_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598739652635276329571537196218621a9409740914086b961a596a392a39873a2738273527381732173a653635282a19671403192a03270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031)) = box27686_30_gram812_run0 := by decide +kernel

private def box27686_30_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram812_run0.bind (run row27686Orientation.signs 25 0x63a996b898b6a67598739652635276329571537196218621a9409740914086b961a596a392a39873a2738273527381732173))).map Grid.toRows)
private def box27686_30_gram812_run32 : Option (Grid 12) := box27686_30_gram812_run32Rows.map Grid.ofRows
private theorem box27686_30_gram812_run32_eq : (box27686_30_gram812_run0.bind (run row27686Orientation.signs 25 0x63a996b898b6a67598739652635276329571537196218621a9409740914086b961a596a392a39873a2738273527381732173)) = box27686_30_gram812_run32 := by decide +kernel

private theorem box27686_30_gram812_run : box27686_30_gram810_right.bind (run row27686Orientation.signs 57 0x63a996b898b6a67598739652635276329571537196218621a9409740914086b961a596a392a39873a2738273527381732173a653635282a19671403192a03270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031) = box27686_30_gram812_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63a996b898b6a67598739652635276329571537196218621a9409740914086b961a596a392a39873a2738273527381732173a653635282a19671403192a03270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031 box27686_30_gram812_run0_eq (box27686_30_gram812_run32_eq)

def box27686_30_gram812 : Tree 12 := .close 57 0x63a996b898b6a67598739652635276329571537196218621a9409740914086b961a596a392a39873a2738273527381732173a653635282a19671403192a03270a940974061a5a67597a387a375a390a3a983a27352732173a073a65376539143635287a175a1a471a3716371537143717031
private theorem box27686_30_gram812_checked : box27686_30_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram810_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram812_run (by decide +kernel)

def box27686_30_gram810 : Tree 12 := .split 13 0xa940984084935273807384714031327087a3a073a37143717031 1 7 (-91626854615042) box27686_30_gram811 box27686_30_gram812
private theorem box27686_30_gram810_checked : box27686_30_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram810_run box27686_30_gram810_left_eq box27686_30_gram810_right_eq box27686_30_gram811_checked box27686_30_gram812_checked

def box27686_30_gram806 : Tree 12 := .split 10 0x632098539543605285718473527375a154a1a471 3 7 (-7520441791939) box27686_30_gram807 box27686_30_gram810
private theorem box27686_30_gram806_checked : box27686_30_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram798_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram806_run box27686_30_gram806_left_eq box27686_30_gram806_right_eq box27686_30_gram807_checked box27686_30_gram810_checked

def box27686_30_gram798 : Tree 12 := .split 7 0x5031327087a3a371537143717031 1 10 (130499680364681) box27686_30_gram799 box27686_30_gram806
theorem box27686_30_gram798_checked : box27686_30_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram797_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram798_run box27686_30_gram798_left_eq box27686_30_gram798_right_eq box27686_30_gram799_checked box27686_30_gram806_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
