module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram578_right.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_22_gram594_run0 : Option (Grid 12) := box27686_22_gram594_run0Rows.map Grid.ofRows
private theorem box27686_22_gram594_run0_eq : (box27686_22_gram578_right.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_22_gram594_run0 := by decide +kernel

private theorem box27686_22_gram594_run : box27686_22_gram578_right.bind (run row27686Orientation.signs 2 0x43717031) = box27686_22_gram594_run0 :=
  box27686_22_gram594_run0_eq

private def box27686_22_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram594_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram594_left : Option (Grid 12) := box27686_22_gram594_leftRows.map Grid.ofRows
private theorem box27686_22_gram594_left_eq : splitChild? row27686Orientation.signs box27686_22_gram594_run0 0 0 1 10 (150992513048507) false = box27686_22_gram594_left := by decide +kernel

private def box27686_22_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram594_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram594_right : Option (Grid 12) := box27686_22_gram594_rightRows.map Grid.ofRows
private theorem box27686_22_gram594_right_eq : splitChild? row27686Orientation.signs box27686_22_gram594_run0 0 0 1 10 (150992513048507) true = box27686_22_gram594_right := by decide +kernel

private def box27686_22_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram594_left.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_22_gram595_run0 : Option (Grid 12) := box27686_22_gram595_run0Rows.map Grid.ofRows
private theorem box27686_22_gram595_run0_eq : (box27686_22_gram594_left.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_22_gram595_run0 := by decide +kernel

private theorem box27686_22_gram595_run : box27686_22_gram594_left.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_22_gram595_run0 :=
  box27686_22_gram595_run0_eq

private def box27686_22_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram595_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram595_left : Option (Grid 12) := box27686_22_gram595_leftRows.map Grid.ofRows
private theorem box27686_22_gram595_left_eq : splitChild? row27686Orientation.signs box27686_22_gram595_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram595_left := by decide +kernel

private def box27686_22_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram595_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram595_right : Option (Grid 12) := box27686_22_gram595_rightRows.map Grid.ofRows
private theorem box27686_22_gram595_right_eq : splitChild? row27686Orientation.signs box27686_22_gram595_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram595_right := by decide +kernel

private def box27686_22_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram595_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b7a8b265ba83b783b573b3a9b398b7839873a9409740b79497a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a34140313270a9409810a07380735073914375a1a47143717031))).map Grid.toRows)
private def box27686_22_gram596_run0 : Option (Grid 12) := box27686_22_gram596_run0Rows.map Grid.ofRows
private theorem box27686_22_gram596_run0_eq : (box27686_22_gram595_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b7a8b265ba83b783b573b3a9b398b7839873a9409740b79497a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a34140313270a9409810a07380735073914375a1a47143717031)) = box27686_22_gram596_run0 := by decide +kernel

private def box27686_22_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram596_run0.bind (run row27686Orientation.signs 18 0x52b6b2a3b573ba32b732b7a8b265ba83b783b573b3a9b398b7839873a9409740b79497a3))).map Grid.toRows)
private def box27686_22_gram596_run32 : Option (Grid 12) := box27686_22_gram596_run32Rows.map Grid.ofRows
private theorem box27686_22_gram596_run32_eq : (box27686_22_gram596_run0.bind (run row27686Orientation.signs 18 0x52b6b2a3b573ba32b732b7a8b265ba83b783b573b3a9b398b7839873a9409740b79497a3)) = box27686_22_gram596_run32 := by decide +kernel

private theorem box27686_22_gram596_run : box27686_22_gram595_left.bind (run row27686Orientation.signs 50 0x52b6b2a3b573ba32b732b7a8b265ba83b783b573b3a9b398b7839873a9409740b79497a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a34140313270a9409810a07380735073914375a1a47143717031) = box27686_22_gram596_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b2a3b573ba32b732b7a8b265ba83b783b573b3a9b398b7839873a9409740b79497a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a34140313270a9409810a07380735073914375a1a47143717031 box27686_22_gram596_run0_eq (box27686_22_gram596_run32_eq)

def box27686_22_gram596 : Tree 12 := .close 50 0x52b6b2a3b573ba32b732b7a8b265ba83b783b573b3a9b398b7839873a9409740b79497a390a38793a9839873a0515031a9409840974084a797a387a390a38493a983a27352735371a051a34140313270a9409810a07380735073914375a1a47143717031
private theorem box27686_22_gram596_checked : box27686_22_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram595_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram596_run (by decide +kernel)

private def box27686_22_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram595_right.bind (run row27686Orientation.signs 14 0xa94098408493a07384714031981084a78073914387a175a1a4714371))).map Grid.toRows)
private def box27686_22_gram597_run0 : Option (Grid 12) := box27686_22_gram597_run0Rows.map Grid.ofRows
private theorem box27686_22_gram597_run0_eq : (box27686_22_gram595_right.bind (run row27686Orientation.signs 14 0xa94098408493a07384714031981084a78073914387a175a1a4714371)) = box27686_22_gram597_run0 := by decide +kernel

private theorem box27686_22_gram597_run : box27686_22_gram595_right.bind (run row27686Orientation.signs 14 0xa94098408493a07384714031981084a78073914387a175a1a4714371) = box27686_22_gram597_run0 :=
  box27686_22_gram597_run0_eq

private def box27686_22_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram597_run0 0 0 3 7 (12497422710933) false).map Grid.toRows)
private def box27686_22_gram597_left : Option (Grid 12) := box27686_22_gram597_leftRows.map Grid.ofRows
private theorem box27686_22_gram597_left_eq : splitChild? row27686Orientation.signs box27686_22_gram597_run0 0 0 3 7 (12497422710933) false = box27686_22_gram597_left := by decide +kernel

private def box27686_22_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram597_run0 0 0 3 7 (12497422710933) true).map Grid.toRows)
private def box27686_22_gram597_right : Option (Grid 12) := box27686_22_gram597_rightRows.map Grid.ofRows
private theorem box27686_22_gram597_right_eq : splitChild? row27686Orientation.signs box27686_22_gram597_run0 0 0 3 7 (12497422710933) true = box27686_22_gram597_right := by decide +kernel

private def box27686_22_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram597_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967376928621632186b996b896a561a59671a621862161a576a26351a62161a5a62161a582738173a6218793987395736152a940974087a392a390a38793a983a273527391732173a34140313270a940974097a3a073a371537143717031))).map Grid.toRows)
private def box27686_22_gram598_run0 : Option (Grid 12) := box27686_22_gram598_run0Rows.map Grid.ofRows
private theorem box27686_22_gram598_run0_eq : (box27686_22_gram597_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967376928621632186b996b896a561a59671a621862161a576a26351a62161a5a62161a582738173a6218793987395736152a940974087a392a390a38793a983a273527391732173a34140313270a940974097a3a073a371537143717031)) = box27686_22_gram598_run0 := by decide +kernel

private def box27686_22_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram598_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6967376928621632186b996b896a561a59671a621862161a576a26351a621))).map Grid.toRows)
private def box27686_22_gram598_run32 : Option (Grid 12) := box27686_22_gram598_run32Rows.map Grid.ofRows
private theorem box27686_22_gram598_run32_eq : (box27686_22_gram598_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6967376928621632186b996b896a561a59671a621862161a576a26351a621)) = box27686_22_gram598_run32 := by decide +kernel

private theorem box27686_22_gram598_run : box27686_22_gram597_left.bind (run row27686Orientation.signs 50 0x63b8b39898b6967376928621632186b996b896a561a59671a621862161a576a26351a62161a5a62161a582738173a6218793987395736152a940974087a392a390a38793a983a273527391732173a34140313270a940974097a3a073a371537143717031) = box27686_22_gram598_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b6967376928621632186b996b896a561a59671a621862161a576a26351a62161a5a62161a582738173a6218793987395736152a940974087a392a390a38793a983a273527391732173a34140313270a940974097a3a073a371537143717031 box27686_22_gram598_run0_eq (box27686_22_gram598_run32_eq)

def box27686_22_gram598 : Tree 12 := .close 50 0x63b8b39898b6967376928621632186b996b896a561a59671a621862161a576a26351a62161a5a62161a582738173a6218793987395736152a940974087a392a390a38793a983a273527391732173a34140313270a940974097a3a073a371537143717031
private theorem box27686_22_gram598_checked : box27686_22_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram597_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram598_run (by decide +kernel)

private def box27686_22_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram597_right.bind (run row27686Orientation.signs 18 0xb39887939873a940974097a387a38793a983a0736372a34140313270974097a343717031))).map Grid.toRows)
private def box27686_22_gram599_run0 : Option (Grid 12) := box27686_22_gram599_run0Rows.map Grid.ofRows
private theorem box27686_22_gram599_run0_eq : (box27686_22_gram597_right.bind (run row27686Orientation.signs 18 0xb39887939873a940974097a387a38793a983a0736372a34140313270974097a343717031)) = box27686_22_gram599_run0 := by decide +kernel

private theorem box27686_22_gram599_run : box27686_22_gram597_right.bind (run row27686Orientation.signs 18 0xb39887939873a940974097a387a38793a983a0736372a34140313270974097a343717031) = box27686_22_gram599_run0 :=
  box27686_22_gram599_run0_eq

private def box27686_22_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram599_run0 0 0 1 7 (-99653018330750) false).map Grid.toRows)
private def box27686_22_gram599_left : Option (Grid 12) := box27686_22_gram599_leftRows.map Grid.ofRows
private theorem box27686_22_gram599_left_eq : splitChild? row27686Orientation.signs box27686_22_gram599_run0 0 0 1 7 (-99653018330750) false = box27686_22_gram599_left := by decide +kernel

private def box27686_22_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram599_run0 0 0 1 7 (-99653018330750) true).map Grid.toRows)
private def box27686_22_gram599_right : Option (Grid 12) := box27686_22_gram599_rightRows.map Grid.ofRows
private theorem box27686_22_gram599_right_eq : splitChild? row27686Orientation.signs box27686_22_gram599_run0 0 0 1 7 (-99653018330750) true = box27686_22_gram599_right := by decide +kernel

private def box27686_22_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram599_left.bind (run row27686Orientation.signs 14 0x93a8a9839873a341a940974087a390a3a983a073a471a37143717031))).map Grid.toRows)
private def box27686_22_gram600_run0 : Option (Grid 12) := box27686_22_gram600_run0Rows.map Grid.ofRows
private theorem box27686_22_gram600_run0_eq : (box27686_22_gram599_left.bind (run row27686Orientation.signs 14 0x93a8a9839873a341a940974087a390a3a983a073a471a37143717031)) = box27686_22_gram600_run0 := by decide +kernel

private theorem box27686_22_gram600_run : box27686_22_gram599_left.bind (run row27686Orientation.signs 14 0x93a8a9839873a341a940974087a390a3a983a073a471a37143717031) = box27686_22_gram600_run0 :=
  box27686_22_gram600_run0_eq

def box27686_22_gram600 : Tree 12 := .close 14 0x93a8a9839873a341a940974087a390a3a983a073a471a37143717031
private theorem box27686_22_gram600_checked : box27686_22_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram599_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram600_run (by decide +kernel)

private def box27686_22_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram599_right.bind (run row27686Orientation.signs 32 0x85b995b8b59895b696a3a9839873b5738573a653b79296726352957185715371a34192a03270a9409740a675b79497a387a392a390a3a983a2735273a073914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_22_gram601_run0 : Option (Grid 12) := box27686_22_gram601_run0Rows.map Grid.ofRows
private theorem box27686_22_gram601_run0_eq : (box27686_22_gram599_right.bind (run row27686Orientation.signs 32 0x85b995b8b59895b696a3a9839873b5738573a653b79296726352957185715371a34192a03270a9409740a675b79497a387a392a390a3a983a2735273a073914375a1a471a371637143717031)) = box27686_22_gram601_run0 := by decide +kernel

private def box27686_22_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram601_run0.bind (run row27686Orientation.signs 6 0x85b995b8b59895b696a3a983))).map Grid.toRows)
private def box27686_22_gram601_run32 : Option (Grid 12) := box27686_22_gram601_run32Rows.map Grid.ofRows
private theorem box27686_22_gram601_run32_eq : (box27686_22_gram601_run0.bind (run row27686Orientation.signs 6 0x85b995b8b59895b696a3a983)) = box27686_22_gram601_run32 := by decide +kernel

private theorem box27686_22_gram601_run : box27686_22_gram599_right.bind (run row27686Orientation.signs 38 0x85b995b8b59895b696a3a9839873b5738573a653b79296726352957185715371a34192a03270a9409740a675b79497a387a392a390a3a983a2735273a073914375a1a471a371637143717031) = box27686_22_gram601_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x85b995b8b59895b696a3a9839873b5738573a653b79296726352957185715371a34192a03270a9409740a675b79497a387a392a390a3a983a2735273a073914375a1a471a371637143717031 box27686_22_gram601_run0_eq (box27686_22_gram601_run32_eq)

def box27686_22_gram601 : Tree 12 := .close 38 0x85b995b8b59895b696a3a9839873b5738573a653b79296726352957185715371a34192a03270a9409740a675b79497a387a392a390a3a983a2735273a073914375a1a471a371637143717031
private theorem box27686_22_gram601_checked : box27686_22_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram599_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram601_run (by decide +kernel)

def box27686_22_gram599 : Tree 12 := .split 18 0xb39887939873a940974097a387a38793a983a0736372a34140313270974097a343717031 1 7 (-99653018330750) box27686_22_gram600 box27686_22_gram601
private theorem box27686_22_gram599_checked : box27686_22_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram599_run box27686_22_gram599_left_eq box27686_22_gram599_right_eq box27686_22_gram600_checked box27686_22_gram601_checked

def box27686_22_gram597 : Tree 12 := .split 14 0xa94098408493a07384714031981084a78073914387a175a1a4714371 3 7 (12497422710933) box27686_22_gram598 box27686_22_gram599
private theorem box27686_22_gram597_checked : box27686_22_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram595_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram597_run box27686_22_gram597_left_eq box27686_22_gram597_right_eq box27686_22_gram598_checked box27686_22_gram599_checked

def box27686_22_gram595 : Tree 12 := .split 2 0x87a3a341 1 7 (-105357406632723) box27686_22_gram596 box27686_22_gram597
private theorem box27686_22_gram595_checked : box27686_22_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram594_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram595_run box27686_22_gram595_left_eq box27686_22_gram595_right_eq box27686_22_gram596_checked box27686_22_gram597_checked

private def box27686_22_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram594_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a3a07387a1a471a341))).map Grid.toRows)
private def box27686_22_gram602_run0 : Option (Grid 12) := box27686_22_gram602_run0Rows.map Grid.ofRows
private theorem box27686_22_gram602_run0_eq : (box27686_22_gram594_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a3a07387a1a471a341)) = box27686_22_gram602_run0 := by decide +kernel

private theorem box27686_22_gram602_run : box27686_22_gram594_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a3a07387a1a471a341) = box27686_22_gram602_run0 :=
  box27686_22_gram602_run0_eq

private def box27686_22_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram602_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram602_left : Option (Grid 12) := box27686_22_gram602_leftRows.map Grid.ofRows
private theorem box27686_22_gram602_left_eq : splitChild? row27686Orientation.signs box27686_22_gram602_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram602_left := by decide +kernel

private def box27686_22_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram602_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram602_right : Option (Grid 12) := box27686_22_gram602_rightRows.map Grid.ofRows
private theorem box27686_22_gram602_right_eq : splitChild? row27686Orientation.signs box27686_22_gram602_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram602_right := by decide +kernel

private def box27686_22_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram602_left.bind (run row27686Orientation.signs 17 0x97409073a051974087a35371a3414031984084938073507375a1a471847143717031))).map Grid.toRows)
private def box27686_22_gram603_run0 : Option (Grid 12) := box27686_22_gram603_run0Rows.map Grid.ofRows
private theorem box27686_22_gram603_run0_eq : (box27686_22_gram602_left.bind (run row27686Orientation.signs 17 0x97409073a051974087a35371a3414031984084938073507375a1a471847143717031)) = box27686_22_gram603_run0 := by decide +kernel

private theorem box27686_22_gram603_run : box27686_22_gram602_left.bind (run row27686Orientation.signs 17 0x97409073a051974087a35371a3414031984084938073507375a1a471847143717031) = box27686_22_gram603_run0 :=
  box27686_22_gram603_run0_eq

private def box27686_22_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram603_run0 0 0 3 7 (12497422710933) false).map Grid.toRows)
private def box27686_22_gram603_left : Option (Grid 12) := box27686_22_gram603_leftRows.map Grid.ofRows
private theorem box27686_22_gram603_left_eq : splitChild? row27686Orientation.signs box27686_22_gram603_run0 0 0 3 7 (12497422710933) false = box27686_22_gram603_left := by decide +kernel

private def box27686_22_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram603_run0 0 0 3 7 (12497422710933) true).map Grid.toRows)
private def box27686_22_gram603_right : Option (Grid 12) := box27686_22_gram603_rightRows.map Grid.ofRows
private theorem box27686_22_gram603_right_eq : splitChild? row27686Orientation.signs box27686_22_gram603_run0 0 0 3 7 (12497422710933) true = box27686_22_gram603_right := by decide +kernel

private def box27686_22_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram603_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a39873b57382735273ba81b781a9409740b7a8b398b1988793b193ba839873a27391738173a073a341403132709740b39887a375a387939873907343717031))).map Grid.toRows)
private def box27686_22_gram604_run0 : Option (Grid 12) := box27686_22_gram604_run0Rows.map Grid.ofRows
private theorem box27686_22_gram604_run0_eq : (box27686_22_gram603_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a39873b57382735273ba81b781a9409740b7a8b398b1988793b193ba839873a27391738173a073a341403132709740b39887a375a387939873907343717031)) = box27686_22_gram604_run0 := by decide +kernel

private def box27686_22_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram604_run0.bind (run row27686Orientation.signs 9 0xb253b562b352b532b3a9a9b8b2a852b6b265))).map Grid.toRows)
private def box27686_22_gram604_run32 : Option (Grid 12) := box27686_22_gram604_run32Rows.map Grid.ofRows
private theorem box27686_22_gram604_run32_eq : (box27686_22_gram604_run0.bind (run row27686Orientation.signs 9 0xb253b562b352b532b3a9a9b8b2a852b6b265)) = box27686_22_gram604_run32 := by decide +kernel

private theorem box27686_22_gram604_run : box27686_22_gram603_left.bind (run row27686Orientation.signs 41 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a39873b57382735273ba81b781a9409740b7a8b398b1988793b193ba839873a27391738173a073a341403132709740b39887a375a387939873907343717031) = box27686_22_gram604_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a39873b57382735273ba81b781a9409740b7a8b398b1988793b193ba839873a27391738173a073a341403132709740b39887a375a387939873907343717031 box27686_22_gram604_run0_eq (box27686_22_gram604_run32_eq)

def box27686_22_gram604 : Tree 12 := .close 41 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a39873b57382735273ba81b781a9409740b7a8b398b1988793b193ba839873a27391738173a073a341403132709740b39887a375a387939873907343717031
private theorem box27686_22_gram604_checked : box27686_22_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram603_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram604_run (by decide +kernel)

private def box27686_22_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram603_right.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3b573ba32b732b781b7a8b398b198b1a5b2658793ba839873b573a2739740b7a8b398ba83b7839873527391739073a3415031403132709740b39887a387939873537143717031))).map Grid.toRows)
private def box27686_22_gram605_run0 : Option (Grid 12) := box27686_22_gram605_run0Rows.map Grid.ofRows
private theorem box27686_22_gram605_run0_eq : (box27686_22_gram603_right.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3b573ba32b732b781b7a8b398b198b1a5b2658793ba839873b573a2739740b7a8b398ba83b7839873527391739073a3415031403132709740b39887a387939873537143717031)) = box27686_22_gram605_run0 := by decide +kernel

private def box27686_22_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram605_run0.bind (run row27686Orientation.signs 7 0x7052753252b6b2a3b573ba32b732))).map Grid.toRows)
private def box27686_22_gram605_run32 : Option (Grid 12) := box27686_22_gram605_run32Rows.map Grid.ofRows
private theorem box27686_22_gram605_run32_eq : (box27686_22_gram605_run0.bind (run row27686Orientation.signs 7 0x7052753252b6b2a3b573ba32b732)) = box27686_22_gram605_run32 := by decide +kernel

private theorem box27686_22_gram605_run : box27686_22_gram603_right.bind (run row27686Orientation.signs 39 0x7052753252b6b2a3b573ba32b732b781b7a8b398b198b1a5b2658793ba839873b573a2739740b7a8b398ba83b7839873527391739073a3415031403132709740b39887a387939873537143717031) = box27686_22_gram605_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x7052753252b6b2a3b573ba32b732b781b7a8b398b198b1a5b2658793ba839873b573a2739740b7a8b398ba83b7839873527391739073a3415031403132709740b39887a387939873537143717031 box27686_22_gram605_run0_eq (box27686_22_gram605_run32_eq)

def box27686_22_gram605 : Tree 12 := .close 39 0x7052753252b6b2a3b573ba32b732b781b7a8b398b198b1a5b2658793ba839873b573a2739740b7a8b398ba83b7839873527391739073a3415031403132709740b39887a387939873537143717031
private theorem box27686_22_gram605_checked : box27686_22_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram603_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram605_run (by decide +kernel)

def box27686_22_gram603 : Tree 12 := .split 17 0x97409073a051974087a35371a3414031984084938073507375a1a471847143717031 3 7 (12497422710933) box27686_22_gram604 box27686_22_gram605
private theorem box27686_22_gram603_checked : box27686_22_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram602_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram603_run box27686_22_gram603_left_eq box27686_22_gram603_right_eq box27686_22_gram604_checked box27686_22_gram605_checked

private def box27686_22_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram602_right.bind (run row27686Orientation.signs 21 0xa940974090a3a0515031a9405371a051a341a0414031984084938073507387a175a1a471847143717031))).map Grid.toRows)
private def box27686_22_gram606_run0 : Option (Grid 12) := box27686_22_gram606_run0Rows.map Grid.ofRows
private theorem box27686_22_gram606_run0_eq : (box27686_22_gram602_right.bind (run row27686Orientation.signs 21 0xa940974090a3a0515031a9405371a051a341a0414031984084938073507387a175a1a471847143717031)) = box27686_22_gram606_run0 := by decide +kernel

private theorem box27686_22_gram606_run : box27686_22_gram602_right.bind (run row27686Orientation.signs 21 0xa940974090a3a0515031a9405371a051a341a0414031984084938073507387a175a1a471847143717031) = box27686_22_gram606_run0 :=
  box27686_22_gram606_run0_eq

private def box27686_22_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram606_run0 0 0 3 7 (12497422710933) false).map Grid.toRows)
private def box27686_22_gram606_left : Option (Grid 12) := box27686_22_gram606_leftRows.map Grid.ofRows
private theorem box27686_22_gram606_left_eq : splitChild? row27686Orientation.signs box27686_22_gram606_run0 0 0 3 7 (12497422710933) false = box27686_22_gram606_left := by decide +kernel

private def box27686_22_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram606_run0 0 0 3 7 (12497422710933) true).map Grid.toRows)
private def box27686_22_gram606_right : Option (Grid 12) := box27686_22_gram606_rightRows.map Grid.ofRows
private theorem box27686_22_gram606_right_eq : splitChild? row27686Orientation.signs box27686_22_gram606_run0 0 0 3 7 (12497422710933) true = box27686_22_gram606_right := by decide +kernel

private def box27686_22_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram606_left.bind (run row27686Orientation.signs 32 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8b39861a5a675b26592a390a38793ba839873b573527391738173a653b7926352537192a0a94097406320b7a8b398b26575a392a390a38793ba839873b57382735273605253715031a9409740b398b79487a375a390a3b7839873a27352732173a0735371a34140313270a9409740b39887a375a390a387939873a07343717031))).map Grid.toRows)
private def box27686_22_gram607_run0 : Option (Grid 12) := box27686_22_gram607_run0Rows.map Grid.ofRows
private theorem box27686_22_gram607_run0_eq : (box27686_22_gram606_left.bind (run row27686Orientation.signs 32 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8b39861a5a675b26592a390a38793ba839873b573527391738173a653b7926352537192a0a94097406320b7a8b398b26575a392a390a38793ba839873b57382735273605253715031a9409740b398b79487a375a390a3b7839873a27352732173a0735371a34140313270a9409740b39887a375a390a387939873a07343717031)) = box27686_22_gram607_run0 := by decide +kernel

private def box27686_22_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram607_run0.bind (run row27686Orientation.signs 32 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8b39861a5a675b26592a390a38793ba839873b573527391738173a653b7926352537192a0a94097406320b7a8b398b26575a392a390a38793ba839873b5738273))).map Grid.toRows)
private def box27686_22_gram607_run32 : Option (Grid 12) := box27686_22_gram607_run32Rows.map Grid.ofRows
private theorem box27686_22_gram607_run32_eq : (box27686_22_gram607_run0.bind (run row27686Orientation.signs 32 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8b39861a5a675b26592a390a38793ba839873b573527391738173a653b7926352537192a0a94097406320b7a8b398b26575a392a390a38793ba839873b5738273)) = box27686_22_gram607_run32 := by decide +kernel

private def box27686_22_gram607_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram607_run32.bind (run row27686Orientation.signs 32 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8))).map Grid.toRows)
private def box27686_22_gram607_run64 : Option (Grid 12) := box27686_22_gram607_run64Rows.map Grid.ofRows
private theorem box27686_22_gram607_run64_eq : (box27686_22_gram607_run32.bind (run row27686Orientation.signs 32 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8)) = box27686_22_gram607_run64 := by decide +kernel

private def box27686_22_gram607_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram607_run64.bind (run row27686Orientation.signs 6 0x865186b985b996b8b5a898b6))).map Grid.toRows)
private def box27686_22_gram607_run96 : Option (Grid 12) := box27686_22_gram607_run96Rows.map Grid.ofRows
private theorem box27686_22_gram607_run96_eq : (box27686_22_gram607_run64.bind (run row27686Orientation.signs 6 0x865186b985b996b8b5a898b6)) = box27686_22_gram607_run96 := by decide +kernel

private theorem box27686_22_gram607_run : box27686_22_gram606_left.bind (run row27686Orientation.signs 102 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8b39861a5a675b26592a390a38793ba839873b573527391738173a653b7926352537192a0a94097406320b7a8b398b26575a392a390a38793ba839873b57382735273605253715031a9409740b398b79487a375a390a3b7839873a27352732173a0735371a34140313270a9409740b39887a375a390a387939873a07343717031) = box27686_22_gram607_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8b39861a5a675b26592a390a38793ba839873b573527391738173a653b7926352537192a0a94097406320b7a8b398b26575a392a390a38793ba839873b57382735273605253715031a9409740b398b79487a375a390a3b7839873a27352732173a0735371a34140313270a9409740b39887a375a390a387939873a07343717031 box27686_22_gram607_run0_eq (run_from_eq row27686Orientation.signs 32 38 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8b39861a5a675b26592a390a38793ba839873b573527391738173a653b7926352537192a0a94097406320b7a8b398b26575a392a390a38793ba839873b5738273 box27686_22_gram607_run32_eq (run_from_eq row27686Orientation.signs 32 6 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8 box27686_22_gram607_run64_eq (box27686_22_gram607_run96_eq)))

def box27686_22_gram607 : Tree 12 := .close 102 0x865186b985b996b8b5a898b695b685b661a5ba939673b573b732763296718571a6218621632196b863b8b7a8b2a8b39861a5b375b2659873b57395738273b7927692ba32a62186219740b7a8b39861a5a675b26592a390a38793ba839873b573527391738173a653b7926352537192a0a94097406320b7a8b398b26575a392a390a38793ba839873b57382735273605253715031a9409740b398b79487a375a390a3b7839873a27352732173a0735371a34140313270a9409740b39887a375a390a387939873a07343717031
private theorem box27686_22_gram607_checked : box27686_22_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram607_run (by decide +kernel)

private def box27686_22_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram606_right.bind (run row27686Orientation.signs 32 0xb265b273b753b562b7a8b2a852b6b375b265ba93b793b5738273b7929740a9b8b7a8b2a8b398b375ba92b792ba3292a0a940b26592a390a387939873b5738273a9409740b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031))).map Grid.toRows)
private def box27686_22_gram608_run0 : Option (Grid 12) := box27686_22_gram608_run0Rows.map Grid.ofRows
private theorem box27686_22_gram608_run0_eq : (box27686_22_gram606_right.bind (run row27686Orientation.signs 32 0xb265b273b753b562b7a8b2a852b6b375b265ba93b793b5738273b7929740a9b8b7a8b2a8b398b375ba92b792ba3292a0a940b26592a390a387939873b5738273a9409740b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031)) = box27686_22_gram608_run0 := by decide +kernel

private def box27686_22_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram608_run0.bind (run row27686Orientation.signs 25 0xb265b273b753b562b7a8b2a852b6b375b265ba93b793b5738273b7929740a9b8b7a8b2a8b398b375ba92b792ba3292a0a940))).map Grid.toRows)
private def box27686_22_gram608_run32 : Option (Grid 12) := box27686_22_gram608_run32Rows.map Grid.ofRows
private theorem box27686_22_gram608_run32_eq : (box27686_22_gram608_run0.bind (run row27686Orientation.signs 25 0xb265b273b753b562b7a8b2a852b6b375b265ba93b793b5738273b7929740a9b8b7a8b2a8b398b375ba92b792ba3292a0a940)) = box27686_22_gram608_run32 := by decide +kernel

private theorem box27686_22_gram608_run : box27686_22_gram606_right.bind (run row27686Orientation.signs 57 0xb265b273b753b562b7a8b2a852b6b375b265ba93b793b5738273b7929740a9b8b7a8b2a8b398b375ba92b792ba3292a0a940b26592a390a387939873b5738273a9409740b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031) = box27686_22_gram608_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb265b273b753b562b7a8b2a852b6b375b265ba93b793b5738273b7929740a9b8b7a8b2a8b398b375ba92b792ba3292a0a940b26592a390a387939873b5738273a9409740b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031 box27686_22_gram608_run0_eq (box27686_22_gram608_run32_eq)

def box27686_22_gram608 : Tree 12 := .close 57 0xb265b273b753b562b7a8b2a852b6b375b265ba93b793b5738273b7929740a9b8b7a8b2a8b398b375ba92b792ba3292a0a940b26592a390a387939873b5738273a9409740b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031
private theorem box27686_22_gram608_checked : box27686_22_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram606_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram608_run (by decide +kernel)

def box27686_22_gram606 : Tree 12 := .split 21 0xa940974090a3a0515031a9405371a051a341a0414031984084938073507387a175a1a471847143717031 3 7 (12497422710933) box27686_22_gram607 box27686_22_gram608
private theorem box27686_22_gram606_checked : box27686_22_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram602_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram606_run box27686_22_gram606_left_eq box27686_22_gram606_right_eq box27686_22_gram607_checked box27686_22_gram608_checked

def box27686_22_gram602 : Tree 12 := .split 11 0x98a397a387a3a341a94084a787a3a07387a1a471a341 1 7 (-105357406632723) box27686_22_gram603 box27686_22_gram606
private theorem box27686_22_gram602_checked : box27686_22_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram594_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram602_run box27686_22_gram602_left_eq box27686_22_gram602_right_eq box27686_22_gram603_checked box27686_22_gram606_checked

def box27686_22_gram594 : Tree 12 := .split 2 0x43717031 1 10 (150992513048507) box27686_22_gram595 box27686_22_gram602
theorem box27686_22_gram594_checked : box27686_22_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram578_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram594_run box27686_22_gram594_left_eq box27686_22_gram594_right_eq box27686_22_gram595_checked box27686_22_gram602_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
