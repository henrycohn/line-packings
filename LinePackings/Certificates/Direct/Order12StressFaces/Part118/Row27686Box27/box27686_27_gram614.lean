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
private theorem box27686_27_gram614_run : box27686_27_gram596_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram596_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram596_right

private def box27686_27_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram596_right 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram614_left : Option (Grid 12) := box27686_27_gram614_leftRows.map Grid.ofRows
private theorem box27686_27_gram614_left_eq : splitChild? row27686Orientation.signs box27686_27_gram596_right 0 0 1 7 (-107299416468304) false = box27686_27_gram614_left := by decide +kernel

private def box27686_27_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram596_right 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram614_right : Option (Grid 12) := box27686_27_gram614_rightRows.map Grid.ofRows
private theorem box27686_27_gram614_right_eq : splitChild? row27686Orientation.signs box27686_27_gram596_right 0 0 1 7 (-107299416468304) true = box27686_27_gram614_right := by decide +kernel

private def box27686_27_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram614_left.bind (run row27686Orientation.signs 22 0x84938091a9409840849391739073847184a78793807398714031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_27_gram615_run0 : Option (Grid 12) := box27686_27_gram615_run0Rows.map Grid.ofRows
private theorem box27686_27_gram615_run0_eq : (box27686_27_gram614_left.bind (run row27686Orientation.signs 22 0x84938091a9409840849391739073847184a78793807398714031974087a3a0739143a471a371437197417031)) = box27686_27_gram615_run0 := by decide +kernel

private theorem box27686_27_gram615_run : box27686_27_gram614_left.bind (run row27686Orientation.signs 22 0x84938091a9409840849391739073847184a78793807398714031974087a3a0739143a471a371437197417031) = box27686_27_gram615_run0 :=
  box27686_27_gram615_run0_eq

private def box27686_27_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram615_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram615_left : Option (Grid 12) := box27686_27_gram615_leftRows.map Grid.ofRows
private theorem box27686_27_gram615_left_eq : splitChild? row27686Orientation.signs box27686_27_gram615_run0 0 0 1 10 (129705310144092) false = box27686_27_gram615_left := by decide +kernel

private def box27686_27_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram615_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram615_right : Option (Grid 12) := box27686_27_gram615_rightRows.map Grid.ofRows
private theorem box27686_27_gram615_right_eq : splitChild? row27686Orientation.signs box27686_27_gram615_run0 0 0 1 10 (129705310144092) true = box27686_27_gram615_right := by decide +kernel

private def box27686_27_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram615_left.bind (run row27686Orientation.signs 24 0x93a8a39898a3a983a341a490a940a09490a3a9839873a341a041a490a940a09487a390a3a983a471a371a341a0419840))).map Grid.toRows)
private def box27686_27_gram616_run0 : Option (Grid 12) := box27686_27_gram616_run0Rows.map Grid.ofRows
private theorem box27686_27_gram616_run0_eq : (box27686_27_gram615_left.bind (run row27686Orientation.signs 24 0x93a8a39898a3a983a341a490a940a09490a3a9839873a341a041a490a940a09487a390a3a983a471a371a341a0419840)) = box27686_27_gram616_run0 := by decide +kernel

private theorem box27686_27_gram616_run : box27686_27_gram615_left.bind (run row27686Orientation.signs 24 0x93a8a39898a3a983a341a490a940a09490a3a9839873a341a041a490a940a09487a390a3a983a471a371a341a0419840) = box27686_27_gram616_run0 :=
  box27686_27_gram616_run0_eq

def box27686_27_gram616 : Tree 12 := .close 24 0x93a8a39898a3a983a341a490a940a09490a3a9839873a341a041a490a940a09487a390a3a983a471a371a341a0419840
private theorem box27686_27_gram616_checked : box27686_27_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram616_run (by decide +kernel)

private def box27686_27_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram615_right.bind (run row27686Orientation.signs 7 0x974087a3a341a04175a1a4719840))).map Grid.toRows)
private def box27686_27_gram617_run0 : Option (Grid 12) := box27686_27_gram617_run0Rows.map Grid.ofRows
private theorem box27686_27_gram617_run0_eq : (box27686_27_gram615_right.bind (run row27686Orientation.signs 7 0x974087a3a341a04175a1a4719840)) = box27686_27_gram617_run0 := by decide +kernel

private theorem box27686_27_gram617_run : box27686_27_gram615_right.bind (run row27686Orientation.signs 7 0x974087a3a341a04175a1a4719840) = box27686_27_gram617_run0 :=
  box27686_27_gram617_run0_eq

private def box27686_27_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram617_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram617_left : Option (Grid 12) := box27686_27_gram617_leftRows.map Grid.ofRows
private theorem box27686_27_gram617_left_eq : splitChild? row27686Orientation.signs box27686_27_gram617_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram617_left := by decide +kernel

private def box27686_27_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram617_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram617_right : Option (Grid 12) := box27686_27_gram617_rightRows.map Grid.ofRows
private theorem box27686_27_gram617_right_eq : splitChild? row27686Orientation.signs box27686_27_gram617_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram617_right := by decide +kernel

private def box27686_27_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram617_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b375b7a3ba93b793b7a8b375b732ba81b3a9b198b265b193b783b573a9409740b3a9b3988793b783987352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031))).map Grid.toRows)
private def box27686_27_gram618_run0 : Option (Grid 12) := box27686_27_gram618_run0Rows.map Grid.ofRows
private theorem box27686_27_gram618_run0_eq : (box27686_27_gram617_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b375b7a3ba93b793b7a8b375b732ba81b3a9b198b265b193b783b573a9409740b3a9b3988793b783987352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031)) = box27686_27_gram618_run0 := by decide +kernel

private def box27686_27_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram618_run0.bind (run row27686Orientation.signs 14 0xa3b9a3b8b375ba93b793b375b7a3ba93b793b7a8b375b732ba81b3a9))).map Grid.toRows)
private def box27686_27_gram618_run32 : Option (Grid 12) := box27686_27_gram618_run32Rows.map Grid.ofRows
private theorem box27686_27_gram618_run32_eq : (box27686_27_gram618_run0.bind (run row27686Orientation.signs 14 0xa3b9a3b8b375ba93b793b375b7a3ba93b793b7a8b375b732ba81b3a9)) = box27686_27_gram618_run32 := by decide +kernel

private theorem box27686_27_gram618_run : box27686_27_gram617_left.bind (run row27686Orientation.signs 46 0xa3b9a3b8b375ba93b793b375b7a3ba93b793b7a8b375b732ba81b3a9b198b265b193b783b573a9409740b3a9b3988793b783987352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031) = box27686_27_gram618_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa3b9a3b8b375ba93b793b375b7a3ba93b793b7a8b375b732ba81b3a9b198b265b193b783b573a9409740b3a9b3988793b783987352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031 box27686_27_gram618_run0_eq (box27686_27_gram618_run32_eq)

def box27686_27_gram618 : Tree 12 := .close 46 0xa3b9a3b8b375ba93b793b375b7a3ba93b793b7a8b375b732ba81b3a9b198b265b193b783b573a9409740b3a9b3988793b783987352739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031
private theorem box27686_27_gram618_checked : box27686_27_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram617_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram618_run (by decide +kernel)

private def box27686_27_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram617_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b375b265b573b732ba81b781a940b3a9b198b2658793b1939873b573917381739073a9409740b398b79487a38793a983b78398735273a0739073a341403132709740b39897a387a390a38793a9839873a371537143717031))).map Grid.toRows)
private def box27686_27_gram619_run0 : Option (Grid 12) := box27686_27_gram619_run0Rows.map Grid.ofRows
private theorem box27686_27_gram619_run0_eq : (box27686_27_gram617_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b375b265b573b732ba81b781a940b3a9b198b2658793b1939873b573917381739073a9409740b398b79487a38793a983b78398735273a0739073a341403132709740b39897a387a390a38793a9839873a371537143717031)) = box27686_27_gram619_run0 := by decide +kernel

private def box27686_27_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram619_run0.bind (run row27686Orientation.signs 19 0x52b6b265b573b273b732b3a9b7a8b375b265b573b732ba81b781a940b3a9b198b2658793b193))).map Grid.toRows)
private def box27686_27_gram619_run32 : Option (Grid 12) := box27686_27_gram619_run32Rows.map Grid.ofRows
private theorem box27686_27_gram619_run32_eq : (box27686_27_gram619_run0.bind (run row27686Orientation.signs 19 0x52b6b265b573b273b732b3a9b7a8b375b265b573b732ba81b781a940b3a9b198b2658793b193)) = box27686_27_gram619_run32 := by decide +kernel

private theorem box27686_27_gram619_run : box27686_27_gram617_right.bind (run row27686Orientation.signs 51 0x52b6b265b573b273b732b3a9b7a8b375b265b573b732ba81b781a940b3a9b198b2658793b1939873b573917381739073a9409740b398b79487a38793a983b78398735273a0739073a341403132709740b39897a387a390a38793a9839873a371537143717031) = box27686_27_gram619_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52b6b265b573b273b732b3a9b7a8b375b265b573b732ba81b781a940b3a9b198b2658793b1939873b573917381739073a9409740b398b79487a38793a983b78398735273a0739073a341403132709740b39897a387a390a38793a9839873a371537143717031 box27686_27_gram619_run0_eq (box27686_27_gram619_run32_eq)

def box27686_27_gram619 : Tree 12 := .close 51 0x52b6b265b573b273b732b3a9b7a8b375b265b573b732ba81b781a940b3a9b198b2658793b1939873b573917381739073a9409740b398b79487a38793a983b78398735273a0739073a341403132709740b39897a387a390a38793a9839873a371537143717031
private theorem box27686_27_gram619_checked : box27686_27_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram617_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram619_run (by decide +kernel)

def box27686_27_gram617 : Tree 12 := .split 7 0x974087a3a341a04175a1a4719840 3 7 (-8911222923936) box27686_27_gram618 box27686_27_gram619
private theorem box27686_27_gram617_checked : box27686_27_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram617_run box27686_27_gram617_left_eq box27686_27_gram617_right_eq box27686_27_gram618_checked box27686_27_gram619_checked

def box27686_27_gram615 : Tree 12 := .split 22 0x84938091a9409840849391739073847184a78793807398714031974087a3a0739143a471a371437197417031 1 10 (129705310144092) box27686_27_gram616 box27686_27_gram617
private theorem box27686_27_gram615_checked : box27686_27_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram614_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram615_run box27686_27_gram615_left_eq box27686_27_gram615_right_eq box27686_27_gram616_checked box27686_27_gram617_checked

private def box27686_27_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram614_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031))).map Grid.toRows)
private def box27686_27_gram620_run0 : Option (Grid 12) := box27686_27_gram620_run0Rows.map Grid.ofRows
private theorem box27686_27_gram620_run0_eq : (box27686_27_gram614_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031)) = box27686_27_gram620_run0 := by decide +kernel

private theorem box27686_27_gram620_run : box27686_27_gram614_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031) = box27686_27_gram620_run0 :=
  box27686_27_gram620_run0_eq

private def box27686_27_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram620_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram620_left : Option (Grid 12) := box27686_27_gram620_leftRows.map Grid.ofRows
private theorem box27686_27_gram620_left_eq : splitChild? row27686Orientation.signs box27686_27_gram620_run0 0 0 1 10 (129705310144092) false = box27686_27_gram620_left := by decide +kernel

private def box27686_27_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram620_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram620_right : Option (Grid 12) := box27686_27_gram620_rightRows.map Grid.ofRows
private theorem box27686_27_gram620_right_eq : splitChild? row27686Orientation.signs box27686_27_gram620_run0 0 0 1 10 (129705310144092) true = box27686_27_gram620_right := by decide +kernel

private def box27686_27_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram620_left.bind (run row27686Orientation.signs 24 0x97408793b19370515031a9409140b39887a390a3a983987398715371a341a041a940974087a3a073507375a1a471a371))).map Grid.toRows)
private def box27686_27_gram621_run0 : Option (Grid 12) := box27686_27_gram621_run0Rows.map Grid.ofRows
private theorem box27686_27_gram621_run0_eq : (box27686_27_gram620_left.bind (run row27686Orientation.signs 24 0x97408793b19370515031a9409140b39887a390a3a983987398715371a341a041a940974087a3a073507375a1a471a371)) = box27686_27_gram621_run0 := by decide +kernel

private theorem box27686_27_gram621_run : box27686_27_gram620_left.bind (run row27686Orientation.signs 24 0x97408793b19370515031a9409140b39887a390a3a983987398715371a341a041a940974087a3a073507375a1a471a371) = box27686_27_gram621_run0 :=
  box27686_27_gram621_run0_eq

private def box27686_27_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram621_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram621_left : Option (Grid 12) := box27686_27_gram621_leftRows.map Grid.ofRows
private theorem box27686_27_gram621_left_eq : splitChild? row27686Orientation.signs box27686_27_gram621_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram621_left := by decide +kernel

private def box27686_27_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram621_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram621_right : Option (Grid 12) := box27686_27_gram621_rightRows.map Grid.ofRows
private theorem box27686_27_gram621_right_eq : splitChild? row27686Orientation.signs box27686_27_gram621_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram621_right := by decide +kernel

private def box27686_27_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram621_left.bind (run row27686Orientation.signs 32 0xb753b562b352b732b281b398b1a5b2659873b5738273527381732173ba81b78132709740b398b198b794917498a397a387a38793b193a983987391738173a37153717031))).map Grid.toRows)
private def box27686_27_gram622_run0 : Option (Grid 12) := box27686_27_gram622_run0Rows.map Grid.ofRows
private theorem box27686_27_gram622_run0_eq : (box27686_27_gram621_left.bind (run row27686Orientation.signs 32 0xb753b562b352b732b281b398b1a5b2659873b5738273527381732173ba81b78132709740b398b198b794917498a397a387a38793b193a983987391738173a37153717031)) = box27686_27_gram622_run0 := by decide +kernel

private def box27686_27_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram622_run0.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_27_gram622_run32 : Option (Grid 12) := box27686_27_gram622_run32Rows.map Grid.ofRows
private theorem box27686_27_gram622_run32_eq : (box27686_27_gram622_run0.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_27_gram622_run32 := by decide +kernel

private theorem box27686_27_gram622_run : box27686_27_gram621_left.bind (run row27686Orientation.signs 34 0xb753b562b352b732b281b398b1a5b2659873b5738273527381732173ba81b78132709740b398b198b794917498a397a387a38793b193a983987391738173a37153717031) = box27686_27_gram622_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb753b562b352b732b281b398b1a5b2659873b5738273527381732173ba81b78132709740b398b198b794917498a397a387a38793b193a983987391738173a37153717031 box27686_27_gram622_run0_eq (box27686_27_gram622_run32_eq)

def box27686_27_gram622 : Tree 12 := .close 34 0xb753b562b352b732b281b398b1a5b2659873b5738273527381732173ba81b78132709740b398b198b794917498a397a387a38793b193a983987391738173a37153717031
private theorem box27686_27_gram622_checked : box27686_27_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram621_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram622_run (by decide +kernel)

private def box27686_27_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram621_right.bind (run row27686Orientation.signs 31 0xb253b382b56282b1b281b198b1a5b265b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493a98398738173a37143717031))).map Grid.toRows)
private def box27686_27_gram623_run0 : Option (Grid 12) := box27686_27_gram623_run0Rows.map Grid.ofRows
private theorem box27686_27_gram623_run0_eq : (box27686_27_gram621_right.bind (run row27686Orientation.signs 31 0xb253b382b56282b1b281b198b1a5b265b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493a98398738173a37143717031)) = box27686_27_gram623_run0 := by decide +kernel

private theorem box27686_27_gram623_run : box27686_27_gram621_right.bind (run row27686Orientation.signs 31 0xb253b382b56282b1b281b198b1a5b265b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493a98398738173a37143717031) = box27686_27_gram623_run0 :=
  box27686_27_gram623_run0_eq

def box27686_27_gram623 : Tree 12 := .close 31 0xb253b382b56282b1b281b198b1a5b265b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493a98398738173a37143717031
private theorem box27686_27_gram623_checked : box27686_27_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram621_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram623_run (by decide +kernel)

def box27686_27_gram621 : Tree 12 := .split 24 0x97408793b19370515031a9409140b39887a390a3a983987398715371a341a041a940974087a3a073507375a1a471a371 3 7 (-8911222923936) box27686_27_gram622 box27686_27_gram623
private theorem box27686_27_gram621_checked : box27686_27_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram620_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram621_run box27686_27_gram621_left_eq box27686_27_gram621_right_eq box27686_27_gram622_checked box27686_27_gram623_checked

private def box27686_27_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram620_right.bind (run row27686Orientation.signs 17 0xa94098408493503198408493807384715371a051a04184a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram624_run0 : Option (Grid 12) := box27686_27_gram624_run0Rows.map Grid.ofRows
private theorem box27686_27_gram624_run0_eq : (box27686_27_gram620_right.bind (run row27686Orientation.signs 17 0xa94098408493503198408493807384715371a051a04184a787a387a175a1a471a371)) = box27686_27_gram624_run0 := by decide +kernel

private theorem box27686_27_gram624_run : box27686_27_gram620_right.bind (run row27686Orientation.signs 17 0xa94098408493503198408493807384715371a051a04184a787a387a175a1a471a371) = box27686_27_gram624_run0 :=
  box27686_27_gram624_run0_eq

private def box27686_27_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram624_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram624_left : Option (Grid 12) := box27686_27_gram624_leftRows.map Grid.ofRows
private theorem box27686_27_gram624_left_eq : splitChild? row27686Orientation.signs box27686_27_gram624_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram624_left := by decide +kernel

private def box27686_27_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram624_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram624_right : Option (Grid 12) := box27686_27_gram624_rightRows.map Grid.ofRows
private theorem box27686_27_gram624_right_eq : splitChild? row27686Orientation.signs box27686_27_gram624_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram624_right := by decide +kernel

private def box27686_27_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram624_left.bind (run row27686Orientation.signs 24 0xb7838273b39887939873a9409740632090a36052a041503140313270b79497a387a3a9835273a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram625_run0 : Option (Grid 12) := box27686_27_gram625_run0Rows.map Grid.ofRows
private theorem box27686_27_gram625_run0_eq : (box27686_27_gram624_left.bind (run row27686Orientation.signs 24 0xb7838273b39887939873a9409740632090a36052a041503140313270b79497a387a3a9835273a3715371437170313270)) = box27686_27_gram625_run0 := by decide +kernel

private theorem box27686_27_gram625_run : box27686_27_gram624_left.bind (run row27686Orientation.signs 24 0xb7838273b39887939873a9409740632090a36052a041503140313270b79497a387a3a9835273a3715371437170313270) = box27686_27_gram625_run0 :=
  box27686_27_gram625_run0_eq

private def box27686_27_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram625_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram625_left : Option (Grid 12) := box27686_27_gram625_leftRows.map Grid.ofRows
private theorem box27686_27_gram625_left_eq : splitChild? row27686Orientation.signs box27686_27_gram625_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram625_left := by decide +kernel

private def box27686_27_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram625_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram625_right : Option (Grid 12) := box27686_27_gram625_rightRows.map Grid.ofRows
private theorem box27686_27_gram625_right_eq : splitChild? row27686Orientation.signs box27686_27_gram625_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram625_right := by decide +kernel

private def box27686_27_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram625_left.bind (run row27686Orientation.signs 29 0x85b995b8b59895b698739673b57395738573769292a096709740b79497a387a392a390a3a983a273a0737653635275a18571a371637153717031))).map Grid.toRows)
private def box27686_27_gram626_run0 : Option (Grid 12) := box27686_27_gram626_run0Rows.map Grid.ofRows
private theorem box27686_27_gram626_run0_eq : (box27686_27_gram625_left.bind (run row27686Orientation.signs 29 0x85b995b8b59895b698739673b57395738573769292a096709740b79497a387a392a390a3a983a273a0737653635275a18571a371637153717031)) = box27686_27_gram626_run0 := by decide +kernel

private theorem box27686_27_gram626_run : box27686_27_gram625_left.bind (run row27686Orientation.signs 29 0x85b995b8b59895b698739673b57395738573769292a096709740b79497a387a392a390a3a983a273a0737653635275a18571a371637153717031) = box27686_27_gram626_run0 :=
  box27686_27_gram626_run0_eq

def box27686_27_gram626 : Tree 12 := .close 29 0x85b995b8b59895b698739673b57395738573769292a096709740b79497a387a392a390a3a983a273a0737653635275a18571a371637153717031
private theorem box27686_27_gram626_checked : box27686_27_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram625_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram626_run (by decide +kernel)

private def box27686_27_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram625_right.bind (run row27686Orientation.signs 32 0x8162615281328261825186b985b996b895b8b59895b6529696a561a596a39873b57395738573527381732173a653b792635296a185715371862192a082703270a9409740a62061a5b265b79497a387a392a380a3a983b573a273527381732173a0738073a6539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram627_run0 : Option (Grid 12) := box27686_27_gram627_run0Rows.map Grid.ofRows
private theorem box27686_27_gram627_run0_eq : (box27686_27_gram625_right.bind (run row27686Orientation.signs 32 0x8162615281328261825186b985b996b895b8b59895b6529696a561a596a39873b57395738573527381732173a653b792635296a185715371862192a082703270a9409740a62061a5b265b79497a387a392a380a3a983b573a273527381732173a0738073a6539143635275a1a3716371537143717031)) = box27686_27_gram627_run0 := by decide +kernel

private def box27686_27_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram627_run0.bind (run row27686Orientation.signs 27 0x8162615281328261825186b985b996b895b8b59895b6529696a561a596a39873b57395738573527381732173a653b792635296a18571))).map Grid.toRows)
private def box27686_27_gram627_run32 : Option (Grid 12) := box27686_27_gram627_run32Rows.map Grid.ofRows
private theorem box27686_27_gram627_run32_eq : (box27686_27_gram627_run0.bind (run row27686Orientation.signs 27 0x8162615281328261825186b985b996b895b8b59895b6529696a561a596a39873b57395738573527381732173a653b792635296a18571)) = box27686_27_gram627_run32 := by decide +kernel

private theorem box27686_27_gram627_run : box27686_27_gram625_right.bind (run row27686Orientation.signs 59 0x8162615281328261825186b985b996b895b8b59895b6529696a561a596a39873b57395738573527381732173a653b792635296a185715371862192a082703270a9409740a62061a5b265b79497a387a392a380a3a983b573a273527381732173a0738073a6539143635275a1a3716371537143717031) = box27686_27_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x8162615281328261825186b985b996b895b8b59895b6529696a561a596a39873b57395738573527381732173a653b792635296a185715371862192a082703270a9409740a62061a5b265b79497a387a392a380a3a983b573a273527381732173a0738073a6539143635275a1a3716371537143717031 box27686_27_gram627_run0_eq (box27686_27_gram627_run32_eq)

def box27686_27_gram627 : Tree 12 := .close 59 0x8162615281328261825186b985b996b895b8b59895b6529696a561a596a39873b57395738573527381732173a653b792635296a185715371862192a082703270a9409740a62061a5b265b79497a387a392a380a3a983b573a273527381732173a0738073a6539143635275a1a3716371537143717031
private theorem box27686_27_gram627_checked : box27686_27_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram625_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram627_run (by decide +kernel)

def box27686_27_gram625 : Tree 12 := .split 24 0xb7838273b39887939873a9409740632090a36052a041503140313270b79497a387a3a9835273a3715371437170313270 1 7 (-101651607059011) box27686_27_gram626 box27686_27_gram627
private theorem box27686_27_gram625_checked : box27686_27_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram624_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram625_run box27686_27_gram625_left_eq box27686_27_gram625_right_eq box27686_27_gram626_checked box27686_27_gram627_checked

private def box27686_27_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram624_right.bind (run row27686Orientation.signs 23 0xa9406320b39887a387939873827352736052a34140313270974087a390a3a9835273a073a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram628_run0 : Option (Grid 12) := box27686_27_gram628_run0Rows.map Grid.ofRows
private theorem box27686_27_gram628_run0_eq : (box27686_27_gram624_right.bind (run row27686Orientation.signs 23 0xa9406320b39887a387939873827352736052a34140313270974087a390a3a9835273a073a3715371437170313270)) = box27686_27_gram628_run0 := by decide +kernel

private theorem box27686_27_gram628_run : box27686_27_gram624_right.bind (run row27686Orientation.signs 23 0xa9406320b39887a387939873827352736052a34140313270974087a390a3a9835273a073a3715371437170313270) = box27686_27_gram628_run0 :=
  box27686_27_gram628_run0_eq

private def box27686_27_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram628_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram628_left : Option (Grid 12) := box27686_27_gram628_leftRows.map Grid.ofRows
private theorem box27686_27_gram628_left_eq : splitChild? row27686Orientation.signs box27686_27_gram628_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram628_left := by decide +kernel

private def box27686_27_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram628_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram628_right : Option (Grid 12) := box27686_27_gram628_rightRows.map Grid.ofRows
private theorem box27686_27_gram628_right_eq : splitChild? row27686Orientation.signs box27686_27_gram628_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram628_right := by decide +kernel

private def box27686_27_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram628_left.bind (run row27686Orientation.signs 31 0x95b8b59885a49873b57395738573b7929571857184715471537192a09740b7949174817497a387a392a390a38493a983a273a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram629_run0 : Option (Grid 12) := box27686_27_gram629_run0Rows.map Grid.ofRows
private theorem box27686_27_gram629_run0_eq : (box27686_27_gram628_left.bind (run row27686Orientation.signs 31 0x95b8b59885a49873b57395738573b7929571857184715471537192a09740b7949174817497a387a392a390a38493a983a273a07375a1a471a37143717031)) = box27686_27_gram629_run0 := by decide +kernel

private theorem box27686_27_gram629_run : box27686_27_gram628_left.bind (run row27686Orientation.signs 31 0x95b8b59885a49873b57395738573b7929571857184715471537192a09740b7949174817497a387a392a390a38493a983a273a07375a1a471a37143717031) = box27686_27_gram629_run0 :=
  box27686_27_gram629_run0_eq

def box27686_27_gram629 : Tree 12 := .close 31 0x95b8b59885a49873b57395738573b7929571857184715471537192a09740b7949174817497a387a392a390a38493a983a273a07375a1a471a37143717031
private theorem box27686_27_gram629_checked : box27686_27_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram628_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram629_run (by decide +kernel)

private def box27686_27_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram628_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram630_run0 : Option (Grid 12) := box27686_27_gram630_run0Rows.map Grid.ofRows
private theorem box27686_27_gram630_run0_eq : (box27686_27_gram628_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031)) = box27686_27_gram630_run0 := by decide +kernel

private def box27686_27_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram630_run0.bind (run row27686Orientation.signs 14 0x862186b996b861a598a398739673827381732173a653769263529671))).map Grid.toRows)
private def box27686_27_gram630_run32 : Option (Grid 12) := box27686_27_gram630_run32Rows.map Grid.ofRows
private theorem box27686_27_gram630_run32_eq : (box27686_27_gram630_run0.bind (run row27686Orientation.signs 14 0x862186b996b861a598a398739673827381732173a653769263529671)) = box27686_27_gram630_run32 := by decide +kernel

private theorem box27686_27_gram630_run : box27686_27_gram628_right.bind (run row27686Orientation.signs 46 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031) = box27686_27_gram630_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031 box27686_27_gram630_run0_eq (box27686_27_gram630_run32_eq)

def box27686_27_gram630 : Tree 12 := .close 46 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031
private theorem box27686_27_gram630_checked : box27686_27_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram628_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram630_run (by decide +kernel)

def box27686_27_gram628 : Tree 12 := .split 23 0xa9406320b39887a387939873827352736052a34140313270974087a390a3a9835273a073a3715371437170313270 1 7 (-101651607059011) box27686_27_gram629 box27686_27_gram630
private theorem box27686_27_gram628_checked : box27686_27_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram624_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram628_run box27686_27_gram628_left_eq box27686_27_gram628_right_eq box27686_27_gram629_checked box27686_27_gram630_checked

def box27686_27_gram624 : Tree 12 := .split 17 0xa94098408493503198408493807384715371a051a04184a787a387a175a1a471a371 3 7 (-8911222923936) box27686_27_gram625 box27686_27_gram628
private theorem box27686_27_gram624_checked : box27686_27_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram624_run box27686_27_gram624_left_eq box27686_27_gram624_right_eq box27686_27_gram625_checked box27686_27_gram628_checked

def box27686_27_gram620 : Tree 12 := .split 6 0x983197314031914343717031 1 10 (129705310144092) box27686_27_gram621 box27686_27_gram624
private theorem box27686_27_gram620_checked : box27686_27_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram614_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram620_run box27686_27_gram620_left_eq box27686_27_gram620_right_eq box27686_27_gram621_checked box27686_27_gram624_checked

def box27686_27_gram614 : Tree 12 := .split 0 0x0 1 7 (-107299416468304) box27686_27_gram615 box27686_27_gram620
theorem box27686_27_gram614_checked : box27686_27_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram596_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram614_run box27686_27_gram614_left_eq box27686_27_gram614_right_eq box27686_27_gram615_checked box27686_27_gram620_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
