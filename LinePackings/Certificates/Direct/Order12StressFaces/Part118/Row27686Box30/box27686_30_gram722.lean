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
private def box27686_30_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram721_left.bind (run row27686Orientation.signs 3 0x87a375a3a371))).map Grid.toRows)
private def box27686_30_gram722_run0 : Option (Grid 12) := box27686_30_gram722_run0Rows.map Grid.ofRows
private theorem box27686_30_gram722_run0_eq : (box27686_30_gram721_left.bind (run row27686Orientation.signs 3 0x87a375a3a371)) = box27686_30_gram722_run0 := by decide +kernel

private theorem box27686_30_gram722_run : box27686_30_gram721_left.bind (run row27686Orientation.signs 3 0x87a375a3a371) = box27686_30_gram722_run0 :=
  box27686_30_gram722_run0_eq

private def box27686_30_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram722_run0 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram722_left : Option (Grid 12) := box27686_30_gram722_leftRows.map Grid.ofRows
private theorem box27686_30_gram722_left_eq : splitChild? row27686Orientation.signs box27686_30_gram722_run0 0 0 1 7 (-108467895340889) false = box27686_30_gram722_left := by decide +kernel

private def box27686_30_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram722_run0 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram722_right : Option (Grid 12) := box27686_30_gram722_rightRows.map Grid.ofRows
private theorem box27686_30_gram722_right_eq : splitChild? row27686Orientation.signs box27686_30_gram722_run0 0 0 1 7 (-108467895340889) true = box27686_30_gram722_right := by decide +kernel

private def box27686_30_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram722_left.bind (run row27686Orientation.signs 18 0x9840849384714031981087a38493a07380739853954391435471a3715371437197417031))).map Grid.toRows)
private def box27686_30_gram723_run0 : Option (Grid 12) := box27686_30_gram723_run0Rows.map Grid.ofRows
private theorem box27686_30_gram723_run0_eq : (box27686_30_gram722_left.bind (run row27686Orientation.signs 18 0x9840849384714031981087a38493a07380739853954391435471a3715371437197417031)) = box27686_30_gram723_run0 := by decide +kernel

private theorem box27686_30_gram723_run : box27686_30_gram722_left.bind (run row27686Orientation.signs 18 0x9840849384714031981087a38493a07380739853954391435471a3715371437197417031) = box27686_30_gram723_run0 :=
  box27686_30_gram723_run0_eq

private def box27686_30_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram723_run0 0 0 1 10 (152108529444469) false).map Grid.toRows)
private def box27686_30_gram723_left : Option (Grid 12) := box27686_30_gram723_leftRows.map Grid.ofRows
private theorem box27686_30_gram723_left_eq : splitChild? row27686Orientation.signs box27686_30_gram723_run0 0 0 1 10 (152108529444469) false = box27686_30_gram723_left := by decide +kernel

private def box27686_30_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram723_run0 0 0 1 10 (152108529444469) true).map Grid.toRows)
private def box27686_30_gram723_right : Option (Grid 12) := box27686_30_gram723_rightRows.map Grid.ofRows
private theorem box27686_30_gram723_right_eq : splitChild? row27686Orientation.signs box27686_30_gram723_run0 0 0 1 10 (152108529444469) true = box27686_30_gram723_right := by decide +kernel

private def box27686_30_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram723_left.bind (run row27686Orientation.signs 8 0x8793974090a3a983a041a94075a1a471))).map Grid.toRows)
private def box27686_30_gram724_run0 : Option (Grid 12) := box27686_30_gram724_run0Rows.map Grid.ofRows
private theorem box27686_30_gram724_run0_eq : (box27686_30_gram723_left.bind (run row27686Orientation.signs 8 0x8793974090a3a983a041a94075a1a471)) = box27686_30_gram724_run0 := by decide +kernel

private theorem box27686_30_gram724_run : box27686_30_gram723_left.bind (run row27686Orientation.signs 8 0x8793974090a3a983a041a94075a1a471) = box27686_30_gram724_run0 :=
  box27686_30_gram724_run0_eq

private def box27686_30_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram724_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram724_left : Option (Grid 12) := box27686_30_gram724_leftRows.map Grid.ofRows
private theorem box27686_30_gram724_left_eq : splitChild? row27686Orientation.signs box27686_30_gram724_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram724_left := by decide +kernel

private def box27686_30_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram724_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram724_right : Option (Grid 12) := box27686_30_gram724_rightRows.map Grid.ofRows
private theorem box27686_30_gram724_right_eq : splitChild? row27686Orientation.signs box27686_30_gram724_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram724_right := by decide +kernel

private def box27686_30_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram724_left.bind (run row27686Orientation.signs 32 0x417343b9b375b793b573b732b7a8b375b265b573b732ba81b265b573b781b7a8b398b198879391738173ba819740b1988793b193987352739173817353714031327097409140b39887a375a3908398738073a371537143717031))).map Grid.toRows)
private def box27686_30_gram725_run0 : Option (Grid 12) := box27686_30_gram725_run0Rows.map Grid.ofRows
private theorem box27686_30_gram725_run0_eq : (box27686_30_gram724_left.bind (run row27686Orientation.signs 32 0x417343b9b375b793b573b732b7a8b375b265b573b732ba81b265b573b781b7a8b398b198879391738173ba819740b1988793b193987352739173817353714031327097409140b39887a375a3908398738073a371537143717031)) = box27686_30_gram725_run0 := by decide +kernel

private def box27686_30_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram725_run0.bind (run row27686Orientation.signs 13 0x417343b9b375b793b573b732b7a8b375b265b573b732ba81b265))).map Grid.toRows)
private def box27686_30_gram725_run32 : Option (Grid 12) := box27686_30_gram725_run32Rows.map Grid.ofRows
private theorem box27686_30_gram725_run32_eq : (box27686_30_gram725_run0.bind (run row27686Orientation.signs 13 0x417343b9b375b793b573b732b7a8b375b265b573b732ba81b265)) = box27686_30_gram725_run32 := by decide +kernel

private theorem box27686_30_gram725_run : box27686_30_gram724_left.bind (run row27686Orientation.signs 45 0x417343b9b375b793b573b732b7a8b375b265b573b732ba81b265b573b781b7a8b398b198879391738173ba819740b1988793b193987352739173817353714031327097409140b39887a375a3908398738073a371537143717031) = box27686_30_gram725_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x417343b9b375b793b573b732b7a8b375b265b573b732ba81b265b573b781b7a8b398b198879391738173ba819740b1988793b193987352739173817353714031327097409140b39887a375a3908398738073a371537143717031 box27686_30_gram725_run0_eq (box27686_30_gram725_run32_eq)

def box27686_30_gram725 : Tree 12 := .close 45 0x417343b9b375b793b573b732b7a8b375b265b573b732ba81b265b573b781b7a8b398b198879391738173ba819740b1988793b193987352739173817353714031327097409140b39887a375a3908398738073a371537143717031
private theorem box27686_30_gram725_checked : box27686_30_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram724_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram725_run (by decide +kernel)

private def box27686_30_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram724_right.bind (run row27686Orientation.signs 32 0x43b9b475b375b793b783b573b375b793b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270974087a375a3a0739073a37153717031))).map Grid.toRows)
private def box27686_30_gram726_run0 : Option (Grid 12) := box27686_30_gram726_run0Rows.map Grid.ofRows
private theorem box27686_30_gram726_run0_eq : (box27686_30_gram724_right.bind (run row27686Orientation.signs 32 0x43b9b475b375b793b783b573b375b793b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270974087a375a3a0739073a37153717031)) = box27686_30_gram726_run0 := by decide +kernel

private def box27686_30_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram726_run0.bind (run row27686Orientation.signs 14 0x43b9b475b375b793b783b573b375b793b7a8b375ba93b793b375b573))).map Grid.toRows)
private def box27686_30_gram726_run32 : Option (Grid 12) := box27686_30_gram726_run32Rows.map Grid.ofRows
private theorem box27686_30_gram726_run32_eq : (box27686_30_gram726_run0.bind (run row27686Orientation.signs 14 0x43b9b475b375b793b783b573b375b793b7a8b375ba93b793b375b573)) = box27686_30_gram726_run32 := by decide +kernel

private theorem box27686_30_gram726_run : box27686_30_gram724_right.bind (run row27686Orientation.signs 46 0x43b9b475b375b793b783b573b375b793b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270974087a375a3a0739073a37153717031) = box27686_30_gram726_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x43b9b475b375b793b783b573b375b793b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270974087a375a3a0739073a37153717031 box27686_30_gram726_run0_eq (box27686_30_gram726_run32_eq)

def box27686_30_gram726 : Tree 12 := .close 46 0x43b9b475b375b793b783b573b375b793b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270974087a375a3a0739073a37153717031
private theorem box27686_30_gram726_checked : box27686_30_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram726_run (by decide +kernel)

def box27686_30_gram724 : Tree 12 := .split 8 0x8793974090a3a983a041a94075a1a471 3 7 (-19252040791285) box27686_30_gram725 box27686_30_gram726
private theorem box27686_30_gram724_checked : box27686_30_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram724_run box27686_30_gram724_left_eq box27686_30_gram724_right_eq box27686_30_gram725_checked box27686_30_gram726_checked

private def box27686_30_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram723_right.bind (run row27686Orientation.signs 22 0x82a1ba81b193a273b398987332a097409140b3a887a381a390a39173a341a031a9409740a27375a1a471a371))).map Grid.toRows)
private def box27686_30_gram727_run0 : Option (Grid 12) := box27686_30_gram727_run0Rows.map Grid.ofRows
private theorem box27686_30_gram727_run0_eq : (box27686_30_gram723_right.bind (run row27686Orientation.signs 22 0x82a1ba81b193a273b398987332a097409140b3a887a381a390a39173a341a031a9409740a27375a1a471a371)) = box27686_30_gram727_run0 := by decide +kernel

private theorem box27686_30_gram727_run : box27686_30_gram723_right.bind (run row27686Orientation.signs 22 0x82a1ba81b193a273b398987332a097409140b3a887a381a390a39173a341a031a9409740a27375a1a471a371) = box27686_30_gram727_run0 :=
  box27686_30_gram727_run0_eq

private def box27686_30_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram727_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram727_left : Option (Grid 12) := box27686_30_gram727_leftRows.map Grid.ofRows
private theorem box27686_30_gram727_left_eq : splitChild? row27686Orientation.signs box27686_30_gram727_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram727_left := by decide +kernel

private def box27686_30_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram727_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram727_right : Option (Grid 12) := box27686_30_gram727_rightRows.map Grid.ofRows
private theorem box27686_30_gram727_right_eq : splitChild? row27686Orientation.signs box27686_30_gram727_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram727_right := by decide +kernel

private def box27686_30_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram727_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b3a9a9b8b7a8b2a8b398b2658793a9739873b573a2738273527382a1ba81b781537132709740b7a8b398b19887a375a387939873a2732173a371537170313270))).map Grid.toRows)
private def box27686_30_gram728_run0 : Option (Grid 12) := box27686_30_gram728_run0Rows.map Grid.ofRows
private theorem box27686_30_gram728_run0_eq : (box27686_30_gram727_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b3a9a9b8b7a8b2a8b398b2658793a9739873b573a2738273527382a1ba81b781537132709740b7a8b398b19887a375a387939873a2732173a371537170313270)) = box27686_30_gram728_run0 := by decide +kernel

private def box27686_30_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram728_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b732))).map Grid.toRows)
private def box27686_30_gram728_run32 : Option (Grid 12) := box27686_30_gram728_run32Rows.map Grid.ofRows
private theorem box27686_30_gram728_run32_eq : (box27686_30_gram728_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b732)) = box27686_30_gram728_run32 := by decide +kernel

private theorem box27686_30_gram728_run : box27686_30_gram727_left.bind (run row27686Orientation.signs 36 0x52b6b265b573b732b3a9a9b8b7a8b2a8b398b2658793a9739873b573a2738273527382a1ba81b781537132709740b7a8b398b19887a375a387939873a2732173a371537170313270) = box27686_30_gram728_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b732b3a9a9b8b7a8b2a8b398b2658793a9739873b573a2738273527382a1ba81b781537132709740b7a8b398b19887a375a387939873a2732173a371537170313270 box27686_30_gram728_run0_eq (box27686_30_gram728_run32_eq)

def box27686_30_gram728 : Tree 12 := .close 36 0x52b6b265b573b732b3a9a9b8b7a8b2a8b398b2658793a9739873b573a2738273527382a1ba81b781537132709740b7a8b398b19887a375a387939873a2732173a371537170313270
private theorem box27686_30_gram728_checked : box27686_30_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram727_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram728_run (by decide +kernel)

private def box27686_30_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram727_right.bind (run row27686Orientation.signs 32 0x7053537250727052753252b6b573b732503132a0b7a8b2a8b398b26587939873b573a273827352735073ba81b7815371a03132a032709740b7a8b3a8b398b19887a375a381a3879398739173a073a37153717031))).map Grid.toRows)
private def box27686_30_gram729_run0 : Option (Grid 12) := box27686_30_gram729_run0Rows.map Grid.ofRows
private theorem box27686_30_gram729_run0_eq : (box27686_30_gram727_right.bind (run row27686Orientation.signs 32 0x7053537250727052753252b6b573b732503132a0b7a8b2a8b398b26587939873b573a273827352735073ba81b7815371a03132a032709740b7a8b3a8b398b19887a375a381a3879398739173a073a37153717031)) = box27686_30_gram729_run0 := by decide +kernel

private def box27686_30_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram729_run0.bind (run row27686Orientation.signs 10 0x7053537250727052753252b6b573b732503132a0))).map Grid.toRows)
private def box27686_30_gram729_run32 : Option (Grid 12) := box27686_30_gram729_run32Rows.map Grid.ofRows
private theorem box27686_30_gram729_run32_eq : (box27686_30_gram729_run0.bind (run row27686Orientation.signs 10 0x7053537250727052753252b6b573b732503132a0)) = box27686_30_gram729_run32 := by decide +kernel

private theorem box27686_30_gram729_run : box27686_30_gram727_right.bind (run row27686Orientation.signs 42 0x7053537250727052753252b6b573b732503132a0b7a8b2a8b398b26587939873b573a273827352735073ba81b7815371a03132a032709740b7a8b3a8b398b19887a375a381a3879398739173a073a37153717031) = box27686_30_gram729_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x7053537250727052753252b6b573b732503132a0b7a8b2a8b398b26587939873b573a273827352735073ba81b7815371a03132a032709740b7a8b3a8b398b19887a375a381a3879398739173a073a37153717031 box27686_30_gram729_run0_eq (box27686_30_gram729_run32_eq)

def box27686_30_gram729 : Tree 12 := .close 42 0x7053537250727052753252b6b573b732503132a0b7a8b2a8b398b26587939873b573a273827352735073ba81b7815371a03132a032709740b7a8b3a8b398b19887a375a381a3879398739173a073a37153717031
private theorem box27686_30_gram729_checked : box27686_30_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram727_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram729_run (by decide +kernel)

def box27686_30_gram727 : Tree 12 := .split 22 0x82a1ba81b193a273b398987332a097409140b3a887a381a390a39173a341a031a9409740a27375a1a471a371 3 7 (-19252040791285) box27686_30_gram728 box27686_30_gram729
private theorem box27686_30_gram727_checked : box27686_30_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram723_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram727_run box27686_30_gram727_left_eq box27686_30_gram727_right_eq box27686_30_gram728_checked box27686_30_gram729_checked

def box27686_30_gram723 : Tree 12 := .split 18 0x9840849384714031981087a38493a07380739853954391435471a3715371437197417031 1 10 (152108529444469) box27686_30_gram724 box27686_30_gram727
private theorem box27686_30_gram723_checked : box27686_30_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram722_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram723_run box27686_30_gram723_left_eq box27686_30_gram723_right_eq box27686_30_gram724_checked box27686_30_gram727_checked

private def box27686_30_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram722_right.bind (run row27686Orientation.signs 18 0x98408073847150314031327087a38493a0739853954385715471a3715371437197417031))).map Grid.toRows)
private def box27686_30_gram730_run0 : Option (Grid 12) := box27686_30_gram730_run0Rows.map Grid.ofRows
private theorem box27686_30_gram730_run0_eq : (box27686_30_gram722_right.bind (run row27686Orientation.signs 18 0x98408073847150314031327087a38493a0739853954385715471a3715371437197417031)) = box27686_30_gram730_run0 := by decide +kernel

private theorem box27686_30_gram730_run : box27686_30_gram722_right.bind (run row27686Orientation.signs 18 0x98408073847150314031327087a38493a0739853954385715471a3715371437197417031) = box27686_30_gram730_run0 :=
  box27686_30_gram730_run0_eq

private def box27686_30_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram730_run0 0 0 1 10 (152108529444469) false).map Grid.toRows)
private def box27686_30_gram730_left : Option (Grid 12) := box27686_30_gram730_leftRows.map Grid.ofRows
private theorem box27686_30_gram730_left_eq : splitChild? row27686Orientation.signs box27686_30_gram730_run0 0 0 1 10 (152108529444469) false = box27686_30_gram730_left := by decide +kernel

private def box27686_30_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram730_run0 0 0 1 10 (152108529444469) true).map Grid.toRows)
private def box27686_30_gram730_right : Option (Grid 12) := box27686_30_gram730_rightRows.map Grid.ofRows
private theorem box27686_30_gram730_right_eq : splitChild? row27686Orientation.signs box27686_30_gram730_run0 0 0 1 10 (152108529444469) true = box27686_30_gram730_right := by decide +kernel

private def box27686_30_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram730_left.bind (run row27686Orientation.signs 4 0xa94087a175a1a471))).map Grid.toRows)
private def box27686_30_gram731_run0 : Option (Grid 12) := box27686_30_gram731_run0Rows.map Grid.ofRows
private theorem box27686_30_gram731_run0_eq : (box27686_30_gram730_left.bind (run row27686Orientation.signs 4 0xa94087a175a1a471)) = box27686_30_gram731_run0 := by decide +kernel

private theorem box27686_30_gram731_run : box27686_30_gram730_left.bind (run row27686Orientation.signs 4 0xa94087a175a1a471) = box27686_30_gram731_run0 :=
  box27686_30_gram731_run0_eq

private def box27686_30_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram731_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram731_left : Option (Grid 12) := box27686_30_gram731_leftRows.map Grid.ofRows
private theorem box27686_30_gram731_left_eq : splitChild? row27686Orientation.signs box27686_30_gram731_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram731_left := by decide +kernel

private def box27686_30_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram731_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram731_right : Option (Grid 12) := box27686_30_gram731_rightRows.map Grid.ofRows
private theorem box27686_30_gram731_right_eq : splitChild? row27686Orientation.signs box27686_30_gram731_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram731_right := by decide +kernel

private def box27686_30_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram731_left.bind (run row27686Orientation.signs 29 0xb794b78376329740b39890a387939873635260525031a94097406320527360525371a0414031327087a375a390a35273a073a371537143717031))).map Grid.toRows)
private def box27686_30_gram732_run0 : Option (Grid 12) := box27686_30_gram732_run0Rows.map Grid.ofRows
private theorem box27686_30_gram732_run0_eq : (box27686_30_gram731_left.bind (run row27686Orientation.signs 29 0xb794b78376329740b39890a387939873635260525031a94097406320527360525371a0414031327087a375a390a35273a073a371537143717031)) = box27686_30_gram732_run0 := by decide +kernel

private theorem box27686_30_gram732_run : box27686_30_gram731_left.bind (run row27686Orientation.signs 29 0xb794b78376329740b39890a387939873635260525031a94097406320527360525371a0414031327087a375a390a35273a073a371537143717031) = box27686_30_gram732_run0 :=
  box27686_30_gram732_run0_eq

private def box27686_30_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram732_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram732_left : Option (Grid 12) := box27686_30_gram732_leftRows.map Grid.ofRows
private theorem box27686_30_gram732_left_eq : splitChild? row27686Orientation.signs box27686_30_gram732_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram732_left := by decide +kernel

private def box27686_30_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram732_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram732_right : Option (Grid 12) := box27686_30_gram732_rightRows.map Grid.ofRows
private theorem box27686_30_gram732_right_eq : splitChild? row27686Orientation.signs box27686_30_gram732_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram732_right := by decide +kernel

private def box27686_30_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram732_left.bind (run row27686Orientation.signs 32 0x875353827532825185b9b59895b6529692a398739673b5739573857382735273817321737653b79263528571537192a096703270a9409740b7a8b26587a375a392a390a3ba83b573a2735273a073765375a1a471a371637153717031))).map Grid.toRows)
private def box27686_30_gram733_run0 : Option (Grid 12) := box27686_30_gram733_run0Rows.map Grid.ofRows
private theorem box27686_30_gram733_run0_eq : (box27686_30_gram732_left.bind (run row27686Orientation.signs 32 0x875353827532825185b9b59895b6529692a398739673b5739573857382735273817321737653b79263528571537192a096703270a9409740b7a8b26587a375a392a390a3ba83b573a2735273a073765375a1a471a371637153717031)) = box27686_30_gram733_run0 := by decide +kernel

private def box27686_30_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram733_run0.bind (run row27686Orientation.signs 14 0x875353827532825185b9b59895b6529692a398739673b57395738573))).map Grid.toRows)
private def box27686_30_gram733_run32 : Option (Grid 12) := box27686_30_gram733_run32Rows.map Grid.ofRows
private theorem box27686_30_gram733_run32_eq : (box27686_30_gram733_run0.bind (run row27686Orientation.signs 14 0x875353827532825185b9b59895b6529692a398739673b57395738573)) = box27686_30_gram733_run32 := by decide +kernel

private theorem box27686_30_gram733_run : box27686_30_gram732_left.bind (run row27686Orientation.signs 46 0x875353827532825185b9b59895b6529692a398739673b5739573857382735273817321737653b79263528571537192a096703270a9409740b7a8b26587a375a392a390a3ba83b573a2735273a073765375a1a471a371637153717031) = box27686_30_gram733_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x875353827532825185b9b59895b6529692a398739673b5739573857382735273817321737653b79263528571537192a096703270a9409740b7a8b26587a375a392a390a3ba83b573a2735273a073765375a1a471a371637153717031 box27686_30_gram733_run0_eq (box27686_30_gram733_run32_eq)

def box27686_30_gram733 : Tree 12 := .close 46 0x875353827532825185b9b59895b6529692a398739673b5739573857382735273817321737653b79263528571537192a096703270a9409740b7a8b26587a375a392a390a3ba83b573a2735273a073765375a1a471a371637153717031
private theorem box27686_30_gram733_checked : box27686_30_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram732_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram733_run (by decide +kernel)

private def box27686_30_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram732_right.bind (run row27686Orientation.signs 32 0xb753b562b352b53275325371b790b7a8b2a8b3985296b265b06596a392a390a38793b0839873b5739573a27382735273b79260726352605282a19671503192a0ba903270a9409740b7a8b3a861a5a675b265b06587a375a390a3ba83a983b083b573a27352732173a07380735073a65376539143635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_30_gram734_run0 : Option (Grid 12) := box27686_30_gram734_run0Rows.map Grid.ofRows
private theorem box27686_30_gram734_run0_eq : (box27686_30_gram732_right.bind (run row27686Orientation.signs 32 0xb753b562b352b53275325371b790b7a8b2a8b3985296b265b06596a392a390a38793b0839873b5739573a27382735273b79260726352605282a19671503192a0ba903270a9409740b7a8b3a861a5a675b265b06587a375a390a3ba83a983b083b573a27352732173a07380735073a65376539143635275a1a471a371637153717031)) = box27686_30_gram734_run0 := by decide +kernel

private def box27686_30_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram734_run0.bind (run row27686Orientation.signs 32 0xb753b562b352b53275325371b790b7a8b2a8b3985296b265b06596a392a390a38793b0839873b5739573a27382735273b79260726352605282a19671503192a0ba90))).map Grid.toRows)
private def box27686_30_gram734_run32 : Option (Grid 12) := box27686_30_gram734_run32Rows.map Grid.ofRows
private theorem box27686_30_gram734_run32_eq : (box27686_30_gram734_run0.bind (run row27686Orientation.signs 32 0xb753b562b352b53275325371b790b7a8b2a8b3985296b265b06596a392a390a38793b0839873b5739573a27382735273b79260726352605282a19671503192a0ba90)) = box27686_30_gram734_run32 := by decide +kernel

private def box27686_30_gram734_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram734_run32.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_30_gram734_run64 : Option (Grid 12) := box27686_30_gram734_run64Rows.map Grid.ofRows
private theorem box27686_30_gram734_run64_eq : (box27686_30_gram734_run32.bind (run row27686Orientation.signs 1 0xb753)) = box27686_30_gram734_run64 := by decide +kernel

private theorem box27686_30_gram734_run : box27686_30_gram732_right.bind (run row27686Orientation.signs 65 0xb753b562b352b53275325371b790b7a8b2a8b3985296b265b06596a392a390a38793b0839873b5739573a27382735273b79260726352605282a19671503192a0ba903270a9409740b7a8b3a861a5a675b265b06587a375a390a3ba83a983b083b573a27352732173a07380735073a65376539143635275a1a471a371637153717031) = box27686_30_gram734_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb753b562b352b53275325371b790b7a8b2a8b3985296b265b06596a392a390a38793b0839873b5739573a27382735273b79260726352605282a19671503192a0ba903270a9409740b7a8b3a861a5a675b265b06587a375a390a3ba83a983b083b573a27352732173a07380735073a65376539143635275a1a471a371637153717031 box27686_30_gram734_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb753b562b352b53275325371b790b7a8b2a8b3985296b265b06596a392a390a38793b0839873b5739573a27382735273b79260726352605282a19671503192a0ba90 box27686_30_gram734_run32_eq (box27686_30_gram734_run64_eq))

def box27686_30_gram734 : Tree 12 := .close 65 0xb753b562b352b53275325371b790b7a8b2a8b3985296b265b06596a392a390a38793b0839873b5739573a27382735273b79260726352605282a19671503192a0ba903270a9409740b7a8b3a861a5a675b265b06587a375a390a3ba83a983b083b573a27352732173a07380735073a65376539143635275a1a471a371637153717031
private theorem box27686_30_gram734_checked : box27686_30_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram732_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram734_run (by decide +kernel)

def box27686_30_gram732 : Tree 12 := .split 29 0xb794b78376329740b39890a387939873635260525031a94097406320527360525371a0414031327087a375a390a35273a073a371537143717031 1 7 (-102854215098940) box27686_30_gram733 box27686_30_gram734
private theorem box27686_30_gram732_checked : box27686_30_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram731_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram732_run box27686_30_gram732_left_eq box27686_30_gram732_right_eq box27686_30_gram733_checked box27686_30_gram734_checked

private def box27686_30_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram731_right.bind (run row27686Orientation.signs 21 0xa9406320b398b79490a3879398735273605253713270a940974087a375a390a35273a073a37153717031))).map Grid.toRows)
private def box27686_30_gram735_run0 : Option (Grid 12) := box27686_30_gram735_run0Rows.map Grid.ofRows
private theorem box27686_30_gram735_run0_eq : (box27686_30_gram731_right.bind (run row27686Orientation.signs 21 0xa9406320b398b79490a3879398735273605253713270a940974087a375a390a35273a073a37153717031)) = box27686_30_gram735_run0 := by decide +kernel

private theorem box27686_30_gram735_run : box27686_30_gram731_right.bind (run row27686Orientation.signs 21 0xa9406320b398b79490a3879398735273605253713270a940974087a375a390a35273a073a37153717031) = box27686_30_gram735_run0 :=
  box27686_30_gram735_run0_eq

private def box27686_30_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram735_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram735_left : Option (Grid 12) := box27686_30_gram735_leftRows.map Grid.ofRows
private theorem box27686_30_gram735_left_eq : splitChild? row27686Orientation.signs box27686_30_gram735_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram735_left := by decide +kernel

private def box27686_30_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram735_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram735_right : Option (Grid 12) := box27686_30_gram735_rightRows.map Grid.ofRows
private theorem box27686_30_gram735_right_eq : splitChild? row27686Orientation.signs box27686_30_gram735_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram735_right := by decide +kernel

private def box27686_30_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram735_left.bind (run row27686Orientation.signs 32 0x9562965292a0a94096b8529692a39873967395737692635276325371a05150318621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram736_run0 : Option (Grid 12) := box27686_30_gram736_run0Rows.map Grid.ofRows
private theorem box27686_30_gram736_run0_eq : (box27686_30_gram735_left.bind (run row27686Orientation.signs 32 0x9562965292a0a94096b8529692a39873967395737692635276325371a05150318621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031)) = box27686_30_gram736_run0 := by decide +kernel

private def box27686_30_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram736_run0.bind (run row27686Orientation.signs 31 0x9562965292a0a94096b8529692a39873967395737692635276325371a05150318621632192a0a940974086b961a575a392a390a39873a273827352738173))).map Grid.toRows)
private def box27686_30_gram736_run32 : Option (Grid 12) := box27686_30_gram736_run32Rows.map Grid.ofRows
private theorem box27686_30_gram736_run32_eq : (box27686_30_gram736_run0.bind (run row27686Orientation.signs 31 0x9562965292a0a94096b8529692a39873967395737692635276325371a05150318621632192a0a940974086b961a575a392a390a39873a273827352738173)) = box27686_30_gram736_run32 := by decide +kernel

private theorem box27686_30_gram736_run : box27686_30_gram735_left.bind (run row27686Orientation.signs 63 0x9562965292a0a94096b8529692a39873967395737692635276325371a05150318621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031) = box27686_30_gram736_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x9562965292a0a94096b8529692a39873967395737692635276325371a05150318621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031 box27686_30_gram736_run0_eq (box27686_30_gram736_run32_eq)

def box27686_30_gram736 : Tree 12 := .close 63 0x9562965292a0a94096b8529692a39873967395737692635276325371a05150318621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031
private theorem box27686_30_gram736_checked : box27686_30_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram735_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram736_run (by decide +kernel)

private def box27686_30_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram735_right.bind (run row27686Orientation.signs 32 0x76517690619060a9a9b896b898b661a5a67590a3987396739173a65376926352605276325371a05150318621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b573a273827352738173217380735073a65360726352605296715371503140313270a94097409140b3a861a587a375a390a3a983b7835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram737_run0 : Option (Grid 12) := box27686_30_gram737_run0Rows.map Grid.ofRows
private theorem box27686_30_gram737_run0_eq : (box27686_30_gram735_right.bind (run row27686Orientation.signs 32 0x76517690619060a9a9b896b898b661a5a67590a3987396739173a65376926352605276325371a05150318621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b573a273827352738173217380735073a65360726352605296715371503140313270a94097409140b3a861a587a375a390a3a983b7835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_30_gram737_run0 := by decide +kernel

private def box27686_30_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram737_run0.bind (run row27686Orientation.signs 32 0x76517690619060a9a9b896b898b661a5a67590a3987396739173a65376926352605276325371a05150318621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b573a273827352738173217380735073))).map Grid.toRows)
private def box27686_30_gram737_run32 : Option (Grid 12) := box27686_30_gram737_run32Rows.map Grid.ofRows
private theorem box27686_30_gram737_run32_eq : (box27686_30_gram737_run0.bind (run row27686Orientation.signs 32 0x76517690619060a9a9b896b898b661a5a67590a3987396739173a65376926352605276325371a05150318621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b573a273827352738173217380735073)) = box27686_30_gram737_run32 := by decide +kernel

private def box27686_30_gram737_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram737_run32.bind (run row27686Orientation.signs 11 0x76517690619060a9a9b896b898b661a5a67590a39873))).map Grid.toRows)
private def box27686_30_gram737_run64 : Option (Grid 12) := box27686_30_gram737_run64Rows.map Grid.ofRows
private theorem box27686_30_gram737_run64_eq : (box27686_30_gram737_run32.bind (run row27686Orientation.signs 11 0x76517690619060a9a9b896b898b661a5a67590a39873)) = box27686_30_gram737_run64 := by decide +kernel

private theorem box27686_30_gram737_run : box27686_30_gram735_right.bind (run row27686Orientation.signs 75 0x76517690619060a9a9b896b898b661a5a67590a3987396739173a65376926352605276325371a05150318621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b573a273827352738173217380735073a65360726352605296715371503140313270a94097409140b3a861a587a375a390a3a983b7835273a073a65376539143635275a1a471a3716371537143717031) = box27686_30_gram737_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x76517690619060a9a9b896b898b661a5a67590a3987396739173a65376926352605276325371a05150318621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b573a273827352738173217380735073a65360726352605296715371503140313270a94097409140b3a861a587a375a390a3a983b7835273a073a65376539143635275a1a471a3716371537143717031 box27686_30_gram737_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x76517690619060a9a9b896b898b661a5a67590a3987396739173a65376926352605276325371a05150318621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b573a273827352738173217380735073 box27686_30_gram737_run32_eq (box27686_30_gram737_run64_eq))

def box27686_30_gram737 : Tree 12 := .close 75 0x76517690619060a9a9b896b898b661a5a67590a3987396739173a65376926352605276325371a05150318621632192a0ba90a940974086b961a5b06575a392a390a3b0839873b573a273827352738173217380735073a65360726352605296715371503140313270a94097409140b3a861a587a375a390a3a983b7835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_30_gram737_checked : box27686_30_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram735_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram737_run (by decide +kernel)

def box27686_30_gram735 : Tree 12 := .split 21 0xa9406320b398b79490a3879398735273605253713270a940974087a375a390a35273a073a37153717031 1 7 (-102854215098940) box27686_30_gram736 box27686_30_gram737
private theorem box27686_30_gram735_checked : box27686_30_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram731_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram735_run box27686_30_gram735_left_eq box27686_30_gram735_right_eq box27686_30_gram736_checked box27686_30_gram737_checked

def box27686_30_gram731 : Tree 12 := .split 4 0xa94087a175a1a471 3 7 (-19252040791285) box27686_30_gram732 box27686_30_gram735
private theorem box27686_30_gram731_checked : box27686_30_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram730_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram731_run box27686_30_gram731_left_eq box27686_30_gram731_right_eq box27686_30_gram732_checked box27686_30_gram735_checked

private def box27686_30_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram730_right.bind (run row27686Orientation.signs 32 0x52732173605296a092a032a0a9409740a620a2735273a653635260525371a03132a0632087a375a321a390a3527360525371a341a03132a0a940a273527375a1a471a371a031))).map Grid.toRows)
private def box27686_30_gram738_run0 : Option (Grid 12) := box27686_30_gram738_run0Rows.map Grid.ofRows
private theorem box27686_30_gram738_run0_eq : (box27686_30_gram730_right.bind (run row27686Orientation.signs 32 0x52732173605296a092a032a0a9409740a620a2735273a653635260525371a03132a0632087a375a321a390a3527360525371a341a03132a0a940a273527375a1a471a371a031)) = box27686_30_gram738_run0 := by decide +kernel

private def box27686_30_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram738_run0.bind (run row27686Orientation.signs 3 0x527321736052))).map Grid.toRows)
private def box27686_30_gram738_run32 : Option (Grid 12) := box27686_30_gram738_run32Rows.map Grid.ofRows
private theorem box27686_30_gram738_run32_eq : (box27686_30_gram738_run0.bind (run row27686Orientation.signs 3 0x527321736052)) = box27686_30_gram738_run32 := by decide +kernel

private theorem box27686_30_gram738_run : box27686_30_gram730_right.bind (run row27686Orientation.signs 35 0x52732173605296a092a032a0a9409740a620a2735273a653635260525371a03132a0632087a375a321a390a3527360525371a341a03132a0a940a273527375a1a471a371a031) = box27686_30_gram738_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52732173605296a092a032a0a9409740a620a2735273a653635260525371a03132a0632087a375a321a390a3527360525371a341a03132a0a940a273527375a1a471a371a031 box27686_30_gram738_run0_eq (box27686_30_gram738_run32_eq)

private def box27686_30_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram738_run32 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram738_left : Option (Grid 12) := box27686_30_gram738_leftRows.map Grid.ofRows
private theorem box27686_30_gram738_left_eq : splitChild? row27686Orientation.signs box27686_30_gram738_run32 0 0 3 7 (-19252040791285) false = box27686_30_gram738_left := by decide +kernel

private def box27686_30_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram738_run32 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram738_right : Option (Grid 12) := box27686_30_gram738_rightRows.map Grid.ofRows
private theorem box27686_30_gram738_right_eq : splitChild? row27686Orientation.signs box27686_30_gram738_run32 0 0 3 7 (-19252040791285) true = box27686_30_gram738_right := by decide +kernel

private def box27686_30_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram738_left.bind (run row27686Orientation.signs 32 0x926592a39573a2735273a9539562965275a1a3715371962192a032a0529661a596a375a371a321a390a39573a2735273a17391732173a0736352a371537170316321))).map Grid.toRows)
private def box27686_30_gram739_run0 : Option (Grid 12) := box27686_30_gram739_run0Rows.map Grid.ofRows
private theorem box27686_30_gram739_run0_eq : (box27686_30_gram738_left.bind (run row27686Orientation.signs 32 0x926592a39573a2735273a9539562965275a1a3715371962192a032a0529661a596a375a371a321a390a39573a2735273a17391732173a0736352a371537170316321)) = box27686_30_gram739_run0 := by decide +kernel

private def box27686_30_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram739_run0.bind (run row27686Orientation.signs 1 0x9265))).map Grid.toRows)
private def box27686_30_gram739_run32 : Option (Grid 12) := box27686_30_gram739_run32Rows.map Grid.ofRows
private theorem box27686_30_gram739_run32_eq : (box27686_30_gram739_run0.bind (run row27686Orientation.signs 1 0x9265)) = box27686_30_gram739_run32 := by decide +kernel

private theorem box27686_30_gram739_run : box27686_30_gram738_left.bind (run row27686Orientation.signs 33 0x926592a39573a2735273a9539562965275a1a3715371962192a032a0529661a596a375a371a321a390a39573a2735273a17391732173a0736352a371537170316321) = box27686_30_gram739_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x926592a39573a2735273a9539562965275a1a3715371962192a032a0529661a596a375a371a321a390a39573a2735273a17391732173a0736352a371537170316321 box27686_30_gram739_run0_eq (box27686_30_gram739_run32_eq)

def box27686_30_gram739 : Tree 12 := .close 33 0x926592a39573a2735273a9539562965275a1a3715371962192a032a0529661a596a375a371a321a390a39573a2735273a17391732173a0736352a371537170316321
private theorem box27686_30_gram739_checked : box27686_30_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram738_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram739_run (by decide +kernel)

private def box27686_30_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram738_right.bind (run row27686Orientation.signs 32 0x9562965292a096b852969573a273527395625371a0319621862192a032a0a9409740914086b961a596a375a381a390a39873a273827352732173a073a6536352a371537170316321a620))).map Grid.toRows)
private def box27686_30_gram740_run0 : Option (Grid 12) := box27686_30_gram740_run0Rows.map Grid.ofRows
private theorem box27686_30_gram740_run0_eq : (box27686_30_gram738_right.bind (run row27686Orientation.signs 32 0x9562965292a096b852969573a273527395625371a0319621862192a032a0a9409740914086b961a596a375a381a390a39873a273827352732173a073a6536352a371537170316321a620)) = box27686_30_gram740_run0 := by decide +kernel

private def box27686_30_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram740_run0.bind (run row27686Orientation.signs 5 0x9562965292a096b85296))).map Grid.toRows)
private def box27686_30_gram740_run32 : Option (Grid 12) := box27686_30_gram740_run32Rows.map Grid.ofRows
private theorem box27686_30_gram740_run32_eq : (box27686_30_gram740_run0.bind (run row27686Orientation.signs 5 0x9562965292a096b85296)) = box27686_30_gram740_run32 := by decide +kernel

private theorem box27686_30_gram740_run : box27686_30_gram738_right.bind (run row27686Orientation.signs 37 0x9562965292a096b852969573a273527395625371a0319621862192a032a0a9409740914086b961a596a375a381a390a39873a273827352732173a073a6536352a371537170316321a620) = box27686_30_gram740_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9562965292a096b852969573a273527395625371a0319621862192a032a0a9409740914086b961a596a375a381a390a39873a273827352732173a073a6536352a371537170316321a620 box27686_30_gram740_run0_eq (box27686_30_gram740_run32_eq)

def box27686_30_gram740 : Tree 12 := .close 37 0x9562965292a096b852969573a273527395625371a0319621862192a032a0a9409740914086b961a596a375a381a390a39873a273827352732173a073a6536352a371537170316321a620
private theorem box27686_30_gram740_checked : box27686_30_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram738_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram740_run (by decide +kernel)

def box27686_30_gram738 : Tree 12 := .split 35 0x52732173605296a092a032a0a9409740a620a2735273a653635260525371a03132a0632087a375a321a390a3527360525371a341a03132a0a940a273527375a1a471a371a031 3 7 (-19252040791285) box27686_30_gram739 box27686_30_gram740
private theorem box27686_30_gram738_checked : box27686_30_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram730_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram738_run box27686_30_gram738_left_eq box27686_30_gram738_right_eq box27686_30_gram739_checked box27686_30_gram740_checked

def box27686_30_gram730 : Tree 12 := .split 18 0x98408073847150314031327087a38493a0739853954385715471a3715371437197417031 1 10 (152108529444469) box27686_30_gram731 box27686_30_gram738
private theorem box27686_30_gram730_checked : box27686_30_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram722_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram730_run box27686_30_gram730_left_eq box27686_30_gram730_right_eq box27686_30_gram731_checked box27686_30_gram738_checked

def box27686_30_gram722 : Tree 12 := .split 3 0x87a375a3a371 1 7 (-108467895340889) box27686_30_gram723 box27686_30_gram730
theorem box27686_30_gram722_checked : box27686_30_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram721_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram722_run box27686_30_gram722_left_eq box27686_30_gram722_right_eq box27686_30_gram723_checked box27686_30_gram730_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
