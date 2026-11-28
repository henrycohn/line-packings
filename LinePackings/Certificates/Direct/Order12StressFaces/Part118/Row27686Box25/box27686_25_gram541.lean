module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram541_run : box27686_25_gram540_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram540_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram540_left

private def box27686_25_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram540_left 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram541_left : Option (Grid 12) := box27686_25_gram541_leftRows.map Grid.ofRows
private theorem box27686_25_gram541_left_eq : splitChild? row27686Orientation.signs box27686_25_gram540_left 0 0 1 7 (-106521794291262) false = box27686_25_gram541_left := by decide +kernel

private def box27686_25_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram540_left 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram541_right : Option (Grid 12) := box27686_25_gram541_rightRows.map Grid.ofRows
private theorem box27686_25_gram541_right_eq : splitChild? row27686Orientation.signs box27686_25_gram540_left 0 0 1 7 (-106521794291262) true = box27686_25_gram541_right := by decide +kernel

private def box27686_25_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram541_left.bind (run row27686Orientation.signs 18 0x84939840849380739871847184314031a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_25_gram542_run0 : Option (Grid 12) := box27686_25_gram542_run0Rows.map Grid.ofRows
private theorem box27686_25_gram542_run0_eq : (box27686_25_gram541_left.bind (run row27686Orientation.signs 18 0x84939840849380739871847184314031a940974087a3a0739143a471a371437197417031)) = box27686_25_gram542_run0 := by decide +kernel

private theorem box27686_25_gram542_run : box27686_25_gram541_left.bind (run row27686Orientation.signs 18 0x84939840849380739871847184314031a940974087a3a0739143a471a371437197417031) = box27686_25_gram542_run0 :=
  box27686_25_gram542_run0_eq

private def box27686_25_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram542_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram542_left : Option (Grid 12) := box27686_25_gram542_leftRows.map Grid.ofRows
private theorem box27686_25_gram542_left_eq : splitChild? row27686Orientation.signs box27686_25_gram542_run0 0 0 1 10 (129175673960916) false = box27686_25_gram542_left := by decide +kernel

private def box27686_25_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram542_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram542_right : Option (Grid 12) := box27686_25_gram542_rightRows.map Grid.ofRows
private theorem box27686_25_gram542_right_eq : splitChild? row27686Orientation.signs box27686_25_gram542_run0 0 0 1 10 (129175673960916) true = box27686_25_gram542_right := by decide +kernel

private def box27686_25_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram542_left.bind (run row27686Orientation.signs 17 0x40a880a7a09480a38793a983a341a041a490a9409840a09490a3a983a471a371a041))).map Grid.toRows)
private def box27686_25_gram543_run0 : Option (Grid 12) := box27686_25_gram543_run0Rows.map Grid.ofRows
private theorem box27686_25_gram543_run0_eq : (box27686_25_gram542_left.bind (run row27686Orientation.signs 17 0x40a880a7a09480a38793a983a341a041a490a9409840a09490a3a983a471a371a041)) = box27686_25_gram543_run0 := by decide +kernel

private theorem box27686_25_gram543_run : box27686_25_gram542_left.bind (run row27686Orientation.signs 17 0x40a880a7a09480a38793a983a341a041a490a9409840a09490a3a983a471a371a041) = box27686_25_gram543_run0 :=
  box27686_25_gram543_run0_eq

def box27686_25_gram543 : Tree 12 := .close 17 0x40a880a7a09480a38793a983a341a041a490a9409840a09490a3a983a471a371a041
private theorem box27686_25_gram543_checked : box27686_25_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram542_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram543_run (by decide +kernel)

private def box27686_25_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram542_right.bind (run row27686Orientation.signs 22 0xa940b39890a39873a0515031a94087a38793a9835371a341a0415041974090a3a98375a154a1a471a371a041))).map Grid.toRows)
private def box27686_25_gram544_run0 : Option (Grid 12) := box27686_25_gram544_run0Rows.map Grid.ofRows
private theorem box27686_25_gram544_run0_eq : (box27686_25_gram542_right.bind (run row27686Orientation.signs 22 0xa940b39890a39873a0515031a94087a38793a9835371a341a0415041974090a3a98375a154a1a471a371a041)) = box27686_25_gram544_run0 := by decide +kernel

private theorem box27686_25_gram544_run : box27686_25_gram542_right.bind (run row27686Orientation.signs 22 0xa940b39890a39873a0515031a94087a38793a9835371a341a0415041974090a3a98375a154a1a471a371a041) = box27686_25_gram544_run0 :=
  box27686_25_gram544_run0_eq

private def box27686_25_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram544_run0 0 0 3 7 (-21638808480306) false).map Grid.toRows)
private def box27686_25_gram544_left : Option (Grid 12) := box27686_25_gram544_leftRows.map Grid.ofRows
private theorem box27686_25_gram544_left_eq : splitChild? row27686Orientation.signs box27686_25_gram544_run0 0 0 3 7 (-21638808480306) false = box27686_25_gram544_left := by decide +kernel

private def box27686_25_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram544_run0 0 0 3 7 (-21638808480306) true).map Grid.toRows)
private def box27686_25_gram544_right : Option (Grid 12) := box27686_25_gram544_rightRows.map Grid.ofRows
private theorem box27686_25_gram544_right_eq : splitChild? row27686Orientation.signs box27686_25_gram544_run0 0 0 3 7 (-21638808480306) true = box27686_25_gram544_right := by decide +kernel

private def box27686_25_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram544_left.bind (run row27686Orientation.signs 32 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a39873b573b1738173ba32b732a9409740b7a8b1a5b375b2658793ba83b783b573a273827352732173403132709740b3a9b398b79497a387a3a983b7839873a371537143717031))).map Grid.toRows)
private def box27686_25_gram545_run0 : Option (Grid 12) := box27686_25_gram545_run0Rows.map Grid.ofRows
private theorem box27686_25_gram545_run0_eq : (box27686_25_gram544_left.bind (run row27686Orientation.signs 32 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a39873b573b1738173ba32b732a9409740b7a8b1a5b375b2658793ba83b783b573a273827352732173403132709740b3a9b398b79497a387a3a983b7839873a371537143717031)) = box27686_25_gram545_run0 := by decide +kernel

private def box27686_25_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram545_run0.bind (run row27686Orientation.signs 17 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a39873b573b173))).map Grid.toRows)
private def box27686_25_gram545_run32 : Option (Grid 12) := box27686_25_gram545_run32Rows.map Grid.ofRows
private theorem box27686_25_gram545_run32_eq : (box27686_25_gram545_run0.bind (run row27686Orientation.signs 17 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a39873b573b173)) = box27686_25_gram545_run32 := by decide +kernel

private theorem box27686_25_gram545_run : box27686_25_gram544_left.bind (run row27686Orientation.signs 49 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a39873b573b1738173ba32b732a9409740b7a8b1a5b375b2658793ba83b783b573a273827352732173403132709740b3a9b398b79497a387a3a983b7839873a371537143717031) = box27686_25_gram545_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a39873b573b1738173ba32b732a9409740b7a8b1a5b375b2658793ba83b783b573a273827352732173403132709740b3a9b398b79497a387a3a983b7839873a371537143717031 box27686_25_gram545_run0_eq (box27686_25_gram545_run32_eq)

def box27686_25_gram545 : Tree 12 := .close 49 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a39873b573b1738173ba32b732a9409740b7a8b1a5b375b2658793ba83b783b573a273827352732173403132709740b3a9b398b79497a387a3a983b7839873a371537143717031
private theorem box27686_25_gram545_checked : box27686_25_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram545_run (by decide +kernel)

private def box27686_25_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram544_right.bind (run row27686Orientation.signs 32 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a3b5738273b1738173ba32b732b3a9b1a5b375b2658793b7839873b573a273527321733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031))).map Grid.toRows)
private def box27686_25_gram546_run0 : Option (Grid 12) := box27686_25_gram546_run0Rows.map Grid.ofRows
private theorem box27686_25_gram546_run0_eq : (box27686_25_gram544_right.bind (run row27686Orientation.signs 32 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a3b5738273b1738173ba32b732b3a9b1a5b375b2658793b7839873b573a273527321733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031)) = box27686_25_gram546_run0 := by decide +kernel

private def box27686_25_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram546_run0.bind (run row27686Orientation.signs 15 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a3b573))).map Grid.toRows)
private def box27686_25_gram546_run32 : Option (Grid 12) := box27686_25_gram546_run32Rows.map Grid.ofRows
private theorem box27686_25_gram546_run32_eq : (box27686_25_gram546_run0.bind (run row27686Orientation.signs 15 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a3b573)) = box27686_25_gram546_run32 := by decide +kernel

private theorem box27686_25_gram546_run : box27686_25_gram544_right.bind (run row27686Orientation.signs 47 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a3b5738273b1738173ba32b732b3a9b1a5b375b2658793b7839873b573a273527321733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031) = box27686_25_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a3b5738273b1738173ba32b732b3a9b1a5b375b2658793b7839873b573a273527321733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031 box27686_25_gram546_run0_eq (box27686_25_gram546_run32_eq)

def box27686_25_gram546 : Tree 12 := .close 47 0xb253b562b532b281b3a9a9b8a3b8ba9852b6b1a5b375b265b7a3b2a3b5738273b1738173ba32b732b3a9b1a5b375b2658793b7839873b573a273527321733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031
private theorem box27686_25_gram546_checked : box27686_25_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram544_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram546_run (by decide +kernel)

def box27686_25_gram544 : Tree 12 := .split 22 0xa940b39890a39873a0515031a94087a38793a9835371a341a0415041974090a3a98375a154a1a471a371a041 3 7 (-21638808480306) box27686_25_gram545 box27686_25_gram546
private theorem box27686_25_gram544_checked : box27686_25_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram544_run box27686_25_gram544_left_eq box27686_25_gram544_right_eq box27686_25_gram545_checked box27686_25_gram546_checked

def box27686_25_gram542 : Tree 12 := .split 18 0x84939840849380739871847184314031a940974087a3a0739143a471a371437197417031 1 10 (129175673960916) box27686_25_gram543 box27686_25_gram544
private theorem box27686_25_gram542_checked : box27686_25_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram542_run box27686_25_gram542_left_eq box27686_25_gram542_right_eq box27686_25_gram543_checked box27686_25_gram544_checked

private def box27686_25_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram541_right.bind (run row27686Orientation.signs 13 0x8471983184314031327087a39143a072a471a371437197417031))).map Grid.toRows)
private def box27686_25_gram547_run0 : Option (Grid 12) := box27686_25_gram547_run0Rows.map Grid.ofRows
private theorem box27686_25_gram547_run0_eq : (box27686_25_gram541_right.bind (run row27686Orientation.signs 13 0x8471983184314031327087a39143a072a471a371437197417031)) = box27686_25_gram547_run0 := by decide +kernel

private theorem box27686_25_gram547_run : box27686_25_gram541_right.bind (run row27686Orientation.signs 13 0x8471983184314031327087a39143a072a471a371437197417031) = box27686_25_gram547_run0 :=
  box27686_25_gram547_run0_eq

private def box27686_25_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram547_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram547_left : Option (Grid 12) := box27686_25_gram547_leftRows.map Grid.ofRows
private theorem box27686_25_gram547_left_eq : splitChild? row27686Orientation.signs box27686_25_gram547_run0 0 0 1 10 (129175673960916) false = box27686_25_gram547_left := by decide +kernel

private def box27686_25_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram547_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram547_right : Option (Grid 12) := box27686_25_gram547_rightRows.map Grid.ofRows
private theorem box27686_25_gram547_right_eq : splitChild? row27686Orientation.signs box27686_25_gram547_run0 0 0 1 10 (129175673960916) true = box27686_25_gram547_right := by decide +kernel

private def box27686_25_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram547_left.bind (run row27686Orientation.signs 32 0xb3a8b375ba93b793ba83b783b573b732b7a8b375b265b573ba32b732b7a8b265b573b792b352ba32b7a8b398b2659873b5735273ba81b78132709740b3a9b198b193817370515041503192a0a940b398b79497a392a390a38793a983987354715371a041a9409840974087a380a38493a27375a1a471a371a041))).map Grid.toRows)
private def box27686_25_gram548_run0 : Option (Grid 12) := box27686_25_gram548_run0Rows.map Grid.ofRows
private theorem box27686_25_gram548_run0_eq : (box27686_25_gram547_left.bind (run row27686Orientation.signs 32 0xb3a8b375ba93b793ba83b783b573b732b7a8b375b265b573ba32b732b7a8b265b573b792b352ba32b7a8b398b2659873b5735273ba81b78132709740b3a9b198b193817370515041503192a0a940b398b79497a392a390a38793a983987354715371a041a9409840974087a380a38493a27375a1a471a371a041)) = box27686_25_gram548_run0 := by decide +kernel

private def box27686_25_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram548_run0.bind (run row27686Orientation.signs 29 0xb3a8b375ba93b793ba83b783b573b732b7a8b375b265b573ba32b732b7a8b265b573b792b352ba32b7a8b398b2659873b5735273ba81b7813270))).map Grid.toRows)
private def box27686_25_gram548_run32 : Option (Grid 12) := box27686_25_gram548_run32Rows.map Grid.ofRows
private theorem box27686_25_gram548_run32_eq : (box27686_25_gram548_run0.bind (run row27686Orientation.signs 29 0xb3a8b375ba93b793ba83b783b573b732b7a8b375b265b573ba32b732b7a8b265b573b792b352ba32b7a8b398b2659873b5735273ba81b7813270)) = box27686_25_gram548_run32 := by decide +kernel

private theorem box27686_25_gram548_run : box27686_25_gram547_left.bind (run row27686Orientation.signs 61 0xb3a8b375ba93b793ba83b783b573b732b7a8b375b265b573ba32b732b7a8b265b573b792b352ba32b7a8b398b2659873b5735273ba81b78132709740b3a9b198b193817370515041503192a0a940b398b79497a392a390a38793a983987354715371a041a9409840974087a380a38493a27375a1a471a371a041) = box27686_25_gram548_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb3a8b375ba93b793ba83b783b573b732b7a8b375b265b573ba32b732b7a8b265b573b792b352ba32b7a8b398b2659873b5735273ba81b78132709740b3a9b198b193817370515041503192a0a940b398b79497a392a390a38793a983987354715371a041a9409840974087a380a38493a27375a1a471a371a041 box27686_25_gram548_run0_eq (box27686_25_gram548_run32_eq)

def box27686_25_gram548 : Tree 12 := .close 61 0xb3a8b375ba93b793ba83b783b573b732b7a8b375b265b573ba32b732b7a8b265b573b792b352ba32b7a8b398b2659873b5735273ba81b78132709740b3a9b198b193817370515041503192a0a940b398b79497a392a390a38793a983987354715371a041a9409840974087a380a38493a27375a1a471a371a041
private theorem box27686_25_gram548_checked : box27686_25_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram547_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram548_run (by decide +kernel)

private def box27686_25_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram547_right.bind (run row27686Orientation.signs 11 0x60525031a940974052735371984080a3849375a1a041))).map Grid.toRows)
private def box27686_25_gram549_run0 : Option (Grid 12) := box27686_25_gram549_run0Rows.map Grid.ofRows
private theorem box27686_25_gram549_run0_eq : (box27686_25_gram547_right.bind (run row27686Orientation.signs 11 0x60525031a940974052735371984080a3849375a1a041)) = box27686_25_gram549_run0 := by decide +kernel

private theorem box27686_25_gram549_run : box27686_25_gram547_right.bind (run row27686Orientation.signs 11 0x60525031a940974052735371984080a3849375a1a041) = box27686_25_gram549_run0 :=
  box27686_25_gram549_run0_eq

private def box27686_25_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram549_run0 0 0 3 7 (-21638808480306) false).map Grid.toRows)
private def box27686_25_gram549_left : Option (Grid 12) := box27686_25_gram549_leftRows.map Grid.ofRows
private theorem box27686_25_gram549_left_eq : splitChild? row27686Orientation.signs box27686_25_gram549_run0 0 0 3 7 (-21638808480306) false = box27686_25_gram549_left := by decide +kernel

private def box27686_25_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram549_run0 0 0 3 7 (-21638808480306) true).map Grid.toRows)
private def box27686_25_gram549_right : Option (Grid 12) := box27686_25_gram549_rightRows.map Grid.ofRows
private theorem box27686_25_gram549_right_eq : splitChild? row27686Orientation.signs box27686_25_gram549_run0 0 0 3 7 (-21638808480306) true = box27686_25_gram549_right := by decide +kernel

private def box27686_25_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram549_left.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b732b265b573b792b352973192a0a9409140a9b8b7a8b2659083b5738091ba81b781b398b198b794b193987391738173973197409140b39892a3879390839873a27352738073a0419731403132709740914087a38793a983a371537143717031))).map Grid.toRows)
private def box27686_25_gram550_run0 : Option (Grid 12) := box27686_25_gram550_run0Rows.map Grid.ofRows
private theorem box27686_25_gram550_run0_eq : (box27686_25_gram549_left.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b732b265b573b792b352973192a0a9409140a9b8b7a8b2659083b5738091ba81b781b398b198b794b193987391738173973197409140b39892a3879390839873a27352738073a0419731403132709740914087a38793a983a371537143717031)) = box27686_25_gram550_run0 := by decide +kernel

private def box27686_25_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram550_run0.bind (run row27686Orientation.signs 20 0x43b9b375b793b375b732b265b573b792b352973192a0a9409140a9b8b7a8b2659083b5738091ba81))).map Grid.toRows)
private def box27686_25_gram550_run32 : Option (Grid 12) := box27686_25_gram550_run32Rows.map Grid.ofRows
private theorem box27686_25_gram550_run32_eq : (box27686_25_gram550_run0.bind (run row27686Orientation.signs 20 0x43b9b375b793b375b732b265b573b792b352973192a0a9409140a9b8b7a8b2659083b5738091ba81)) = box27686_25_gram550_run32 := by decide +kernel

private theorem box27686_25_gram550_run : box27686_25_gram549_left.bind (run row27686Orientation.signs 52 0x43b9b375b793b375b732b265b573b792b352973192a0a9409140a9b8b7a8b2659083b5738091ba81b781b398b198b794b193987391738173973197409140b39892a3879390839873a27352738073a0419731403132709740914087a38793a983a371537143717031) = box27686_25_gram550_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x43b9b375b793b375b732b265b573b792b352973192a0a9409140a9b8b7a8b2659083b5738091ba81b781b398b198b794b193987391738173973197409140b39892a3879390839873a27352738073a0419731403132709740914087a38793a983a371537143717031 box27686_25_gram550_run0_eq (box27686_25_gram550_run32_eq)

def box27686_25_gram550 : Tree 12 := .close 52 0x43b9b375b793b375b732b265b573b792b352973192a0a9409140a9b8b7a8b2659083b5738091ba81b781b398b198b794b193987391738173973197409140b39892a3879390839873a27352738073a0419731403132709740914087a38793a983a371537143717031
private theorem box27686_25_gram550_checked : box27686_25_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram549_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram550_run (by decide +kernel)

private def box27686_25_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram549_right.bind (run row27686Orientation.signs 12 0x6052b398987352733270632097a387a38793a983a3717031))).map Grid.toRows)
private def box27686_25_gram551_run0 : Option (Grid 12) := box27686_25_gram551_run0Rows.map Grid.ofRows
private theorem box27686_25_gram551_run0_eq : (box27686_25_gram549_right.bind (run row27686Orientation.signs 12 0x6052b398987352733270632097a387a38793a983a3717031)) = box27686_25_gram551_run0 := by decide +kernel

private theorem box27686_25_gram551_run : box27686_25_gram549_right.bind (run row27686Orientation.signs 12 0x6052b398987352733270632097a387a38793a983a3717031) = box27686_25_gram551_run0 :=
  box27686_25_gram551_run0_eq

private def box27686_25_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram551_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram551_left : Option (Grid 12) := box27686_25_gram551_leftRows.map Grid.ofRows
private theorem box27686_25_gram551_left_eq : splitChild? row27686Orientation.signs box27686_25_gram551_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram551_left := by decide +kernel

private def box27686_25_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram551_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram551_right : Option (Grid 12) := box27686_25_gram551_rightRows.map Grid.ofRows
private theorem box27686_25_gram551_right_eq : splitChild? row27686Orientation.signs box27686_25_gram551_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram551_right := by decide +kernel

private def box27686_25_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram551_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a35273a6539562635295715371962192a096703270a9409740914061a5917497a392a390a3a983a27352732173a073a6537653635275a1a471a37153717031))).map Grid.toRows)
private def box27686_25_gram552_run0 : Option (Grid 12) := box27686_25_gram552_run0Rows.map Grid.ofRows
private theorem box27686_25_gram552_run0_eq : (box27686_25_gram551_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a35273a6539562635295715371962192a096703270a9409740914061a5917497a392a390a3a983a27352732173a073a6537653635275a1a471a37153717031)) = box27686_25_gram552_run0 := by decide +kernel

private def box27686_25_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram552_run0.bind (run row27686Orientation.signs 3 0x529696a5a675))).map Grid.toRows)
private def box27686_25_gram552_run32 : Option (Grid 12) := box27686_25_gram552_run32Rows.map Grid.ofRows
private theorem box27686_25_gram552_run32_eq : (box27686_25_gram552_run0.bind (run row27686Orientation.signs 3 0x529696a5a675)) = box27686_25_gram552_run32 := by decide +kernel

private theorem box27686_25_gram552_run : box27686_25_gram551_left.bind (run row27686Orientation.signs 35 0x529696a5a67592a35273a6539562635295715371962192a096703270a9409740914061a5917497a392a390a3a983a27352732173a073a6537653635275a1a471a37153717031) = box27686_25_gram552_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x529696a5a67592a35273a6539562635295715371962192a096703270a9409740914061a5917497a392a390a3a983a27352732173a073a6537653635275a1a471a37153717031 box27686_25_gram552_run0_eq (box27686_25_gram552_run32_eq)

def box27686_25_gram552 : Tree 12 := .close 35 0x529696a5a67592a35273a6539562635295715371962192a096703270a9409740914061a5917497a392a390a3a983a27352732173a073a6537653635275a1a471a37153717031
private theorem box27686_25_gram552_checked : box27686_25_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram551_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram552_run (by decide +kernel)

private def box27686_25_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram551_right.bind (run row27686Orientation.signs 27 0x85b9b59895b698739673b57395738573b7927692967276328571537132709740b79497a387a392a3a983a273635275a1a37163717031))).map Grid.toRows)
private def box27686_25_gram553_run0 : Option (Grid 12) := box27686_25_gram553_run0Rows.map Grid.ofRows
private theorem box27686_25_gram553_run0_eq : (box27686_25_gram551_right.bind (run row27686Orientation.signs 27 0x85b9b59895b698739673b57395738573b7927692967276328571537132709740b79497a387a392a3a983a273635275a1a37163717031)) = box27686_25_gram553_run0 := by decide +kernel

private theorem box27686_25_gram553_run : box27686_25_gram551_right.bind (run row27686Orientation.signs 27 0x85b9b59895b698739673b57395738573b7927692967276328571537132709740b79497a387a392a3a983a273635275a1a37163717031) = box27686_25_gram553_run0 :=
  box27686_25_gram553_run0_eq

def box27686_25_gram553 : Tree 12 := .close 27 0x85b9b59895b698739673b57395738573b7927692967276328571537132709740b79497a387a392a3a983a273635275a1a37163717031
private theorem box27686_25_gram553_checked : box27686_25_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram553_run (by decide +kernel)

def box27686_25_gram551 : Tree 12 := .split 12 0x6052b398987352733270632097a387a38793a983a3717031 1 7 (-100851307866963) box27686_25_gram552 box27686_25_gram553
private theorem box27686_25_gram551_checked : box27686_25_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram549_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram551_run box27686_25_gram551_left_eq box27686_25_gram551_right_eq box27686_25_gram552_checked box27686_25_gram553_checked

def box27686_25_gram549 : Tree 12 := .split 11 0x60525031a940974052735371984080a3849375a1a041 3 7 (-21638808480306) box27686_25_gram550 box27686_25_gram551
private theorem box27686_25_gram549_checked : box27686_25_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram547_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram549_run box27686_25_gram549_left_eq box27686_25_gram549_right_eq box27686_25_gram550_checked box27686_25_gram551_checked

def box27686_25_gram547 : Tree 12 := .split 13 0x8471983184314031327087a39143a072a471a371437197417031 1 10 (129175673960916) box27686_25_gram548 box27686_25_gram549
private theorem box27686_25_gram547_checked : box27686_25_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram547_run box27686_25_gram547_left_eq box27686_25_gram547_right_eq box27686_25_gram548_checked box27686_25_gram549_checked

def box27686_25_gram541 : Tree 12 := .split 0 0x0 1 7 (-106521794291262) box27686_25_gram542 box27686_25_gram547
theorem box27686_25_gram541_checked : box27686_25_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram541_run box27686_25_gram541_left_eq box27686_25_gram541_right_eq box27686_25_gram542_checked box27686_25_gram547_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
