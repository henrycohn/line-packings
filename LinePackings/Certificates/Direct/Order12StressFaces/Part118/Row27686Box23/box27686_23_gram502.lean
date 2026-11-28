module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram501_left.bind (run row27686Orientation.signs 9 0x974198314031327075a38073914343717031))).map Grid.toRows)
private def box27686_23_gram502_run0 : Option (Grid 12) := box27686_23_gram502_run0Rows.map Grid.ofRows
private theorem box27686_23_gram502_run0_eq : (box27686_23_gram501_left.bind (run row27686Orientation.signs 9 0x974198314031327075a38073914343717031)) = box27686_23_gram502_run0 := by decide +kernel

private theorem box27686_23_gram502_run : box27686_23_gram501_left.bind (run row27686Orientation.signs 9 0x974198314031327075a38073914343717031) = box27686_23_gram502_run0 :=
  box27686_23_gram502_run0_eq

private def box27686_23_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram502_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram502_left : Option (Grid 12) := box27686_23_gram502_leftRows.map Grid.ofRows
private theorem box27686_23_gram502_left_eq : splitChild? row27686Orientation.signs box27686_23_gram502_run0 0 0 1 10 (151290085734442) false = box27686_23_gram502_left := by decide +kernel

private def box27686_23_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram502_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram502_right : Option (Grid 12) := box27686_23_gram502_rightRows.map Grid.ofRows
private theorem box27686_23_gram502_right_eq : splitChild? row27686Orientation.signs box27686_23_gram502_run0 0 0 1 10 (151290085734442) true = box27686_23_gram502_right := by decide +kernel

private def box27686_23_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram502_left.bind (run row27686Orientation.signs 6 0x84a787a3a341a04187a1a471))).map Grid.toRows)
private def box27686_23_gram503_run0 : Option (Grid 12) := box27686_23_gram503_run0Rows.map Grid.ofRows
private theorem box27686_23_gram503_run0_eq : (box27686_23_gram502_left.bind (run row27686Orientation.signs 6 0x84a787a3a341a04187a1a471)) = box27686_23_gram503_run0 := by decide +kernel

private theorem box27686_23_gram503_run : box27686_23_gram502_left.bind (run row27686Orientation.signs 6 0x84a787a3a341a04187a1a471) = box27686_23_gram503_run0 :=
  box27686_23_gram503_run0_eq

private def box27686_23_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram503_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram503_left : Option (Grid 12) := box27686_23_gram503_leftRows.map Grid.ofRows
private theorem box27686_23_gram503_left_eq : splitChild? row27686Orientation.signs box27686_23_gram503_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram503_left := by decide +kernel

private def box27686_23_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram503_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram503_right : Option (Grid 12) := box27686_23_gram503_rightRows.map Grid.ofRows
private theorem box27686_23_gram503_right_eq : splitChild? row27686Orientation.signs box27686_23_gram503_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram503_right := by decide +kernel

private def box27686_23_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram503_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793a9b8b7a8b375ba93b793a940b375b573b792b26597a392a390a3b573b78192a0a9b8b7a8ba81b198b1939873927391738173a94097409140b3988793908398735273a0518041974087938493a273a04150415031403132709840974087a380a3849375a1a47184715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram504_run0 : Option (Grid 12) := box27686_23_gram504_run0Rows.map Grid.ofRows
private theorem box27686_23_gram504_run0_eq : (box27686_23_gram503_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793a9b8b7a8b375ba93b793a940b375b573b792b26597a392a390a3b573b78192a0a9b8b7a8ba81b198b1939873927391738173a94097409140b3988793908398735273a0518041974087938493a273a04150415031403132709840974087a380a3849375a1a47184715471a371537143717031)) = box27686_23_gram504_run0 := by decide +kernel

private def box27686_23_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram504_run0.bind (run row27686Orientation.signs 31 0xa3b9a3b8b397b375ba93b793a9b8b7a8b375ba93b793a940b375b573b792b26597a392a390a3b573b78192a0a9b8b7a8ba81b198b1939873927391738173))).map Grid.toRows)
private def box27686_23_gram504_run32 : Option (Grid 12) := box27686_23_gram504_run32Rows.map Grid.ofRows
private theorem box27686_23_gram504_run32_eq : (box27686_23_gram504_run0.bind (run row27686Orientation.signs 31 0xa3b9a3b8b397b375ba93b793a9b8b7a8b375ba93b793a940b375b573b792b26597a392a390a3b573b78192a0a9b8b7a8ba81b198b1939873927391738173)) = box27686_23_gram504_run32 := by decide +kernel

private theorem box27686_23_gram504_run : box27686_23_gram503_left.bind (run row27686Orientation.signs 63 0xa3b9a3b8b397b375ba93b793a9b8b7a8b375ba93b793a940b375b573b792b26597a392a390a3b573b78192a0a9b8b7a8ba81b198b1939873927391738173a94097409140b3988793908398735273a0518041974087938493a273a04150415031403132709840974087a380a3849375a1a47184715471a371537143717031) = box27686_23_gram504_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa3b9a3b8b397b375ba93b793a9b8b7a8b375ba93b793a940b375b573b792b26597a392a390a3b573b78192a0a9b8b7a8ba81b198b1939873927391738173a94097409140b3988793908398735273a0518041974087938493a273a04150415031403132709840974087a380a3849375a1a47184715471a371537143717031 box27686_23_gram504_run0_eq (box27686_23_gram504_run32_eq)

def box27686_23_gram504 : Tree 12 := .close 63 0xa3b9a3b8b397b375ba93b793a9b8b7a8b375ba93b793a940b375b573b792b26597a392a390a3b573b78192a0a9b8b7a8ba81b198b1939873927391738173a94097409140b3988793908398735273a0518041974087938493a273a04150415031403132709840974087a380a3849375a1a47184715471a371537143717031
private theorem box27686_23_gram504_checked : box27686_23_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram503_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram504_run (by decide +kernel)

private def box27686_23_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram503_right.bind (run row27686Orientation.signs 32 0xb794973191406320b39887939083987360528041974080a3879384935273a0415031403132709840974087a380a38493807375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_23_gram505_run0 : Option (Grid 12) := box27686_23_gram505_run0Rows.map Grid.ofRows
private theorem box27686_23_gram505_run0_eq : (box27686_23_gram503_right.bind (run row27686Orientation.signs 32 0xb794973191406320b39887939083987360528041974080a3879384935273a0415031403132709840974087a380a38493807375a1a4718471a371537143717031)) = box27686_23_gram505_run0 := by decide +kernel

private theorem box27686_23_gram505_run : box27686_23_gram503_right.bind (run row27686Orientation.signs 32 0xb794973191406320b39887939083987360528041974080a3879384935273a0415031403132709840974087a380a38493807375a1a4718471a371537143717031) = box27686_23_gram505_run0 :=
  box27686_23_gram505_run0_eq

private def box27686_23_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram505_run0 0 0 3 7 (-22584324645244) false).map Grid.toRows)
private def box27686_23_gram505_left : Option (Grid 12) := box27686_23_gram505_leftRows.map Grid.ofRows
private theorem box27686_23_gram505_left_eq : splitChild? row27686Orientation.signs box27686_23_gram505_run0 0 0 3 7 (-22584324645244) false = box27686_23_gram505_left := by decide +kernel

private def box27686_23_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram505_run0 0 0 3 7 (-22584324645244) true).map Grid.toRows)
private def box27686_23_gram505_right : Option (Grid 12) := box27686_23_gram505_rightRows.map Grid.ofRows
private theorem box27686_23_gram505_right_eq : splitChild? row27686Orientation.signs box27686_23_gram505_run0 0 0 3 7 (-22584324645244) true = box27686_23_gram505_right := by decide +kernel

private def box27686_23_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram505_left.bind (run row27686Orientation.signs 32 0xb753b562b352b732b261b7a8b2a8b398b198b1a561a59873b57382738173a653b7926352ba819740b398b198b265b7948793b1939873b573a2739273527391738173217353719731403192a03270a94097409140b398b79487a375a38793b78390839873a2739273a0738073a371437197317031))).map Grid.toRows)
private def box27686_23_gram506_run0 : Option (Grid 12) := box27686_23_gram506_run0Rows.map Grid.ofRows
private theorem box27686_23_gram506_run0_eq : (box27686_23_gram505_left.bind (run row27686Orientation.signs 32 0xb753b562b352b732b261b7a8b2a8b398b198b1a561a59873b57382738173a653b7926352ba819740b398b198b265b7948793b1939873b573a2739273527391738173217353719731403192a03270a94097409140b398b79487a375a38793b78390839873a2739273a0738073a371437197317031)) = box27686_23_gram506_run0 := by decide +kernel

private def box27686_23_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram506_run0.bind (run row27686Orientation.signs 26 0xb753b562b352b732b261b7a8b2a8b398b198b1a561a59873b57382738173a653b7926352ba819740b398b198b265b7948793b193))).map Grid.toRows)
private def box27686_23_gram506_run32 : Option (Grid 12) := box27686_23_gram506_run32Rows.map Grid.ofRows
private theorem box27686_23_gram506_run32_eq : (box27686_23_gram506_run0.bind (run row27686Orientation.signs 26 0xb753b562b352b732b261b7a8b2a8b398b198b1a561a59873b57382738173a653b7926352ba819740b398b198b265b7948793b193)) = box27686_23_gram506_run32 := by decide +kernel

private theorem box27686_23_gram506_run : box27686_23_gram505_left.bind (run row27686Orientation.signs 58 0xb753b562b352b732b261b7a8b2a8b398b198b1a561a59873b57382738173a653b7926352ba819740b398b198b265b7948793b1939873b573a2739273527391738173217353719731403192a03270a94097409140b398b79487a375a38793b78390839873a2739273a0738073a371437197317031) = box27686_23_gram506_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb753b562b352b732b261b7a8b2a8b398b198b1a561a59873b57382738173a653b7926352ba819740b398b198b265b7948793b1939873b573a2739273527391738173217353719731403192a03270a94097409140b398b79487a375a38793b78390839873a2739273a0738073a371437197317031 box27686_23_gram506_run0_eq (box27686_23_gram506_run32_eq)

def box27686_23_gram506 : Tree 12 := .close 58 0xb753b562b352b732b261b7a8b2a8b398b198b1a561a59873b57382738173a653b7926352ba819740b398b198b265b7948793b1939873b573a2739273527391738173217353719731403192a03270a94097409140b398b79487a375a38793b78390839873a2739273a0738073a371437197317031
private theorem box27686_23_gram506_checked : box27686_23_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram505_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram506_run (by decide +kernel)

private def box27686_23_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram505_right.bind (run row27686Orientation.signs 32 0x529696b592a39673b573b562b732763263b9a9b8b7a8b2a895b6b375b265b573b792b352ba329610b7a861a5b265b57395738273a653b79263526052ba329731503192a0a9409140b398b265b7948793928390839873b573a273827352739173537180419731327097409140b39887a375a387938493b78390839873a0738073a37153717031))).map Grid.toRows)
private def box27686_23_gram507_run0 : Option (Grid 12) := box27686_23_gram507_run0Rows.map Grid.ofRows
private theorem box27686_23_gram507_run0_eq : (box27686_23_gram505_right.bind (run row27686Orientation.signs 32 0x529696b592a39673b573b562b732763263b9a9b8b7a8b2a895b6b375b265b573b792b352ba329610b7a861a5b265b57395738273a653b79263526052ba329731503192a0a9409140b398b265b7948793928390839873b573a273827352739173537180419731327097409140b39887a375a387938493b78390839873a0738073a37153717031)) = box27686_23_gram507_run0 := by decide +kernel

private def box27686_23_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram507_run0.bind (run row27686Orientation.signs 32 0x529696b592a39673b573b562b732763263b9a9b8b7a8b2a895b6b375b265b573b792b352ba329610b7a861a5b265b57395738273a653b79263526052ba329731503192a0a940))).map Grid.toRows)
private def box27686_23_gram507_run32 : Option (Grid 12) := box27686_23_gram507_run32Rows.map Grid.ofRows
private theorem box27686_23_gram507_run32_eq : (box27686_23_gram507_run0.bind (run row27686Orientation.signs 32 0x529696b592a39673b573b562b732763263b9a9b8b7a8b2a895b6b375b265b573b792b352ba329610b7a861a5b265b57395738273a653b79263526052ba329731503192a0a940)) = box27686_23_gram507_run32 := by decide +kernel

private def box27686_23_gram507_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram507_run32.bind (run row27686Orientation.signs 3 0x529696b592a3))).map Grid.toRows)
private def box27686_23_gram507_run64 : Option (Grid 12) := box27686_23_gram507_run64Rows.map Grid.ofRows
private theorem box27686_23_gram507_run64_eq : (box27686_23_gram507_run32.bind (run row27686Orientation.signs 3 0x529696b592a3)) = box27686_23_gram507_run64 := by decide +kernel

private theorem box27686_23_gram507_run : box27686_23_gram505_right.bind (run row27686Orientation.signs 67 0x529696b592a39673b573b562b732763263b9a9b8b7a8b2a895b6b375b265b573b792b352ba329610b7a861a5b265b57395738273a653b79263526052ba329731503192a0a9409140b398b265b7948793928390839873b573a273827352739173537180419731327097409140b39887a375a387938493b78390839873a0738073a37153717031) = box27686_23_gram507_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x529696b592a39673b573b562b732763263b9a9b8b7a8b2a895b6b375b265b573b792b352ba329610b7a861a5b265b57395738273a653b79263526052ba329731503192a0a9409140b398b265b7948793928390839873b573a273827352739173537180419731327097409140b39887a375a387938493b78390839873a0738073a37153717031 box27686_23_gram507_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x529696b592a39673b573b562b732763263b9a9b8b7a8b2a895b6b375b265b573b792b352ba329610b7a861a5b265b57395738273a653b79263526052ba329731503192a0a940 box27686_23_gram507_run32_eq (box27686_23_gram507_run64_eq))

def box27686_23_gram507 : Tree 12 := .close 67 0x529696b592a39673b573b562b732763263b9a9b8b7a8b2a895b6b375b265b573b792b352ba329610b7a861a5b265b57395738273a653b79263526052ba329731503192a0a9409140b398b265b7948793928390839873b573a273827352739173537180419731327097409140b39887a375a387938493b78390839873a0738073a37153717031
private theorem box27686_23_gram507_checked : box27686_23_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram507_run (by decide +kernel)

def box27686_23_gram505 : Tree 12 := .split 32 0xb794973191406320b39887939083987360528041974080a3879384935273a0415031403132709840974087a380a38493807375a1a4718471a371537143717031 3 7 (-22584324645244) box27686_23_gram506 box27686_23_gram507
private theorem box27686_23_gram505_checked : box27686_23_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram505_run box27686_23_gram505_left_eq box27686_23_gram505_right_eq box27686_23_gram506_checked box27686_23_gram507_checked

def box27686_23_gram503 : Tree 12 := .split 6 0x84a787a3a341a04187a1a471 1 7 (-105745263104633) box27686_23_gram504 box27686_23_gram505
private theorem box27686_23_gram503_checked : box27686_23_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram502_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram503_run box27686_23_gram503_left_eq box27686_23_gram503_right_eq box27686_23_gram504_checked box27686_23_gram505_checked

private def box27686_23_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram502_right.bind (run row27686Orientation.signs 12 0x9783984080a384938471a03184a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram508_run0 : Option (Grid 12) := box27686_23_gram508_run0Rows.map Grid.ofRows
private theorem box27686_23_gram508_run0_eq : (box27686_23_gram502_right.bind (run row27686Orientation.signs 12 0x9783984080a384938471a03184a787a387a175a1a471a371)) = box27686_23_gram508_run0 := by decide +kernel

private theorem box27686_23_gram508_run : box27686_23_gram502_right.bind (run row27686Orientation.signs 12 0x9783984080a384938471a03184a787a387a175a1a471a371) = box27686_23_gram508_run0 :=
  box27686_23_gram508_run0_eq

private def box27686_23_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram508_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram508_left : Option (Grid 12) := box27686_23_gram508_leftRows.map Grid.ofRows
private theorem box27686_23_gram508_left_eq : splitChild? row27686Orientation.signs box27686_23_gram508_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram508_left := by decide +kernel

private def box27686_23_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram508_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram508_right : Option (Grid 12) := box27686_23_gram508_rightRows.map Grid.ofRows
private theorem box27686_23_gram508_right_eq : splitChild? row27686Orientation.signs box27686_23_gram508_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram508_right := by decide +kernel

private def box27686_23_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram508_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573b3a9b39797a3b79292a0a9409740a9b8b7a8b2659083b5738091ba81b7819140b7a8b1988793b193ba83987381739740b39890a380a387939873a273927352739173a04140313270a940974087a3a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram509_run0 : Option (Grid 12) := box27686_23_gram509_run0Rows.map Grid.ofRows
private theorem box27686_23_gram509_run0_eq : (box27686_23_gram508_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573b3a9b39797a3b79292a0a9409740a9b8b7a8b2659083b5738091ba81b7819140b7a8b1988793b193ba83987381739740b39890a380a387939873a273927352739173a04140313270a940974087a3a07375a1a471a371537143717031)) = box27686_23_gram509_run0 := by decide +kernel

private def box27686_23_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram509_run0.bind (run row27686Orientation.signs 18 0x52b6b265b2a3b573b3a9b39797a3b79292a0a9409740a9b8b7a8b2659083b5738091ba81))).map Grid.toRows)
private def box27686_23_gram509_run32 : Option (Grid 12) := box27686_23_gram509_run32Rows.map Grid.ofRows
private theorem box27686_23_gram509_run32_eq : (box27686_23_gram509_run0.bind (run row27686Orientation.signs 18 0x52b6b265b2a3b573b3a9b39797a3b79292a0a9409740a9b8b7a8b2659083b5738091ba81)) = box27686_23_gram509_run32 := by decide +kernel

private theorem box27686_23_gram509_run : box27686_23_gram508_left.bind (run row27686Orientation.signs 50 0x52b6b265b2a3b573b3a9b39797a3b79292a0a9409740a9b8b7a8b2659083b5738091ba81b7819140b7a8b1988793b193ba83987381739740b39890a380a387939873a273927352739173a04140313270a940974087a3a07375a1a471a371537143717031) = box27686_23_gram509_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b265b2a3b573b3a9b39797a3b79292a0a9409740a9b8b7a8b2659083b5738091ba81b7819140b7a8b1988793b193ba83987381739740b39890a380a387939873a273927352739173a04140313270a940974087a3a07375a1a471a371537143717031 box27686_23_gram509_run0_eq (box27686_23_gram509_run32_eq)

def box27686_23_gram509 : Tree 12 := .close 50 0x52b6b265b2a3b573b3a9b39797a3b79292a0a9409740a9b8b7a8b2659083b5738091ba81b7819140b7a8b1988793b193ba83987381739740b39890a380a387939873a273927352739173a04140313270a940974087a3a07375a1a471a371537143717031
private theorem box27686_23_gram509_checked : box27686_23_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram509_run (by decide +kernel)

private def box27686_23_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram508_right.bind (run row27686Orientation.signs 32 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8b2a861a5b265b16590a3b573a273827352732173a6536352605282a1ba81b781504132a0b7a8b398b19861a5b193ba839873a273527391732173a6536352857132a0a94097406320b398a67598739573a273527360525371a03150314031927032709740b3a887a381a35273a07387a175a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_23_gram510_run0 : Option (Grid 12) := box27686_23_gram510_run0Rows.map Grid.ofRows
private theorem box27686_23_gram510_run0_eq : (box27686_23_gram508_right.bind (run row27686Orientation.signs 32 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8b2a861a5b265b16590a3b573a273827352732173a6536352605282a1ba81b781504132a0b7a8b398b19861a5b193ba839873a273527391732173a6536352857132a0a94097406320b398a67598739573a273527360525371a03150314031927032709740b3a887a381a35273a07387a175a1a471a37163715371437197317031)) = box27686_23_gram510_run0 := by decide +kernel

private def box27686_23_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram510_run0.bind (run row27686Orientation.signs 32 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8b2a861a5b265b16590a3b573a273827352732173a6536352605282a1ba81b781504132a0b7a8b398b19861a5b193ba839873a273527391732173a65363528571))).map Grid.toRows)
private def box27686_23_gram510_run32 : Option (Grid 12) := box27686_23_gram510_run32Rows.map Grid.ofRows
private theorem box27686_23_gram510_run32_eq : (box27686_23_gram510_run0.bind (run row27686Orientation.signs 32 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8b2a861a5b265b16590a3b573a273827352732173a6536352605282a1ba81b781504132a0b7a8b398b19861a5b193ba839873a273527391732173a65363528571)) = box27686_23_gram510_run32 := by decide +kernel

private def box27686_23_gram510_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram510_run32.bind (run row27686Orientation.signs 17 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8))).map Grid.toRows)
private def box27686_23_gram510_run64 : Option (Grid 12) := box27686_23_gram510_run64Rows.map Grid.ofRows
private theorem box27686_23_gram510_run64_eq : (box27686_23_gram510_run32.bind (run row27686Orientation.signs 17 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8)) = box27686_23_gram510_run64 := by decide +kernel

private theorem box27686_23_gram510_run : box27686_23_gram508_right.bind (run row27686Orientation.signs 81 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8b2a861a5b265b16590a3b573a273827352732173a6536352605282a1ba81b781504132a0b7a8b398b19861a5b193ba839873a273527391732173a6536352857132a0a94097406320b398a67598739573a273527360525371a03150314031927032709740b3a887a381a35273a07387a175a1a471a37163715371437197317031) = box27686_23_gram510_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8b2a861a5b265b16590a3b573a273827352732173a6536352605282a1ba81b781504132a0b7a8b398b19861a5b193ba839873a273527391732173a6536352857132a0a94097406320b398a67598739573a273527360525371a03150314031927032709740b3a887a381a35273a07387a175a1a471a37163715371437197317031 box27686_23_gram510_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8b2a861a5b265b16590a3b573a273827352732173a6536352605282a1ba81b781504132a0b7a8b398b19861a5b193ba839873a273527391732173a65363528571 box27686_23_gram510_run32_eq (box27686_23_gram510_run64_eq))

def box27686_23_gram510 : Tree 12 := .close 81 0x7532758185b995b652b69673b573b7927692b562b261962192a097409610a9b8b7a8b2a861a5b265b16590a3b573a273827352732173a6536352605282a1ba81b781504132a0b7a8b398b19861a5b193ba839873a273527391732173a6536352857132a0a94097406320b398a67598739573a273527360525371a03150314031927032709740b3a887a381a35273a07387a175a1a471a37163715371437197317031
private theorem box27686_23_gram510_checked : box27686_23_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram508_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram510_run (by decide +kernel)

def box27686_23_gram508 : Tree 12 := .split 12 0x9783984080a384938471a03184a787a387a175a1a471a371 1 7 (-105745263104633) box27686_23_gram509 box27686_23_gram510
private theorem box27686_23_gram508_checked : box27686_23_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram502_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram508_run box27686_23_gram508_left_eq box27686_23_gram508_right_eq box27686_23_gram509_checked box27686_23_gram510_checked

def box27686_23_gram502 : Tree 12 := .split 9 0x974198314031327075a38073914343717031 1 10 (151290085734442) box27686_23_gram503 box27686_23_gram508
theorem box27686_23_gram502_checked : box27686_23_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram501_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram502_run box27686_23_gram502_left_eq box27686_23_gram502_right_eq box27686_23_gram503_checked box27686_23_gram508_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
