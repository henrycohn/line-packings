module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram502_run : box27686_24_gram501_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram501_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram501_left

private def box27686_24_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram501_left 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram502_left : Option (Grid 12) := box27686_24_gram502_leftRows.map Grid.ofRows
private theorem box27686_24_gram502_left_eq : splitChild? row27686Orientation.signs box27686_24_gram501_left 0 0 3 7 (-16201502563272) false = box27686_24_gram502_left := by decide +kernel

private def box27686_24_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram501_left 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram502_right : Option (Grid 12) := box27686_24_gram502_rightRows.map Grid.ofRows
private theorem box27686_24_gram502_right_eq : splitChild? row27686Orientation.signs box27686_24_gram501_left 0 0 3 7 (-16201502563272) true = box27686_24_gram502_right := by decide +kernel

private theorem box27686_24_gram503_run : box27686_24_gram502_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram502_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram502_left

private def box27686_24_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram502_left 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram503_left : Option (Grid 12) := box27686_24_gram503_leftRows.map Grid.ofRows
private theorem box27686_24_gram503_left_eq : splitChild? row27686Orientation.signs box27686_24_gram502_left 0 0 1 7 (-106133392324147) false = box27686_24_gram503_left := by decide +kernel

private def box27686_24_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram502_left 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram503_right : Option (Grid 12) := box27686_24_gram503_rightRows.map Grid.ofRows
private theorem box27686_24_gram503_right_eq : splitChild? row27686Orientation.signs box27686_24_gram502_left 0 0 1 7 (-106133392324147) true = box27686_24_gram503_right := by decide +kernel

private def box27686_24_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram503_left.bind (run row27686Orientation.signs 16 0x8793849398409740849380739871847184314031974087a3a371437197417031))).map Grid.toRows)
private def box27686_24_gram504_run0 : Option (Grid 12) := box27686_24_gram504_run0Rows.map Grid.ofRows
private theorem box27686_24_gram504_run0_eq : (box27686_24_gram503_left.bind (run row27686Orientation.signs 16 0x8793849398409740849380739871847184314031974087a3a371437197417031)) = box27686_24_gram504_run0 := by decide +kernel

private theorem box27686_24_gram504_run : box27686_24_gram503_left.bind (run row27686Orientation.signs 16 0x8793849398409740849380739871847184314031974087a3a371437197417031) = box27686_24_gram504_run0 :=
  box27686_24_gram504_run0_eq

private def box27686_24_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram504_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram504_left : Option (Grid 12) := box27686_24_gram504_leftRows.map Grid.ofRows
private theorem box27686_24_gram504_left_eq : splitChild? row27686Orientation.signs box27686_24_gram504_run0 0 0 1 10 (128860601135484) false = box27686_24_gram504_left := by decide +kernel

private def box27686_24_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram504_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram504_right : Option (Grid 12) := box27686_24_gram504_rightRows.map Grid.ofRows
private theorem box27686_24_gram504_right_eq : splitChild? row27686Orientation.signs box27686_24_gram504_run0 0 0 1 10 (128860601135484) true = box27686_24_gram504_right := by decide +kernel

private def box27686_24_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram504_left.bind (run row27686Orientation.signs 12 0xa094a084a9839873a0738073a37173a884a787a3a471a371))).map Grid.toRows)
private def box27686_24_gram505_run0 : Option (Grid 12) := box27686_24_gram505_run0Rows.map Grid.ofRows
private theorem box27686_24_gram505_run0_eq : (box27686_24_gram504_left.bind (run row27686Orientation.signs 12 0xa094a084a9839873a0738073a37173a884a787a3a471a371)) = box27686_24_gram505_run0 := by decide +kernel

private theorem box27686_24_gram505_run : box27686_24_gram504_left.bind (run row27686Orientation.signs 12 0xa094a084a9839873a0738073a37173a884a787a3a471a371) = box27686_24_gram505_run0 :=
  box27686_24_gram505_run0_eq

def box27686_24_gram505 : Tree 12 := .close 12 0xa094a084a9839873a0738073a37173a884a787a3a471a371
private theorem box27686_24_gram505_checked : box27686_24_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram504_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram505_run (by decide +kernel)

private def box27686_24_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram504_right.bind (run row27686Orientation.signs 17 0xa940b39890a39873a0515031a94087a3a9835371a341a041504175a154a1a471a051))).map Grid.toRows)
private def box27686_24_gram506_run0 : Option (Grid 12) := box27686_24_gram506_run0Rows.map Grid.ofRows
private theorem box27686_24_gram506_run0_eq : (box27686_24_gram504_right.bind (run row27686Orientation.signs 17 0xa940b39890a39873a0515031a94087a3a9835371a341a041504175a154a1a471a051)) = box27686_24_gram506_run0 := by decide +kernel

private theorem box27686_24_gram506_run : box27686_24_gram504_right.bind (run row27686Orientation.signs 17 0xa940b39890a39873a0515031a94087a3a9835371a341a041504175a154a1a471a051) = box27686_24_gram506_run0 :=
  box27686_24_gram506_run0_eq

private def box27686_24_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram506_run0 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram506_left : Option (Grid 12) := box27686_24_gram506_leftRows.map Grid.ofRows
private theorem box27686_24_gram506_left_eq : splitChild? row27686Orientation.signs box27686_24_gram506_run0 0 0 3 7 (-22112221893231) false = box27686_24_gram506_left := by decide +kernel

private def box27686_24_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram506_run0 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram506_right : Option (Grid 12) := box27686_24_gram506_rightRows.map Grid.ofRows
private theorem box27686_24_gram506_right_eq : splitChild? row27686Orientation.signs box27686_24_gram506_run0 0 0 3 7 (-22112221893231) true = box27686_24_gram506_right := by decide +kernel

private def box27686_24_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram506_left.bind (run row27686Orientation.signs 31 0xb753b562b352b732b3a9b7a852b6b265b2a3b573a2735273ba81b7813270a940b3a9b198b79497a390a38793b193a983987391738173a073a37153717031))).map Grid.toRows)
private def box27686_24_gram507_run0 : Option (Grid 12) := box27686_24_gram507_run0Rows.map Grid.ofRows
private theorem box27686_24_gram507_run0_eq : (box27686_24_gram506_left.bind (run row27686Orientation.signs 31 0xb753b562b352b732b3a9b7a852b6b265b2a3b573a2735273ba81b7813270a940b3a9b198b79497a390a38793b193a983987391738173a073a37153717031)) = box27686_24_gram507_run0 := by decide +kernel

private theorem box27686_24_gram507_run : box27686_24_gram506_left.bind (run row27686Orientation.signs 31 0xb753b562b352b732b3a9b7a852b6b265b2a3b573a2735273ba81b7813270a940b3a9b198b79497a390a38793b193a983987391738173a073a37153717031) = box27686_24_gram507_run0 :=
  box27686_24_gram507_run0_eq

def box27686_24_gram507 : Tree 12 := .close 31 0xb753b562b352b732b3a9b7a852b6b265b2a3b573a2735273ba81b7813270a940b3a9b198b79497a390a38793b193a983987391738173a073a37153717031
private theorem box27686_24_gram507_checked : box27686_24_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram506_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram507_run (by decide +kernel)

private def box27686_24_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram506_right.bind (run row27686Orientation.signs 29 0xb793b753b562b3527532b7a852b6b265b2a38793b573a2735273ba81b78132709740b3a9b198b79497a387a3b193a983987391738173a3717031))).map Grid.toRows)
private def box27686_24_gram508_run0 : Option (Grid 12) := box27686_24_gram508_run0Rows.map Grid.ofRows
private theorem box27686_24_gram508_run0_eq : (box27686_24_gram506_right.bind (run row27686Orientation.signs 29 0xb793b753b562b3527532b7a852b6b265b2a38793b573a2735273ba81b78132709740b3a9b198b79497a387a3b193a983987391738173a3717031)) = box27686_24_gram508_run0 := by decide +kernel

private theorem box27686_24_gram508_run : box27686_24_gram506_right.bind (run row27686Orientation.signs 29 0xb793b753b562b3527532b7a852b6b265b2a38793b573a2735273ba81b78132709740b3a9b198b79497a387a3b193a983987391738173a3717031) = box27686_24_gram508_run0 :=
  box27686_24_gram508_run0_eq

def box27686_24_gram508 : Tree 12 := .close 29 0xb793b753b562b3527532b7a852b6b265b2a38793b573a2735273ba81b78132709740b3a9b198b79497a387a3b193a983987391738173a3717031
private theorem box27686_24_gram508_checked : box27686_24_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram506_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram508_run (by decide +kernel)

def box27686_24_gram506 : Tree 12 := .split 17 0xa940b39890a39873a0515031a94087a3a9835371a341a041504175a154a1a471a051 3 7 (-22112221893231) box27686_24_gram507 box27686_24_gram508
private theorem box27686_24_gram506_checked : box27686_24_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram504_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram506_run box27686_24_gram506_left_eq box27686_24_gram506_right_eq box27686_24_gram507_checked box27686_24_gram508_checked

def box27686_24_gram504 : Tree 12 := .split 16 0x8793849398409740849380739871847184314031974087a3a371437197417031 1 10 (128860601135484) box27686_24_gram505 box27686_24_gram506
private theorem box27686_24_gram504_checked : box27686_24_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram503_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram504_run box27686_24_gram504_left_eq box27686_24_gram504_right_eq box27686_24_gram505_checked box27686_24_gram506_checked

private def box27686_24_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram503_right.bind (run row27686Orientation.signs 15 0x974080918471983184314031a94087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_24_gram509_run0 : Option (Grid 12) := box27686_24_gram509_run0Rows.map Grid.ofRows
private theorem box27686_24_gram509_run0_eq : (box27686_24_gram503_right.bind (run row27686Orientation.signs 15 0x974080918471983184314031a94087a3a0739143a471a371437197417031)) = box27686_24_gram509_run0 := by decide +kernel

private theorem box27686_24_gram509_run : box27686_24_gram503_right.bind (run row27686Orientation.signs 15 0x974080918471983184314031a94087a3a0739143a471a371437197417031) = box27686_24_gram509_run0 :=
  box27686_24_gram509_run0_eq

private def box27686_24_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram509_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram509_left : Option (Grid 12) := box27686_24_gram509_leftRows.map Grid.ofRows
private theorem box27686_24_gram509_left_eq : splitChild? row27686Orientation.signs box27686_24_gram509_run0 0 0 1 10 (128860601135484) false = box27686_24_gram509_left := by decide +kernel

private def box27686_24_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram509_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram509_right : Option (Grid 12) := box27686_24_gram509_rightRows.map Grid.ofRows
private theorem box27686_24_gram509_right_eq : splitChild? row27686Orientation.signs box27686_24_gram509_run0 0 0 1 10 (128860601135484) true = box27686_24_gram509_right := by decide +kernel

private def box27686_24_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram509_left.bind (run row27686Orientation.signs 32 0xb253b562b28152b6b175b265b5738273b732b7818741b7a8b398b198b1a5b2659873b573527391738173217384a1ba81b781874132709740b398b198b193987381738471705150415031b398b79497a387a387938493a98398739173817354715371a3419840974087a390a380a387938493a98375a1a471a371))).map Grid.toRows)
private def box27686_24_gram510_run0 : Option (Grid 12) := box27686_24_gram510_run0Rows.map Grid.ofRows
private theorem box27686_24_gram510_run0_eq : (box27686_24_gram509_left.bind (run row27686Orientation.signs 32 0xb253b562b28152b6b175b265b5738273b732b7818741b7a8b398b198b1a5b2659873b573527391738173217384a1ba81b781874132709740b398b198b193987381738471705150415031b398b79497a387a387938493a98398739173817354715371a3419840974087a390a380a387938493a98375a1a471a371)) = box27686_24_gram510_run0 := by decide +kernel

private def box27686_24_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram510_run0.bind (run row27686Orientation.signs 29 0xb253b562b28152b6b175b265b5738273b732b7818741b7a8b398b198b1a5b2659873b573527391738173217384a1ba81b781874132709740b398))).map Grid.toRows)
private def box27686_24_gram510_run32 : Option (Grid 12) := box27686_24_gram510_run32Rows.map Grid.ofRows
private theorem box27686_24_gram510_run32_eq : (box27686_24_gram510_run0.bind (run row27686Orientation.signs 29 0xb253b562b28152b6b175b265b5738273b732b7818741b7a8b398b198b1a5b2659873b573527391738173217384a1ba81b781874132709740b398)) = box27686_24_gram510_run32 := by decide +kernel

private theorem box27686_24_gram510_run : box27686_24_gram509_left.bind (run row27686Orientation.signs 61 0xb253b562b28152b6b175b265b5738273b732b7818741b7a8b398b198b1a5b2659873b573527391738173217384a1ba81b781874132709740b398b198b193987381738471705150415031b398b79497a387a387938493a98398739173817354715371a3419840974087a390a380a387938493a98375a1a471a371) = box27686_24_gram510_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb253b562b28152b6b175b265b5738273b732b7818741b7a8b398b198b1a5b2659873b573527391738173217384a1ba81b781874132709740b398b198b193987381738471705150415031b398b79497a387a387938493a98398739173817354715371a3419840974087a390a380a387938493a98375a1a471a371 box27686_24_gram510_run0_eq (box27686_24_gram510_run32_eq)

def box27686_24_gram510 : Tree 12 := .close 61 0xb253b562b28152b6b175b265b5738273b732b7818741b7a8b398b198b1a5b2659873b573527391738173217384a1ba81b781874132709740b398b198b193987381738471705150415031b398b79497a387a387938493a98398739173817354715371a3419840974087a390a380a387938493a98375a1a471a371
private theorem box27686_24_gram510_checked : box27686_24_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram509_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram510_run (by decide +kernel)

private def box27686_24_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram509_right.bind (run row27686Orientation.signs 8 0x5371984087a380a3849375a1a371a041))).map Grid.toRows)
private def box27686_24_gram511_run0 : Option (Grid 12) := box27686_24_gram511_run0Rows.map Grid.ofRows
private theorem box27686_24_gram511_run0_eq : (box27686_24_gram509_right.bind (run row27686Orientation.signs 8 0x5371984087a380a3849375a1a371a041)) = box27686_24_gram511_run0 := by decide +kernel

private theorem box27686_24_gram511_run : box27686_24_gram509_right.bind (run row27686Orientation.signs 8 0x5371984087a380a3849375a1a371a041) = box27686_24_gram511_run0 :=
  box27686_24_gram511_run0_eq

private def box27686_24_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram511_run0 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram511_left : Option (Grid 12) := box27686_24_gram511_leftRows.map Grid.ofRows
private theorem box27686_24_gram511_left_eq : splitChild? row27686Orientation.signs box27686_24_gram511_run0 0 0 3 7 (-22112221893231) false = box27686_24_gram511_left := by decide +kernel

private def box27686_24_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram511_run0 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram511_right : Option (Grid 12) := box27686_24_gram511_rightRows.map Grid.ofRows
private theorem box27686_24_gram511_right_eq : splitChild? row27686Orientation.signs box27686_24_gram511_run0 0 0 3 7 (-22112221893231) true = box27686_24_gram511_right := by decide +kernel

private def box27686_24_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram511_left.bind (run row27686Orientation.signs 32 0x43b9b375b793b7a8b375ba32b732b265b573b792b352973192a0a9409140b398b2659873b5739740b398b79492a3b7839873a27352735371a04197314031327097409140b39887a375a390a38793a9839873a073a37143717031))).map Grid.toRows)
private def box27686_24_gram512_run0 : Option (Grid 12) := box27686_24_gram512_run0Rows.map Grid.ofRows
private theorem box27686_24_gram512_run0_eq : (box27686_24_gram511_left.bind (run row27686Orientation.signs 32 0x43b9b375b793b7a8b375ba32b732b265b573b792b352973192a0a9409140b398b2659873b5739740b398b79492a3b7839873a27352735371a04197314031327097409140b39887a375a390a38793a9839873a073a37143717031)) = box27686_24_gram512_run0 := by decide +kernel

private def box27686_24_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram512_run0.bind (run row27686Orientation.signs 13 0x43b9b375b793b7a8b375ba32b732b265b573b792b352973192a0))).map Grid.toRows)
private def box27686_24_gram512_run32 : Option (Grid 12) := box27686_24_gram512_run32Rows.map Grid.ofRows
private theorem box27686_24_gram512_run32_eq : (box27686_24_gram512_run0.bind (run row27686Orientation.signs 13 0x43b9b375b793b7a8b375ba32b732b265b573b792b352973192a0)) = box27686_24_gram512_run32 := by decide +kernel

private theorem box27686_24_gram512_run : box27686_24_gram511_left.bind (run row27686Orientation.signs 45 0x43b9b375b793b7a8b375ba32b732b265b573b792b352973192a0a9409140b398b2659873b5739740b398b79492a3b7839873a27352735371a04197314031327097409140b39887a375a390a38793a9839873a073a37143717031) = box27686_24_gram512_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x43b9b375b793b7a8b375ba32b732b265b573b792b352973192a0a9409140b398b2659873b5739740b398b79492a3b7839873a27352735371a04197314031327097409140b39887a375a390a38793a9839873a073a37143717031 box27686_24_gram512_run0_eq (box27686_24_gram512_run32_eq)

def box27686_24_gram512 : Tree 12 := .close 45 0x43b9b375b793b7a8b375ba32b732b265b573b792b352973192a0a9409140b398b2659873b5739740b398b79492a3b7839873a27352735371a04197314031327097409140b39887a375a390a38793a9839873a073a37143717031
private theorem box27686_24_gram512_checked : box27686_24_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram511_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram512_run (by decide +kernel)

private def box27686_24_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram511_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b783b375b732b265b573b792b352b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b39892a3b7839873a27352733270a9409740b398b79497a387a390a38793a9839873a3717031))).map Grid.toRows)
private def box27686_24_gram513_run0 : Option (Grid 12) := box27686_24_gram513_run0Rows.map Grid.ofRows
private theorem box27686_24_gram513_run0_eq : (box27686_24_gram511_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b783b375b732b265b573b792b352b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b39892a3b7839873a27352733270a9409740b398b79497a387a390a38793a9839873a3717031)) = box27686_24_gram513_run0 := by decide +kernel

private def box27686_24_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram513_run0.bind (run row27686Orientation.signs 9 0x43b9b375b793b783b375b732b265b573b792))).map Grid.toRows)
private def box27686_24_gram513_run32 : Option (Grid 12) := box27686_24_gram513_run32Rows.map Grid.ofRows
private theorem box27686_24_gram513_run32_eq : (box27686_24_gram513_run0.bind (run row27686Orientation.signs 9 0x43b9b375b793b783b375b732b265b573b792)) = box27686_24_gram513_run32 := by decide +kernel

private theorem box27686_24_gram513_run : box27686_24_gram511_right.bind (run row27686Orientation.signs 41 0x43b9b375b793b783b375b732b265b573b792b352b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b39892a3b7839873a27352733270a9409740b398b79497a387a390a38793a9839873a3717031) = box27686_24_gram513_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x43b9b375b793b783b375b732b265b573b792b352b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b39892a3b7839873a27352733270a9409740b398b79497a387a390a38793a9839873a3717031 box27686_24_gram513_run0_eq (box27686_24_gram513_run32_eq)

def box27686_24_gram513 : Tree 12 := .close 41 0x43b9b375b793b783b375b732b265b573b792b352b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b39892a3b7839873a27352733270a9409740b398b79497a387a390a38793a9839873a3717031
private theorem box27686_24_gram513_checked : box27686_24_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram511_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram513_run (by decide +kernel)

def box27686_24_gram511 : Tree 12 := .split 8 0x5371984087a380a3849375a1a371a041 3 7 (-22112221893231) box27686_24_gram512 box27686_24_gram513
private theorem box27686_24_gram511_checked : box27686_24_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram509_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram511_run box27686_24_gram511_left_eq box27686_24_gram511_right_eq box27686_24_gram512_checked box27686_24_gram513_checked

def box27686_24_gram509 : Tree 12 := .split 15 0x974080918471983184314031a94087a3a0739143a471a371437197417031 1 10 (128860601135484) box27686_24_gram510 box27686_24_gram511
private theorem box27686_24_gram509_checked : box27686_24_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram509_run box27686_24_gram509_left_eq box27686_24_gram509_right_eq box27686_24_gram510_checked box27686_24_gram511_checked

def box27686_24_gram503 : Tree 12 := .split 0 0x0 1 7 (-106133392324147) box27686_24_gram504 box27686_24_gram509
private theorem box27686_24_gram503_checked : box27686_24_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram502_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram503_run box27686_24_gram503_left_eq box27686_24_gram503_right_eq box27686_24_gram504_checked box27686_24_gram509_checked

private theorem box27686_24_gram514_run : box27686_24_gram502_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram502_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram502_right

private def box27686_24_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram502_right 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram514_left : Option (Grid 12) := box27686_24_gram514_leftRows.map Grid.ofRows
private theorem box27686_24_gram514_left_eq : splitChild? row27686Orientation.signs box27686_24_gram502_right 0 0 1 7 (-106133392324147) false = box27686_24_gram514_left := by decide +kernel

private def box27686_24_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram502_right 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram514_right : Option (Grid 12) := box27686_24_gram514_rightRows.map Grid.ofRows
private theorem box27686_24_gram514_right_eq : splitChild? row27686Orientation.signs box27686_24_gram502_right 0 0 1 7 (-106133392324147) true = box27686_24_gram514_right := by decide +kernel

private def box27686_24_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram514_left.bind (run row27686Orientation.signs 27 0x87938493a9409840849390738091847198409740914084a7879384939173807398714031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_24_gram515_run0 : Option (Grid 12) := box27686_24_gram515_run0Rows.map Grid.ofRows
private theorem box27686_24_gram515_run0_eq : (box27686_24_gram514_left.bind (run row27686Orientation.signs 27 0x87938493a9409840849390738091847198409740914084a7879384939173807398714031974087a3a0739143a471a371437197417031)) = box27686_24_gram515_run0 := by decide +kernel

private theorem box27686_24_gram515_run : box27686_24_gram514_left.bind (run row27686Orientation.signs 27 0x87938493a9409840849390738091847198409740914084a7879384939173807398714031974087a3a0739143a471a371437197417031) = box27686_24_gram515_run0 :=
  box27686_24_gram515_run0_eq

private def box27686_24_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram515_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram515_left : Option (Grid 12) := box27686_24_gram515_leftRows.map Grid.ofRows
private theorem box27686_24_gram515_left_eq : splitChild? row27686Orientation.signs box27686_24_gram515_run0 0 0 1 10 (128860601135484) false = box27686_24_gram515_left := by decide +kernel

private def box27686_24_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram515_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram515_right : Option (Grid 12) := box27686_24_gram515_rightRows.map Grid.ofRows
private theorem box27686_24_gram515_right_eq : splitChild? row27686Orientation.signs box27686_24_gram515_run0 0 0 1 10 (128860601135484) true = box27686_24_gram515_right := by decide +kernel

private def box27686_24_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram515_left.bind (run row27686Orientation.signs 19 0xa08480a3a083a341a04184a0a490a37073a880a790a4a09490a380a3a983a471a371a341a041))).map Grid.toRows)
private def box27686_24_gram516_run0 : Option (Grid 12) := box27686_24_gram516_run0Rows.map Grid.ofRows
private theorem box27686_24_gram516_run0_eq : (box27686_24_gram515_left.bind (run row27686Orientation.signs 19 0xa08480a3a083a341a04184a0a490a37073a880a790a4a09490a380a3a983a471a371a341a041)) = box27686_24_gram516_run0 := by decide +kernel

private theorem box27686_24_gram516_run : box27686_24_gram515_left.bind (run row27686Orientation.signs 19 0xa08480a3a083a341a04184a0a490a37073a880a790a4a09490a380a3a983a471a371a341a041) = box27686_24_gram516_run0 :=
  box27686_24_gram516_run0_eq

def box27686_24_gram516 : Tree 12 := .close 19 0xa08480a3a083a341a04184a0a490a37073a880a790a4a09490a380a3a983a471a371a341a041
private theorem box27686_24_gram516_checked : box27686_24_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram516_run (by decide +kernel)

private def box27686_24_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram515_right.bind (run row27686Orientation.signs 12 0xa940b3989873a041974087a390a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_24_gram517_run0 : Option (Grid 12) := box27686_24_gram517_run0Rows.map Grid.ofRows
private theorem box27686_24_gram517_run0_eq : (box27686_24_gram515_right.bind (run row27686Orientation.signs 12 0xa940b3989873a041974087a390a3a98375a1a471a371a041)) = box27686_24_gram517_run0 := by decide +kernel

private theorem box27686_24_gram517_run : box27686_24_gram515_right.bind (run row27686Orientation.signs 12 0xa940b3989873a041974087a390a3a98375a1a471a371a041) = box27686_24_gram517_run0 :=
  box27686_24_gram517_run0_eq

private def box27686_24_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram517_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram517_left : Option (Grid 12) := box27686_24_gram517_leftRows.map Grid.ofRows
private theorem box27686_24_gram517_left_eq : splitChild? row27686Orientation.signs box27686_24_gram517_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram517_left := by decide +kernel

private def box27686_24_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram517_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram517_right : Option (Grid 12) := box27686_24_gram517_rightRows.map Grid.ofRows
private theorem box27686_24_gram517_right_eq : splitChild? row27686Orientation.signs box27686_24_gram517_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram517_right := by decide +kernel

private def box27686_24_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram517_left.bind (run row27686Orientation.signs 30 0xb253b562b28152b6b1a5b265b2a3b573ba81b781b398b1988793b1939873a2738273527391738173217332709740b79497a387a3a983a37153717031))).map Grid.toRows)
private def box27686_24_gram518_run0 : Option (Grid 12) := box27686_24_gram518_run0Rows.map Grid.ofRows
private theorem box27686_24_gram518_run0_eq : (box27686_24_gram517_left.bind (run row27686Orientation.signs 30 0xb253b562b28152b6b1a5b265b2a3b573ba81b781b398b1988793b1939873a2738273527391738173217332709740b79497a387a3a983a37153717031)) = box27686_24_gram518_run0 := by decide +kernel

private theorem box27686_24_gram518_run : box27686_24_gram517_left.bind (run row27686Orientation.signs 30 0xb253b562b28152b6b1a5b265b2a3b573ba81b781b398b1988793b1939873a2738273527391738173217332709740b79497a387a3a983a37153717031) = box27686_24_gram518_run0 :=
  box27686_24_gram518_run0_eq

def box27686_24_gram518 : Tree 12 := .close 30 0xb253b562b28152b6b1a5b265b2a3b573ba81b781b398b1988793b1939873a2738273527391738173217332709740b79497a387a3a983a37153717031
private theorem box27686_24_gram518_checked : box27686_24_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram518_run (by decide +kernel)

private def box27686_24_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram517_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273ba32b732a341a490b398b265b794b78397839873b573a2735273907332709740b3a9b398b79497a387a390a3a983b7839873a073a371537143717031))).map Grid.toRows)
private def box27686_24_gram519_run0 : Option (Grid 12) := box27686_24_gram519_run0Rows.map Grid.ofRows
private theorem box27686_24_gram519_run0_eq : (box27686_24_gram517_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273ba32b732a341a490b398b265b794b78397839873b573a2735273907332709740b3a9b398b79497a387a390a3a983b7839873a073a371537143717031)) = box27686_24_gram519_run0 := by decide +kernel

private def box27686_24_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram519_run0.bind (run row27686Orientation.signs 3 0x52b6b265b2a3))).map Grid.toRows)
private def box27686_24_gram519_run32 : Option (Grid 12) := box27686_24_gram519_run32Rows.map Grid.ofRows
private theorem box27686_24_gram519_run32_eq : (box27686_24_gram519_run0.bind (run row27686Orientation.signs 3 0x52b6b265b2a3)) = box27686_24_gram519_run32 := by decide +kernel

private theorem box27686_24_gram519_run : box27686_24_gram517_right.bind (run row27686Orientation.signs 35 0x52b6b265b2a3b573a273ba32b732a341a490b398b265b794b78397839873b573a2735273907332709740b3a9b398b79497a387a390a3a983b7839873a073a371537143717031) = box27686_24_gram519_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b265b2a3b573a273ba32b732a341a490b398b265b794b78397839873b573a2735273907332709740b3a9b398b79497a387a390a3a983b7839873a073a371537143717031 box27686_24_gram519_run0_eq (box27686_24_gram519_run32_eq)

def box27686_24_gram519 : Tree 12 := .close 35 0x52b6b265b2a3b573a273ba32b732a341a490b398b265b794b78397839873b573a2735273907332709740b3a9b398b79497a387a390a3a983b7839873a073a371537143717031
private theorem box27686_24_gram519_checked : box27686_24_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram517_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram519_run (by decide +kernel)

def box27686_24_gram517 : Tree 12 := .split 12 0xa940b3989873a041974087a390a3a98375a1a471a371a041 3 7 (-10290783233313) box27686_24_gram518 box27686_24_gram519
private theorem box27686_24_gram517_checked : box27686_24_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram515_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram517_run box27686_24_gram517_left_eq box27686_24_gram517_right_eq box27686_24_gram518_checked box27686_24_gram519_checked

def box27686_24_gram515 : Tree 12 := .split 27 0x87938493a9409840849390738091847198409740914084a7879384939173807398714031974087a3a0739143a471a371437197417031 1 10 (128860601135484) box27686_24_gram516 box27686_24_gram517
private theorem box27686_24_gram515_checked : box27686_24_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram514_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram515_run box27686_24_gram515_left_eq box27686_24_gram515_right_eq box27686_24_gram516_checked box27686_24_gram517_checked

private def box27686_24_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram514_right.bind (run row27686Orientation.signs 19 0x84939840847184939871a9409740914080739741a041403187a39143a072a471a37143717031))).map Grid.toRows)
private def box27686_24_gram520_run0 : Option (Grid 12) := box27686_24_gram520_run0Rows.map Grid.ofRows
private theorem box27686_24_gram520_run0_eq : (box27686_24_gram514_right.bind (run row27686Orientation.signs 19 0x84939840847184939871a9409740914080739741a041403187a39143a072a471a37143717031)) = box27686_24_gram520_run0 := by decide +kernel

private theorem box27686_24_gram520_run : box27686_24_gram514_right.bind (run row27686Orientation.signs 19 0x84939840847184939871a9409740914080739741a041403187a39143a072a471a37143717031) = box27686_24_gram520_run0 :=
  box27686_24_gram520_run0_eq

private def box27686_24_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram520_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram520_left : Option (Grid 12) := box27686_24_gram520_leftRows.map Grid.ofRows
private theorem box27686_24_gram520_left_eq : splitChild? row27686Orientation.signs box27686_24_gram520_run0 0 0 1 10 (128860601135484) false = box27686_24_gram520_left := by decide +kernel

private def box27686_24_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram520_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram520_right : Option (Grid 12) := box27686_24_gram520_rightRows.map Grid.ofRows
private theorem box27686_24_gram520_right_eq : splitChild? row27686Orientation.signs box27686_24_gram520_run0 0 0 1 10 (128860601135484) true = box27686_24_gram520_right := by decide +kernel

private def box27686_24_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram520_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b781b281b198b1a5b26591749783b573827352738173217387a1ba81b78187413270b398b198b794917498a3b1939783987381738471705187415031a940b39887a390a38493a98398738173507384715371a341a041974087a390a38793a98375a1a471a371a341a0419840))).map Grid.toRows)
private def box27686_24_gram521_run0 : Option (Grid 12) := box27686_24_gram521_run0Rows.map Grid.ofRows
private theorem box27686_24_gram521_run0_eq : (box27686_24_gram520_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b781b281b198b1a5b26591749783b573827352738173217387a1ba81b78187413270b398b198b794917498a3b1939783987381738471705187415031a940b39887a390a38493a98398738173507384715371a341a041974087a390a38793a98375a1a471a371a341a0419840)) = box27686_24_gram521_run0 := by decide +kernel

private def box27686_24_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram521_run0.bind (run row27686Orientation.signs 26 0x52b6b265b573b732b781b281b198b1a5b26591749783b573827352738173217387a1ba81b78187413270b398b198b794917498a3))).map Grid.toRows)
private def box27686_24_gram521_run32 : Option (Grid 12) := box27686_24_gram521_run32Rows.map Grid.ofRows
private theorem box27686_24_gram521_run32_eq : (box27686_24_gram521_run0.bind (run row27686Orientation.signs 26 0x52b6b265b573b732b781b281b198b1a5b26591749783b573827352738173217387a1ba81b78187413270b398b198b794917498a3)) = box27686_24_gram521_run32 := by decide +kernel

private theorem box27686_24_gram521_run : box27686_24_gram520_left.bind (run row27686Orientation.signs 58 0x52b6b265b573b732b781b281b198b1a5b26591749783b573827352738173217387a1ba81b78187413270b398b198b794917498a3b1939783987381738471705187415031a940b39887a390a38493a98398738173507384715371a341a041974087a390a38793a98375a1a471a371a341a0419840) = box27686_24_gram521_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b265b573b732b781b281b198b1a5b26591749783b573827352738173217387a1ba81b78187413270b398b198b794917498a3b1939783987381738471705187415031a940b39887a390a38493a98398738173507384715371a341a041974087a390a38793a98375a1a471a371a341a0419840 box27686_24_gram521_run0_eq (box27686_24_gram521_run32_eq)

def box27686_24_gram521 : Tree 12 := .close 58 0x52b6b265b573b732b781b281b198b1a5b26591749783b573827352738173217387a1ba81b78187413270b398b198b794917498a3b1939783987381738471705187415031a940b39887a390a38493a98398738173507384715371a341a041974087a390a38793a98375a1a471a371a341a0419840
private theorem box27686_24_gram521_checked : box27686_24_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram520_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram521_run (by decide +kernel)

private def box27686_24_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram520_right.bind (run row27686Orientation.signs 10 0x984090a380a38493a98375a1a371a04180419840))).map Grid.toRows)
private def box27686_24_gram522_run0 : Option (Grid 12) := box27686_24_gram522_run0Rows.map Grid.ofRows
private theorem box27686_24_gram522_run0_eq : (box27686_24_gram520_right.bind (run row27686Orientation.signs 10 0x984090a380a38493a98375a1a371a04180419840)) = box27686_24_gram522_run0 := by decide +kernel

private theorem box27686_24_gram522_run : box27686_24_gram520_right.bind (run row27686Orientation.signs 10 0x984090a380a38493a98375a1a371a04180419840) = box27686_24_gram522_run0 :=
  box27686_24_gram522_run0_eq

private def box27686_24_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram522_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram522_left : Option (Grid 12) := box27686_24_gram522_leftRows.map Grid.ofRows
private theorem box27686_24_gram522_left_eq : splitChild? row27686Orientation.signs box27686_24_gram522_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram522_left := by decide +kernel

private def box27686_24_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram522_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram522_right : Option (Grid 12) := box27686_24_gram522_rightRows.map Grid.ofRows
private theorem box27686_24_gram522_right_eq : splitChild? row27686Orientation.signs box27686_24_gram522_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram522_right := by decide +kernel

private def box27686_24_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram522_left.bind (run row27686Orientation.signs 30 0xb265b573b398b783987397406320b39892a390a387939873527360525031403192a032709740b79497a387a3a983a2735273a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram523_run0 : Option (Grid 12) := box27686_24_gram523_run0Rows.map Grid.ofRows
private theorem box27686_24_gram523_run0_eq : (box27686_24_gram522_left.bind (run row27686Orientation.signs 30 0xb265b573b398b783987397406320b39892a390a387939873527360525031403192a032709740b79497a387a3a983a2735273a3715371437170313270)) = box27686_24_gram523_run0 := by decide +kernel

private theorem box27686_24_gram523_run : box27686_24_gram522_left.bind (run row27686Orientation.signs 30 0xb265b573b398b783987397406320b39892a390a387939873527360525031403192a032709740b79497a387a3a983a2735273a3715371437170313270) = box27686_24_gram523_run0 :=
  box27686_24_gram523_run0_eq

private def box27686_24_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram523_run0 0 0 1 7 (-100451590121312) false).map Grid.toRows)
private def box27686_24_gram523_left : Option (Grid 12) := box27686_24_gram523_leftRows.map Grid.ofRows
private theorem box27686_24_gram523_left_eq : splitChild? row27686Orientation.signs box27686_24_gram523_run0 0 0 1 7 (-100451590121312) false = box27686_24_gram523_left := by decide +kernel

private def box27686_24_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram523_run0 0 0 1 7 (-100451590121312) true).map Grid.toRows)
private def box27686_24_gram523_right : Option (Grid 12) := box27686_24_gram523_rightRows.map Grid.ofRows
private theorem box27686_24_gram523_right_eq : splitChild? row27686Orientation.signs box27686_24_gram523_run0 0 0 1 7 (-100451590121312) true = box27686_24_gram523_right := by decide +kernel

private def box27686_24_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram523_left.bind (run row27686Orientation.signs 29 0x92655273956296529571962192a03270a94097409140961061a5917497a395a390a3a983a27352732173a073a653635275a1a471a37153717031))).map Grid.toRows)
private def box27686_24_gram524_run0 : Option (Grid 12) := box27686_24_gram524_run0Rows.map Grid.ofRows
private theorem box27686_24_gram524_run0_eq : (box27686_24_gram523_left.bind (run row27686Orientation.signs 29 0x92655273956296529571962192a03270a94097409140961061a5917497a395a390a3a983a27352732173a073a653635275a1a471a37153717031)) = box27686_24_gram524_run0 := by decide +kernel

private theorem box27686_24_gram524_run : box27686_24_gram523_left.bind (run row27686Orientation.signs 29 0x92655273956296529571962192a03270a94097409140961061a5917497a395a390a3a983a27352732173a073a653635275a1a471a37153717031) = box27686_24_gram524_run0 :=
  box27686_24_gram524_run0_eq

def box27686_24_gram524 : Tree 12 := .close 29 0x92655273956296529571962192a03270a94097409140961061a5917497a395a390a3a983a27352732173a073a653635275a1a471a37153717031
private theorem box27686_24_gram524_checked : box27686_24_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram523_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram524_run (by decide +kernel)

private def box27686_24_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram523_right.bind (run row27686Orientation.signs 32 0x52b6b284b493b57382735273b792b3528471537192a042703270a940974042a7b265b79497a387a392a38493a983b573a27352738173a073b79275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram525_run0 : Option (Grid 12) := box27686_24_gram525_run0Rows.map Grid.ofRows
private theorem box27686_24_gram525_run0_eq : (box27686_24_gram523_right.bind (run row27686Orientation.signs 32 0x52b6b284b493b57382735273b792b3528471537192a042703270a940974042a7b265b79497a387a392a38493a983b573a27352738173a073b79275a1a471a371537143717031)) = box27686_24_gram525_run0 := by decide +kernel

private def box27686_24_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram525_run0.bind (run row27686Orientation.signs 3 0x52b6b284b493))).map Grid.toRows)
private def box27686_24_gram525_run32 : Option (Grid 12) := box27686_24_gram525_run32Rows.map Grid.ofRows
private theorem box27686_24_gram525_run32_eq : (box27686_24_gram525_run0.bind (run row27686Orientation.signs 3 0x52b6b284b493)) = box27686_24_gram525_run32 := by decide +kernel

private theorem box27686_24_gram525_run : box27686_24_gram523_right.bind (run row27686Orientation.signs 35 0x52b6b284b493b57382735273b792b3528471537192a042703270a940974042a7b265b79497a387a392a38493a983b573a27352738173a073b79275a1a471a371537143717031) = box27686_24_gram525_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b284b493b57382735273b792b3528471537192a042703270a940974042a7b265b79497a387a392a38493a983b573a27352738173a073b79275a1a471a371537143717031 box27686_24_gram525_run0_eq (box27686_24_gram525_run32_eq)

def box27686_24_gram525 : Tree 12 := .close 35 0x52b6b284b493b57382735273b792b3528471537192a042703270a940974042a7b265b79497a387a392a38493a983b573a27352738173a073b79275a1a471a371537143717031
private theorem box27686_24_gram525_checked : box27686_24_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram523_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram525_run (by decide +kernel)

def box27686_24_gram523 : Tree 12 := .split 30 0xb265b573b398b783987397406320b39892a390a387939873527360525031403192a032709740b79497a387a3a983a2735273a3715371437170313270 1 7 (-100451590121312) box27686_24_gram524 box27686_24_gram525
private theorem box27686_24_gram523_checked : box27686_24_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram522_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram523_run box27686_24_gram523_left_eq box27686_24_gram523_right_eq box27686_24_gram524_checked box27686_24_gram525_checked

private def box27686_24_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram522_right.bind (run row27686Orientation.signs 32 0x52b6b28382b1b375b175b265b573b732b7a8b198b265b193b573b792b352ba32b265b5738173b792b398b265b18487939873b573917392a0a9409740b39892a3b7839873a27382735273a051403132709740b79497a387a390a38793a9832173a0735073a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram526_run0 : Option (Grid 12) := box27686_24_gram526_run0Rows.map Grid.ofRows
private theorem box27686_24_gram526_run0_eq : (box27686_24_gram522_right.bind (run row27686Orientation.signs 32 0x52b6b28382b1b375b175b265b573b732b7a8b198b265b193b573b792b352ba32b265b5738173b792b398b265b18487939873b573917392a0a9409740b39892a3b7839873a27382735273a051403132709740b79497a387a390a38793a9832173a0735073a3715371437170313270)) = box27686_24_gram526_run0 := by decide +kernel

private def box27686_24_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram526_run0.bind (run row27686Orientation.signs 23 0x52b6b28382b1b375b175b265b573b732b7a8b198b265b193b573b792b352ba32b265b5738173b792b398b265b184))).map Grid.toRows)
private def box27686_24_gram526_run32 : Option (Grid 12) := box27686_24_gram526_run32Rows.map Grid.ofRows
private theorem box27686_24_gram526_run32_eq : (box27686_24_gram526_run0.bind (run row27686Orientation.signs 23 0x52b6b28382b1b375b175b265b573b732b7a8b198b265b193b573b792b352ba32b265b5738173b792b398b265b184)) = box27686_24_gram526_run32 := by decide +kernel

private theorem box27686_24_gram526_run : box27686_24_gram522_right.bind (run row27686Orientation.signs 55 0x52b6b28382b1b375b175b265b573b732b7a8b198b265b193b573b792b352ba32b265b5738173b792b398b265b18487939873b573917392a0a9409740b39892a3b7839873a27382735273a051403132709740b79497a387a390a38793a9832173a0735073a3715371437170313270) = box27686_24_gram526_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b28382b1b375b175b265b573b732b7a8b198b265b193b573b792b352ba32b265b5738173b792b398b265b18487939873b573917392a0a9409740b39892a3b7839873a27382735273a051403132709740b79497a387a390a38793a9832173a0735073a3715371437170313270 box27686_24_gram526_run0_eq (box27686_24_gram526_run32_eq)

def box27686_24_gram526 : Tree 12 := .close 55 0x52b6b28382b1b375b175b265b573b732b7a8b198b265b193b573b792b352ba32b265b5738173b792b398b265b18487939873b573917392a0a9409740b39892a3b7839873a27382735273a051403132709740b79497a387a390a38793a9832173a0735073a3715371437170313270
private theorem box27686_24_gram526_checked : box27686_24_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram522_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram526_run (by decide +kernel)

def box27686_24_gram522 : Tree 12 := .split 10 0x984090a380a38493a98375a1a371a04180419840 3 7 (-10290783233313) box27686_24_gram523 box27686_24_gram526
private theorem box27686_24_gram522_checked : box27686_24_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram520_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram522_run box27686_24_gram522_left_eq box27686_24_gram522_right_eq box27686_24_gram523_checked box27686_24_gram526_checked

def box27686_24_gram520 : Tree 12 := .split 19 0x84939840847184939871a9409740914080739741a041403187a39143a072a471a37143717031 1 10 (128860601135484) box27686_24_gram521 box27686_24_gram522
private theorem box27686_24_gram520_checked : box27686_24_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram514_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram520_run box27686_24_gram520_left_eq box27686_24_gram520_right_eq box27686_24_gram521_checked box27686_24_gram522_checked

def box27686_24_gram514 : Tree 12 := .split 0 0x0 1 7 (-106133392324147) box27686_24_gram515 box27686_24_gram520
private theorem box27686_24_gram514_checked : box27686_24_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram502_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram514_run box27686_24_gram514_left_eq box27686_24_gram514_right_eq box27686_24_gram515_checked box27686_24_gram520_checked

def box27686_24_gram502 : Tree 12 := .split 0 0x0 3 7 (-16201502563272) box27686_24_gram503 box27686_24_gram514
theorem box27686_24_gram502_checked : box27686_24_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram501_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram502_run box27686_24_gram502_left_eq box27686_24_gram502_right_eq box27686_24_gram503_checked box27686_24_gram514_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
