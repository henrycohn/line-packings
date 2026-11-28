module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram396_run : box27686_21_gram395_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram395_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram395_left

private def box27686_21_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram395_left 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram396_left : Option (Grid 12) := box27686_21_gram396_leftRows.map Grid.ofRows
private theorem box27686_21_gram396_left_eq : splitChild? row27686Orientation.signs box27686_21_gram395_left 0 0 3 7 (-17591877666999) false = box27686_21_gram396_left := by decide +kernel

private def box27686_21_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram395_left 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram396_right : Option (Grid 12) := box27686_21_gram396_rightRows.map Grid.ofRows
private theorem box27686_21_gram396_right_eq : splitChild? row27686Orientation.signs box27686_21_gram395_left 0 0 3 7 (-17591877666999) true = box27686_21_gram396_right := by decide +kernel

private def box27686_21_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram396_left.bind (run row27686Orientation.signs 2 0x97419831))).map Grid.toRows)
private def box27686_21_gram397_run0 : Option (Grid 12) := box27686_21_gram397_run0Rows.map Grid.ofRows
private theorem box27686_21_gram397_run0_eq : (box27686_21_gram396_left.bind (run row27686Orientation.signs 2 0x97419831)) = box27686_21_gram397_run0 := by decide +kernel

private theorem box27686_21_gram397_run : box27686_21_gram396_left.bind (run row27686Orientation.signs 2 0x97419831) = box27686_21_gram397_run0 :=
  box27686_21_gram397_run0_eq

private def box27686_21_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram397_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram397_left : Option (Grid 12) := box27686_21_gram397_leftRows.map Grid.ofRows
private theorem box27686_21_gram397_left_eq : splitChild? row27686Orientation.signs box27686_21_gram397_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram397_left := by decide +kernel

private def box27686_21_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram397_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram397_right : Option (Grid 12) := box27686_21_gram397_rightRows.map Grid.ofRows
private theorem box27686_21_gram397_right_eq : splitChild? row27686Orientation.signs box27686_21_gram397_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram397_right := by decide +kernel

private def box27686_21_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram397_left.bind (run row27686Orientation.signs 12 0xb7838793849380919871974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram398_run0 : Option (Grid 12) := box27686_21_gram398_run0Rows.map Grid.ofRows
private theorem box27686_21_gram398_run0_eq : (box27686_21_gram397_left.bind (run row27686Orientation.signs 12 0xb7838793849380919871974087a39143a471a37143717031)) = box27686_21_gram398_run0 := by decide +kernel

private theorem box27686_21_gram398_run : box27686_21_gram397_left.bind (run row27686Orientation.signs 12 0xb7838793849380919871974087a39143a471a37143717031) = box27686_21_gram398_run0 :=
  box27686_21_gram398_run0_eq

private def box27686_21_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram398_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram398_left : Option (Grid 12) := box27686_21_gram398_leftRows.map Grid.ofRows
private theorem box27686_21_gram398_left_eq : splitChild? row27686Orientation.signs box27686_21_gram398_run0 0 0 1 10 (127832457398717) false = box27686_21_gram398_left := by decide +kernel

private def box27686_21_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram398_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram398_right : Option (Grid 12) := box27686_21_gram398_rightRows.map Grid.ofRows
private theorem box27686_21_gram398_right_eq : splitChild? row27686Orientation.signs box27686_21_gram398_run0 0 0 1 10 (127832457398717) true = box27686_21_gram398_right := by decide +kernel

private def box27686_21_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram398_left.bind (run row27686Orientation.signs 9 0x40a884a7a09480a3a983a083a471a371a041))).map Grid.toRows)
private def box27686_21_gram399_run0 : Option (Grid 12) := box27686_21_gram399_run0Rows.map Grid.ofRows
private theorem box27686_21_gram399_run0_eq : (box27686_21_gram398_left.bind (run row27686Orientation.signs 9 0x40a884a7a09480a3a983a083a471a371a041)) = box27686_21_gram399_run0 := by decide +kernel

private theorem box27686_21_gram399_run : box27686_21_gram398_left.bind (run row27686Orientation.signs 9 0x40a884a7a09480a3a983a083a471a371a041) = box27686_21_gram399_run0 :=
  box27686_21_gram399_run0_eq

def box27686_21_gram399 : Tree 12 := .close 9 0x40a884a7a09480a3a983a083a471a371a041
private theorem box27686_21_gram399_checked : box27686_21_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram398_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram399_run (by decide +kernel)

private def box27686_21_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram398_right.bind (run row27686Orientation.signs 28 0x85b995b885a49873b5739573857354a18571a490b3a9b39884a7b79497a387a390a3a98398735371a341a94087a3a07375a1a471a371a041))).map Grid.toRows)
private def box27686_21_gram400_run0 : Option (Grid 12) := box27686_21_gram400_run0Rows.map Grid.ofRows
private theorem box27686_21_gram400_run0_eq : (box27686_21_gram398_right.bind (run row27686Orientation.signs 28 0x85b995b885a49873b5739573857354a18571a490b3a9b39884a7b79497a387a390a3a98398735371a341a94087a3a07375a1a471a371a041)) = box27686_21_gram400_run0 := by decide +kernel

private theorem box27686_21_gram400_run : box27686_21_gram398_right.bind (run row27686Orientation.signs 28 0x85b995b885a49873b5739573857354a18571a490b3a9b39884a7b79497a387a390a3a98398735371a341a94087a3a07375a1a471a371a041) = box27686_21_gram400_run0 :=
  box27686_21_gram400_run0_eq

def box27686_21_gram400 : Tree 12 := .close 28 0x85b995b885a49873b5739573857354a18571a490b3a9b39884a7b79497a387a390a3a98398735371a341a94087a3a07375a1a471a371a041
private theorem box27686_21_gram400_checked : box27686_21_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram398_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram400_run (by decide +kernel)

def box27686_21_gram398 : Tree 12 := .split 12 0xb7838793849380919871974087a39143a471a37143717031 1 10 (127832457398717) box27686_21_gram399 box27686_21_gram400
private theorem box27686_21_gram398_checked : box27686_21_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram398_run box27686_21_gram398_left_eq box27686_21_gram398_right_eq box27686_21_gram399_checked box27686_21_gram400_checked

private def box27686_21_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram397_right.bind (run row27686Orientation.signs 24 0xb783b39887938493987392739840974087938493807380919871847140313270974087a384939143a072a37143717031))).map Grid.toRows)
private def box27686_21_gram401_run0 : Option (Grid 12) := box27686_21_gram401_run0Rows.map Grid.ofRows
private theorem box27686_21_gram401_run0_eq : (box27686_21_gram397_right.bind (run row27686Orientation.signs 24 0xb783b39887938493987392739840974087938493807380919871847140313270974087a384939143a072a37143717031)) = box27686_21_gram401_run0 := by decide +kernel

private theorem box27686_21_gram401_run : box27686_21_gram397_right.bind (run row27686Orientation.signs 24 0xb783b39887938493987392739840974087938493807380919871847140313270974087a384939143a072a37143717031) = box27686_21_gram401_run0 :=
  box27686_21_gram401_run0_eq

private def box27686_21_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram401_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram401_left : Option (Grid 12) := box27686_21_gram401_leftRows.map Grid.ofRows
private theorem box27686_21_gram401_left_eq : splitChild? row27686Orientation.signs box27686_21_gram401_run0 0 0 1 10 (127832457398717) false = box27686_21_gram401_left := by decide +kernel

private def box27686_21_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram401_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram401_right : Option (Grid 12) := box27686_21_gram401_rightRows.map Grid.ofRows
private theorem box27686_21_gram401_right_eq : splitChild? row27686Orientation.signs box27686_21_gram401_run0 0 0 1 10 (127832457398717) true = box27686_21_gram401_right := by decide +kernel

private def box27686_21_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram401_left.bind (run row27686Orientation.signs 32 0xb754b753b453b352b73275815481b571857187518451b790b490327085b9b0a995b873a8b598b398b198b098b265b065a084917495a390a380a3b193b093a983b7839783b4839873b57385738173605287a184a1857170518741a341a041804150415031a490a940b39884a7b794b18497a387a390a3a983987395735273817354715371a341a041a94087a375a1a471a371a041))).map Grid.toRows)
private def box27686_21_gram402_run0 : Option (Grid 12) := box27686_21_gram402_run0Rows.map Grid.ofRows
private theorem box27686_21_gram402_run0_eq : (box27686_21_gram401_left.bind (run row27686Orientation.signs 32 0xb754b753b453b352b73275815481b571857187518451b790b490327085b9b0a995b873a8b598b398b198b098b265b065a084917495a390a380a3b193b093a983b7839783b4839873b57385738173605287a184a1857170518741a341a041804150415031a490a940b39884a7b794b18497a387a390a3a983987395735273817354715371a341a041a94087a375a1a471a371a041)) = box27686_21_gram402_run0 := by decide +kernel

private def box27686_21_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram402_run0.bind (run row27686Orientation.signs 32 0xb754b753b453b352b73275815481b571857187518451b790b490327085b9b0a995b873a8b598b398b198b098b265b065a084917495a390a380a3b193b093a983b7839783b4839873b57385738173605287a184a1))).map Grid.toRows)
private def box27686_21_gram402_run32 : Option (Grid 12) := box27686_21_gram402_run32Rows.map Grid.ofRows
private theorem box27686_21_gram402_run32_eq : (box27686_21_gram402_run0.bind (run row27686Orientation.signs 32 0xb754b753b453b352b73275815481b571857187518451b790b490327085b9b0a995b873a8b598b398b198b098b265b065a084917495a390a380a3b193b093a983b7839783b4839873b57385738173605287a184a1)) = box27686_21_gram402_run32 := by decide +kernel

private def box27686_21_gram402_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram402_run32.bind (run row27686Orientation.signs 10 0xb754b753b453b352b73275815481b57185718751))).map Grid.toRows)
private def box27686_21_gram402_run64 : Option (Grid 12) := box27686_21_gram402_run64Rows.map Grid.ofRows
private theorem box27686_21_gram402_run64_eq : (box27686_21_gram402_run32.bind (run row27686Orientation.signs 10 0xb754b753b453b352b73275815481b57185718751)) = box27686_21_gram402_run64 := by decide +kernel

private theorem box27686_21_gram402_run : box27686_21_gram401_left.bind (run row27686Orientation.signs 74 0xb754b753b453b352b73275815481b571857187518451b790b490327085b9b0a995b873a8b598b398b198b098b265b065a084917495a390a380a3b193b093a983b7839783b4839873b57385738173605287a184a1857170518741a341a041804150415031a490a940b39884a7b794b18497a387a390a3a983987395735273817354715371a341a041a94087a375a1a471a371a041) = box27686_21_gram402_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb754b753b453b352b73275815481b571857187518451b790b490327085b9b0a995b873a8b598b398b198b098b265b065a084917495a390a380a3b193b093a983b7839783b4839873b57385738173605287a184a1857170518741a341a041804150415031a490a940b39884a7b794b18497a387a390a3a983987395735273817354715371a341a041a94087a375a1a471a371a041 box27686_21_gram402_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb754b753b453b352b73275815481b571857187518451b790b490327085b9b0a995b873a8b598b398b198b098b265b065a084917495a390a380a3b193b093a983b7839783b4839873b57385738173605287a184a1 box27686_21_gram402_run32_eq (box27686_21_gram402_run64_eq))

def box27686_21_gram402 : Tree 12 := .close 74 0xb754b753b453b352b73275815481b571857187518451b790b490327085b9b0a995b873a8b598b398b198b098b265b065a084917495a390a380a3b193b093a983b7839783b4839873b57385738173605287a184a1857170518741a341a041804150415031a490a940b39884a7b794b18497a387a390a3a983987395735273817354715371a341a041a94087a375a1a471a371a041
private theorem box27686_21_gram402_checked : box27686_21_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram401_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram402_run (by decide +kernel)

private def box27686_21_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram401_right.bind (run row27686Orientation.signs 18 0xb794b78397319140b39890a39873a94087a3a9835371a341a041504175a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram403_run0 : Option (Grid 12) := box27686_21_gram403_run0Rows.map Grid.ofRows
private theorem box27686_21_gram403_run0_eq : (box27686_21_gram401_right.bind (run row27686Orientation.signs 18 0xb794b78397319140b39890a39873a94087a3a9835371a341a041504175a154a1a471a371)) = box27686_21_gram403_run0 := by decide +kernel

private theorem box27686_21_gram403_run : box27686_21_gram401_right.bind (run row27686Orientation.signs 18 0xb794b78397319140b39890a39873a94087a3a9835371a341a041504175a154a1a471a371) = box27686_21_gram403_run0 :=
  box27686_21_gram403_run0_eq

private def box27686_21_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram403_run0 0 0 3 7 (-23524602819151) false).map Grid.toRows)
private def box27686_21_gram403_left : Option (Grid 12) := box27686_21_gram403_leftRows.map Grid.ofRows
private theorem box27686_21_gram403_left_eq : splitChild? row27686Orientation.signs box27686_21_gram403_run0 0 0 3 7 (-23524602819151) false = box27686_21_gram403_left := by decide +kernel

private def box27686_21_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram403_run0 0 0 3 7 (-23524602819151) true).map Grid.toRows)
private def box27686_21_gram403_right : Option (Grid 12) := box27686_21_gram403_rightRows.map Grid.ofRows
private theorem box27686_21_gram403_right_eq : splitChild? row27686Orientation.signs box27686_21_gram403_run0 0 0 3 7 (-23524602819151) true = box27686_21_gram403_right := by decide +kernel

private def box27686_21_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram403_left.bind (run row27686Orientation.signs 32 0xb253b562b352b571b790b3a9a9b8b7a8b2a8b198b1a5b265b065b0839873b573827391738173b792b3526052ba90a9409740b398b265b065b79492a390a38793b0939873b573a2735273b79260525371a04197315031403192a03270a94097409140b398b265b79487a375a392a390a380a3a9839873b573a2735273a073a37153714371973170313270))).map Grid.toRows)
private def box27686_21_gram404_run0 : Option (Grid 12) := box27686_21_gram404_run0Rows.map Grid.ofRows
private theorem box27686_21_gram404_run0_eq : (box27686_21_gram403_left.bind (run row27686Orientation.signs 32 0xb253b562b352b571b790b3a9a9b8b7a8b2a8b198b1a5b265b065b0839873b573827391738173b792b3526052ba90a9409740b398b265b065b79492a390a38793b0939873b573a2735273b79260525371a04197315031403192a03270a94097409140b398b265b79487a375a392a390a380a3a9839873b573a2735273a073a37153714371973170313270)) = box27686_21_gram404_run0 := by decide +kernel

private def box27686_21_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram404_run0.bind (run row27686Orientation.signs 32 0xb253b562b352b571b790b3a9a9b8b7a8b2a8b198b1a5b265b065b0839873b573827391738173b792b3526052ba90a9409740b398b265b065b79492a390a38793b0939873b573a2735273))).map Grid.toRows)
private def box27686_21_gram404_run32 : Option (Grid 12) := box27686_21_gram404_run32Rows.map Grid.ofRows
private theorem box27686_21_gram404_run32_eq : (box27686_21_gram404_run0.bind (run row27686Orientation.signs 32 0xb253b562b352b571b790b3a9a9b8b7a8b2a8b198b1a5b265b065b0839873b573827391738173b792b3526052ba90a9409740b398b265b065b79492a390a38793b0939873b573a2735273)) = box27686_21_gram404_run32 := by decide +kernel

private def box27686_21_gram404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram404_run32.bind (run row27686Orientation.signs 5 0xb253b562b352b571b790))).map Grid.toRows)
private def box27686_21_gram404_run64 : Option (Grid 12) := box27686_21_gram404_run64Rows.map Grid.ofRows
private theorem box27686_21_gram404_run64_eq : (box27686_21_gram404_run32.bind (run row27686Orientation.signs 5 0xb253b562b352b571b790)) = box27686_21_gram404_run64 := by decide +kernel

private theorem box27686_21_gram404_run : box27686_21_gram403_left.bind (run row27686Orientation.signs 69 0xb253b562b352b571b790b3a9a9b8b7a8b2a8b198b1a5b265b065b0839873b573827391738173b792b3526052ba90a9409740b398b265b065b79492a390a38793b0939873b573a2735273b79260525371a04197315031403192a03270a94097409140b398b265b79487a375a392a390a380a3a9839873b573a2735273a073a37153714371973170313270) = box27686_21_gram404_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xb253b562b352b571b790b3a9a9b8b7a8b2a8b198b1a5b265b065b0839873b573827391738173b792b3526052ba90a9409740b398b265b065b79492a390a38793b0939873b573a2735273b79260525371a04197315031403192a03270a94097409140b398b265b79487a375a392a390a380a3a9839873b573a2735273a073a37153714371973170313270 box27686_21_gram404_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xb253b562b352b571b790b3a9a9b8b7a8b2a8b198b1a5b265b065b0839873b573827391738173b792b3526052ba90a9409740b398b265b065b79492a390a38793b0939873b573a2735273 box27686_21_gram404_run32_eq (box27686_21_gram404_run64_eq))

def box27686_21_gram404 : Tree 12 := .close 69 0xb253b562b352b571b790b3a9a9b8b7a8b2a8b198b1a5b265b065b0839873b573827391738173b792b3526052ba90a9409740b398b265b065b79492a390a38793b0939873b573a2735273b79260525371a04197315031403192a03270a94097409140b398b265b79487a375a392a390a380a3a9839873b573a2735273a073a37153714371973170313270
private theorem box27686_21_gram404_checked : box27686_21_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram403_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram404_run (by decide +kernel)

private def box27686_21_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram403_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b375b265b5738273b792ba32b398b26592a387939873b573a2735273b79232709740b398b265b79497a387a392a3a9839873b573a2735273a37170313270))).map Grid.toRows)
private def box27686_21_gram405_run0 : Option (Grid 12) := box27686_21_gram405_run0Rows.map Grid.ofRows
private theorem box27686_21_gram405_run0_eq : (box27686_21_gram403_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b375b265b5738273b792ba32b398b26592a387939873b573a2735273b79232709740b398b265b79497a387a392a3a9839873b573a2735273a37170313270)) = box27686_21_gram405_run0 := by decide +kernel

private def box27686_21_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram405_run0.bind (run row27686Orientation.signs 4 0xb753b562b732b7a8))).map Grid.toRows)
private def box27686_21_gram405_run32 : Option (Grid 12) := box27686_21_gram405_run32Rows.map Grid.ofRows
private theorem box27686_21_gram405_run32_eq : (box27686_21_gram405_run0.bind (run row27686Orientation.signs 4 0xb753b562b732b7a8)) = box27686_21_gram405_run32 := by decide +kernel

private theorem box27686_21_gram405_run : box27686_21_gram403_right.bind (run row27686Orientation.signs 36 0xb753b562b732b7a8b2a8b375b265b5738273b792ba32b398b26592a387939873b573a2735273b79232709740b398b265b79497a387a392a3a9839873b573a2735273a37170313270) = box27686_21_gram405_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb753b562b732b7a8b2a8b375b265b5738273b792ba32b398b26592a387939873b573a2735273b79232709740b398b265b79497a387a392a3a9839873b573a2735273a37170313270 box27686_21_gram405_run0_eq (box27686_21_gram405_run32_eq)

def box27686_21_gram405 : Tree 12 := .close 36 0xb753b562b732b7a8b2a8b375b265b5738273b792ba32b398b26592a387939873b573a2735273b79232709740b398b265b79497a387a392a3a9839873b573a2735273a37170313270
private theorem box27686_21_gram405_checked : box27686_21_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram403_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram405_run (by decide +kernel)

def box27686_21_gram403 : Tree 12 := .split 18 0xb794b78397319140b39890a39873a94087a3a9835371a341a041504175a154a1a471a371 3 7 (-23524602819151) box27686_21_gram404 box27686_21_gram405
private theorem box27686_21_gram403_checked : box27686_21_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram401_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram403_run box27686_21_gram403_left_eq box27686_21_gram403_right_eq box27686_21_gram404_checked box27686_21_gram405_checked

def box27686_21_gram401 : Tree 12 := .split 24 0xb783b39887938493987392739840974087938493807380919871847140313270974087a384939143a072a37143717031 1 10 (127832457398717) box27686_21_gram402 box27686_21_gram403
private theorem box27686_21_gram401_checked : box27686_21_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram397_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram401_run box27686_21_gram401_left_eq box27686_21_gram401_right_eq box27686_21_gram402_checked box27686_21_gram403_checked

def box27686_21_gram397 : Tree 12 := .split 2 0x97419831 1 7 (-104969822908417) box27686_21_gram398 box27686_21_gram401
private theorem box27686_21_gram397_checked : box27686_21_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram396_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram397_run box27686_21_gram397_left_eq box27686_21_gram397_right_eq box27686_21_gram398_checked box27686_21_gram401_checked

private theorem box27686_21_gram406_run : box27686_21_gram396_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram396_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram396_right

private def box27686_21_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram396_right 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram406_left : Option (Grid 12) := box27686_21_gram406_leftRows.map Grid.ofRows
private theorem box27686_21_gram406_left_eq : splitChild? row27686Orientation.signs box27686_21_gram396_right 0 0 1 7 (-104969822908417) false = box27686_21_gram406_left := by decide +kernel

private def box27686_21_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram396_right 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram406_right : Option (Grid 12) := box27686_21_gram406_rightRows.map Grid.ofRows
private theorem box27686_21_gram406_right_eq : splitChild? row27686Orientation.signs box27686_21_gram396_right 0 0 1 7 (-104969822908417) true = box27686_21_gram406_right := by decide +kernel

private def box27686_21_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram406_left.bind (run row27686Orientation.signs 27 0xb783b398879384939873984084a797a387938493a983217380738091987140313270a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_21_gram407_run0 : Option (Grid 12) := box27686_21_gram407_run0Rows.map Grid.ofRows
private theorem box27686_21_gram407_run0_eq : (box27686_21_gram406_left.bind (run row27686Orientation.signs 27 0xb783b398879384939873984084a797a387938493a983217380738091987140313270a940974087a3a0739143a471a371437197417031)) = box27686_21_gram407_run0 := by decide +kernel

private theorem box27686_21_gram407_run : box27686_21_gram406_left.bind (run row27686Orientation.signs 27 0xb783b398879384939873984084a797a387938493a983217380738091987140313270a940974087a3a0739143a471a371437197417031) = box27686_21_gram407_run0 :=
  box27686_21_gram407_run0_eq

private def box27686_21_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram407_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram407_left : Option (Grid 12) := box27686_21_gram407_leftRows.map Grid.ofRows
private theorem box27686_21_gram407_left_eq : splitChild? row27686Orientation.signs box27686_21_gram407_run0 0 0 1 10 (127832457398717) false = box27686_21_gram407_left := by decide +kernel

private def box27686_21_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram407_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram407_right : Option (Grid 12) := box27686_21_gram407_rightRows.map Grid.ofRows
private theorem box27686_21_gram407_right_eq : splitChild? row27686Orientation.signs box27686_21_gram407_run0 0 0 1 10 (127832457398717) true = box27686_21_gram407_right := by decide +kernel

private def box27686_21_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram407_left.bind (run row27686Orientation.signs 7 0x40a880a7a09480a3a983a471a371))).map Grid.toRows)
private def box27686_21_gram408_run0 : Option (Grid 12) := box27686_21_gram408_run0Rows.map Grid.ofRows
private theorem box27686_21_gram408_run0_eq : (box27686_21_gram407_left.bind (run row27686Orientation.signs 7 0x40a880a7a09480a3a983a471a371)) = box27686_21_gram408_run0 := by decide +kernel

private theorem box27686_21_gram408_run : box27686_21_gram407_left.bind (run row27686Orientation.signs 7 0x40a880a7a09480a3a983a471a371) = box27686_21_gram408_run0 :=
  box27686_21_gram408_run0_eq

def box27686_21_gram408 : Tree 12 := .close 7 0x40a880a7a09480a3a983a471a371
private theorem box27686_21_gram408_checked : box27686_21_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram408_run (by decide +kernel)

private def box27686_21_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram407_right.bind (run row27686Orientation.signs 32 0xb753b562b732b281b3a9a9b8b7a852b6b1a5b375b265b2a3b5738273b1738173ba32b732b3a9b265b79497a387a3b193b783b573a273a341a490a940b3a9b39890a3a983987352735371a341a041a940b79497a387a390a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_21_gram409_run0 : Option (Grid 12) := box27686_21_gram409_run0Rows.map Grid.ofRows
private theorem box27686_21_gram409_run0_eq : (box27686_21_gram407_right.bind (run row27686Orientation.signs 32 0xb753b562b732b281b3a9a9b8b7a852b6b1a5b375b265b2a3b5738273b1738173ba32b732b3a9b265b79497a387a3b193b783b573a273a341a490a940b3a9b39890a3a983987352735371a341a041a940b79497a387a390a3a98375a1a471a371a041)) = box27686_21_gram409_run0 := by decide +kernel

private def box27686_21_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram409_run0.bind (run row27686Orientation.signs 17 0xb753b562b732b281b3a9a9b8b7a852b6b1a5b375b265b2a3b5738273b1738173ba32))).map Grid.toRows)
private def box27686_21_gram409_run32 : Option (Grid 12) := box27686_21_gram409_run32Rows.map Grid.ofRows
private theorem box27686_21_gram409_run32_eq : (box27686_21_gram409_run0.bind (run row27686Orientation.signs 17 0xb753b562b732b281b3a9a9b8b7a852b6b1a5b375b265b2a3b5738273b1738173ba32)) = box27686_21_gram409_run32 := by decide +kernel

private theorem box27686_21_gram409_run : box27686_21_gram407_right.bind (run row27686Orientation.signs 49 0xb753b562b732b281b3a9a9b8b7a852b6b1a5b375b265b2a3b5738273b1738173ba32b732b3a9b265b79497a387a3b193b783b573a273a341a490a940b3a9b39890a3a983987352735371a341a041a940b79497a387a390a3a98375a1a471a371a041) = box27686_21_gram409_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb753b562b732b281b3a9a9b8b7a852b6b1a5b375b265b2a3b5738273b1738173ba32b732b3a9b265b79497a387a3b193b783b573a273a341a490a940b3a9b39890a3a983987352735371a341a041a940b79497a387a390a3a98375a1a471a371a041 box27686_21_gram409_run0_eq (box27686_21_gram409_run32_eq)

def box27686_21_gram409 : Tree 12 := .close 49 0xb753b562b732b281b3a9a9b8b7a852b6b1a5b375b265b2a3b5738273b1738173ba32b732b3a9b265b79497a387a3b193b783b573a273a341a490a940b3a9b39890a3a983987352735371a341a041a940b79497a387a390a3a98375a1a471a371a041
private theorem box27686_21_gram409_checked : box27686_21_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram407_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram409_run (by decide +kernel)

def box27686_21_gram407 : Tree 12 := .split 27 0xb783b398879384939873984084a797a387938493a983217380738091987140313270a940974087a3a0739143a471a371437197417031 1 10 (127832457398717) box27686_21_gram408 box27686_21_gram409
private theorem box27686_21_gram407_checked : box27686_21_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram406_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram407_run box27686_21_gram407_left_eq box27686_21_gram407_right_eq box27686_21_gram408_checked box27686_21_gram409_checked

private def box27686_21_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram406_right.bind (run row27686Orientation.signs 26 0xb7838793849398408493809198408471a94097408493847392738073a04198314031327087a39143a072a471a371437197417031))).map Grid.toRows)
private def box27686_21_gram410_run0 : Option (Grid 12) := box27686_21_gram410_run0Rows.map Grid.ofRows
private theorem box27686_21_gram410_run0_eq : (box27686_21_gram406_right.bind (run row27686Orientation.signs 26 0xb7838793849398408493809198408471a94097408493847392738073a04198314031327087a39143a072a471a371437197417031)) = box27686_21_gram410_run0 := by decide +kernel

private theorem box27686_21_gram410_run : box27686_21_gram406_right.bind (run row27686Orientation.signs 26 0xb7838793849398408493809198408471a94097408493847392738073a04198314031327087a39143a072a471a371437197417031) = box27686_21_gram410_run0 :=
  box27686_21_gram410_run0_eq

private def box27686_21_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram410_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram410_left : Option (Grid 12) := box27686_21_gram410_leftRows.map Grid.ofRows
private theorem box27686_21_gram410_left_eq : splitChild? row27686Orientation.signs box27686_21_gram410_run0 0 0 1 10 (127832457398717) false = box27686_21_gram410_left := by decide +kernel

private def box27686_21_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram410_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram410_right : Option (Grid 12) := box27686_21_gram410_rightRows.map Grid.ofRows
private theorem box27686_21_gram410_right_eq : splitChild? row27686Orientation.signs box27686_21_gram410_run0 0 0 1 10 (127832457398717) true = box27686_21_gram410_right := by decide +kernel

private def box27686_21_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram410_left.bind (run row27686Orientation.signs 32 0xa58454818451a49085b985a995b8b598a094957498a390a3a9839783b57395738573817387a154a185718741a341a490a940b398b794a09487a390a3a983978398738173847154715371a341a041a490a940a09487a390a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_21_gram411_run0 : Option (Grid 12) := box27686_21_gram411_run0Rows.map Grid.ofRows
private theorem box27686_21_gram411_run0_eq : (box27686_21_gram410_left.bind (run row27686Orientation.signs 32 0xa58454818451a49085b985a995b8b598a094957498a390a3a9839783b57395738573817387a154a185718741a341a490a940b398b794a09487a390a3a983978398738173847154715371a341a041a490a940a09487a390a3a98375a1a471a371a041)) = box27686_21_gram411_run0 := by decide +kernel

private def box27686_21_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram411_run0.bind (run row27686Orientation.signs 17 0xa58454818451a49085b985a995b8b598a094957498a390a3a9839783b57395738573))).map Grid.toRows)
private def box27686_21_gram411_run32 : Option (Grid 12) := box27686_21_gram411_run32Rows.map Grid.ofRows
private theorem box27686_21_gram411_run32_eq : (box27686_21_gram411_run0.bind (run row27686Orientation.signs 17 0xa58454818451a49085b985a995b8b598a094957498a390a3a9839783b57395738573)) = box27686_21_gram411_run32 := by decide +kernel

private theorem box27686_21_gram411_run : box27686_21_gram410_left.bind (run row27686Orientation.signs 49 0xa58454818451a49085b985a995b8b598a094957498a390a3a9839783b57395738573817387a154a185718741a341a490a940b398b794a09487a390a3a983978398738173847154715371a341a041a490a940a09487a390a3a98375a1a471a371a041) = box27686_21_gram411_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa58454818451a49085b985a995b8b598a094957498a390a3a9839783b57395738573817387a154a185718741a341a490a940b398b794a09487a390a3a983978398738173847154715371a341a041a490a940a09487a390a3a98375a1a471a371a041 box27686_21_gram411_run0_eq (box27686_21_gram411_run32_eq)

def box27686_21_gram411 : Tree 12 := .close 49 0xa58454818451a49085b985a995b8b598a094957498a390a3a9839783b57395738573817387a154a185718741a341a490a940b398b794a09487a390a3a983978398738173847154715371a341a041a490a940a09487a390a3a98375a1a471a371a041
private theorem box27686_21_gram411_checked : box27686_21_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram411_run (by decide +kernel)

private def box27686_21_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram410_right.bind (run row27686Orientation.signs 8 0x63206052503187a35273537175a1a371))).map Grid.toRows)
private def box27686_21_gram412_run0 : Option (Grid 12) := box27686_21_gram412_run0Rows.map Grid.ofRows
private theorem box27686_21_gram412_run0_eq : (box27686_21_gram410_right.bind (run row27686Orientation.signs 8 0x63206052503187a35273537175a1a371)) = box27686_21_gram412_run0 := by decide +kernel

private theorem box27686_21_gram412_run : box27686_21_gram410_right.bind (run row27686Orientation.signs 8 0x63206052503187a35273537175a1a371) = box27686_21_gram412_run0 :=
  box27686_21_gram412_run0_eq

private def box27686_21_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram412_run0 0 0 3 7 (-11659152514847) false).map Grid.toRows)
private def box27686_21_gram412_left : Option (Grid 12) := box27686_21_gram412_leftRows.map Grid.ofRows
private theorem box27686_21_gram412_left_eq : splitChild? row27686Orientation.signs box27686_21_gram412_run0 0 0 3 7 (-11659152514847) false = box27686_21_gram412_left := by decide +kernel

private def box27686_21_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram412_run0 0 0 3 7 (-11659152514847) true).map Grid.toRows)
private def box27686_21_gram412_right : Option (Grid 12) := box27686_21_gram412_rightRows.map Grid.ofRows
private theorem box27686_21_gram412_right_eq : splitChild? row27686Orientation.signs box27686_21_gram412_run0 0 0 3 7 (-11659152514847) true = box27686_21_gram412_right := by decide +kernel

private def box27686_21_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram412_left.bind (run row27686Orientation.signs 32 0x7693967376327691967063b996b8b39861a59873a653769263526052862161a582735273917381732173a65363523270974097a387a392a390a38793a9839873a2735273a371537170313270))).map Grid.toRows)
private def box27686_21_gram413_run0 : Option (Grid 12) := box27686_21_gram413_run0Rows.map Grid.ofRows
private theorem box27686_21_gram413_run0_eq : (box27686_21_gram412_left.bind (run row27686Orientation.signs 32 0x7693967376327691967063b996b8b39861a59873a653769263526052862161a582735273917381732173a65363523270974097a387a392a390a38793a9839873a2735273a371537170313270)) = box27686_21_gram413_run0 := by decide +kernel

private def box27686_21_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram413_run0.bind (run row27686Orientation.signs 6 0x7693967376327691967063b9))).map Grid.toRows)
private def box27686_21_gram413_run32 : Option (Grid 12) := box27686_21_gram413_run32Rows.map Grid.ofRows
private theorem box27686_21_gram413_run32_eq : (box27686_21_gram413_run0.bind (run row27686Orientation.signs 6 0x7693967376327691967063b9)) = box27686_21_gram413_run32 := by decide +kernel

private theorem box27686_21_gram413_run : box27686_21_gram412_left.bind (run row27686Orientation.signs 38 0x7693967376327691967063b996b8b39861a59873a653769263526052862161a582735273917381732173a65363523270974097a387a392a390a38793a9839873a2735273a371537170313270) = box27686_21_gram413_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x7693967376327691967063b996b8b39861a59873a653769263526052862161a582735273917381732173a65363523270974097a387a392a390a38793a9839873a2735273a371537170313270 box27686_21_gram413_run0_eq (box27686_21_gram413_run32_eq)

def box27686_21_gram413 : Tree 12 := .close 38 0x7693967376327691967063b996b8b39861a59873a653769263526052862161a582735273917381732173a65363523270974097a387a392a390a38793a9839873a2735273a371537170313270
private theorem box27686_21_gram413_checked : box27686_21_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram413_run (by decide +kernel)

private def box27686_21_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram412_right.bind (run row27686Orientation.signs 32 0x95629671957196b852b6b2a3b5738621b39861a5b794917492a3b78397839873a2738273527381732173a6537692635292a03270a9409740b39897a387a392a390a38793a9839873a2735273a073a371537170313270))).map Grid.toRows)
private def box27686_21_gram414_run0 : Option (Grid 12) := box27686_21_gram414_run0Rows.map Grid.ofRows
private theorem box27686_21_gram414_run0_eq : (box27686_21_gram412_right.bind (run row27686Orientation.signs 32 0x95629671957196b852b6b2a3b5738621b39861a5b794917492a3b78397839873a2738273527381732173a6537692635292a03270a9409740b39897a387a392a390a38793a9839873a2735273a073a371537170313270)) = box27686_21_gram414_run0 := by decide +kernel

private def box27686_21_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram414_run0.bind (run row27686Orientation.signs 11 0x95629671957196b852b6b2a3b5738621b39861a5b794))).map Grid.toRows)
private def box27686_21_gram414_run32 : Option (Grid 12) := box27686_21_gram414_run32Rows.map Grid.ofRows
private theorem box27686_21_gram414_run32_eq : (box27686_21_gram414_run0.bind (run row27686Orientation.signs 11 0x95629671957196b852b6b2a3b5738621b39861a5b794)) = box27686_21_gram414_run32 := by decide +kernel

private theorem box27686_21_gram414_run : box27686_21_gram412_right.bind (run row27686Orientation.signs 43 0x95629671957196b852b6b2a3b5738621b39861a5b794917492a3b78397839873a2738273527381732173a6537692635292a03270a9409740b39897a387a392a390a38793a9839873a2735273a073a371537170313270) = box27686_21_gram414_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x95629671957196b852b6b2a3b5738621b39861a5b794917492a3b78397839873a2738273527381732173a6537692635292a03270a9409740b39897a387a392a390a38793a9839873a2735273a073a371537170313270 box27686_21_gram414_run0_eq (box27686_21_gram414_run32_eq)

def box27686_21_gram414 : Tree 12 := .close 43 0x95629671957196b852b6b2a3b5738621b39861a5b794917492a3b78397839873a2738273527381732173a6537692635292a03270a9409740b39897a387a392a390a38793a9839873a2735273a073a371537170313270
private theorem box27686_21_gram414_checked : box27686_21_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram414_run (by decide +kernel)

def box27686_21_gram412 : Tree 12 := .split 8 0x63206052503187a35273537175a1a371 3 7 (-11659152514847) box27686_21_gram413 box27686_21_gram414
private theorem box27686_21_gram412_checked : box27686_21_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram412_run box27686_21_gram412_left_eq box27686_21_gram412_right_eq box27686_21_gram413_checked box27686_21_gram414_checked

def box27686_21_gram410 : Tree 12 := .split 26 0xb7838793849398408493809198408471a94097408493847392738073a04198314031327087a39143a072a471a371437197417031 1 10 (127832457398717) box27686_21_gram411 box27686_21_gram412
private theorem box27686_21_gram410_checked : box27686_21_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram406_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram410_run box27686_21_gram410_left_eq box27686_21_gram410_right_eq box27686_21_gram411_checked box27686_21_gram412_checked

def box27686_21_gram406 : Tree 12 := .split 0 0x0 1 7 (-104969822908417) box27686_21_gram407 box27686_21_gram410
private theorem box27686_21_gram406_checked : box27686_21_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram406_run box27686_21_gram406_left_eq box27686_21_gram406_right_eq box27686_21_gram407_checked box27686_21_gram410_checked

def box27686_21_gram396 : Tree 12 := .split 0 0x0 3 7 (-17591877666999) box27686_21_gram397 box27686_21_gram406
theorem box27686_21_gram396_checked : box27686_21_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram395_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram396_run box27686_21_gram396_left_eq box27686_21_gram396_right_eq box27686_21_gram397_checked box27686_21_gram406_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
