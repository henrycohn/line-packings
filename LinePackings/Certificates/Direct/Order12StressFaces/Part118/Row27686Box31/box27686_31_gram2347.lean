module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2346_left.bind (run row27686Orientation.signs 8 0xa940a051a3415041403154a1a4714371))).map Grid.toRows)
private def box27686_31_gram2347_run0 : Option (Grid 12) := box27686_31_gram2347_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2347_run0_eq : (box27686_31_gram2346_left.bind (run row27686Orientation.signs 8 0xa940a051a3415041403154a1a4714371)) = box27686_31_gram2347_run0 := by decide +kernel

private theorem box27686_31_gram2347_run : box27686_31_gram2346_left.bind (run row27686Orientation.signs 8 0xa940a051a3415041403154a1a4714371) = box27686_31_gram2347_run0 :=
  box27686_31_gram2347_run0_eq

private def box27686_31_gram2347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2347_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
private def box27686_31_gram2347_left : Option (Grid 12) := box27686_31_gram2347_leftRows.map Grid.ofRows
private theorem box27686_31_gram2347_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2347_run0 0 0 3 7 (33953014083306) false = box27686_31_gram2347_left := by decide +kernel

private def box27686_31_gram2347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2347_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
private def box27686_31_gram2347_right : Option (Grid 12) := box27686_31_gram2347_rightRows.map Grid.ofRows
private theorem box27686_31_gram2347_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2347_run0 0 0 3 7 (33953014083306) true = box27686_31_gram2347_right := by decide +kernel

private def box27686_31_gram2348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2347_left.bind (run row27686Orientation.signs 6 0x974097419173914343717031))).map Grid.toRows)
private def box27686_31_gram2348_run0 : Option (Grid 12) := box27686_31_gram2348_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2348_run0_eq : (box27686_31_gram2347_left.bind (run row27686Orientation.signs 6 0x974097419173914343717031)) = box27686_31_gram2348_run0 := by decide +kernel

private theorem box27686_31_gram2348_run : box27686_31_gram2347_left.bind (run row27686Orientation.signs 6 0x974097419173914343717031) = box27686_31_gram2348_run0 :=
  box27686_31_gram2348_run0_eq

private def box27686_31_gram2348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2348_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram2348_left : Option (Grid 12) := box27686_31_gram2348_leftRows.map Grid.ofRows
private theorem box27686_31_gram2348_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2348_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2348_left := by decide +kernel

private def box27686_31_gram2348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2348_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram2348_right : Option (Grid 12) := box27686_31_gram2348_rightRows.map Grid.ofRows
private theorem box27686_31_gram2348_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2348_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2348_right := by decide +kernel

private def box27686_31_gram2349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2348_left.bind (run row27686Orientation.signs 11 0x987398a0a98380739871a94087a3a073a341a471a051))).map Grid.toRows)
private def box27686_31_gram2349_run0 : Option (Grid 12) := box27686_31_gram2349_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2349_run0_eq : (box27686_31_gram2348_left.bind (run row27686Orientation.signs 11 0x987398a0a98380739871a94087a3a073a341a471a051)) = box27686_31_gram2349_run0 := by decide +kernel

private theorem box27686_31_gram2349_run : box27686_31_gram2348_left.bind (run row27686Orientation.signs 11 0x987398a0a98380739871a94087a3a073a341a471a051) = box27686_31_gram2349_run0 :=
  box27686_31_gram2349_run0_eq

private def box27686_31_gram2349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2349_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2349_left : Option (Grid 12) := box27686_31_gram2349_leftRows.map Grid.ofRows
private theorem box27686_31_gram2349_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2349_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2349_left := by decide +kernel

private def box27686_31_gram2349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2349_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2349_right : Option (Grid 12) := box27686_31_gram2349_rightRows.map Grid.ofRows
private theorem box27686_31_gram2349_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2349_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2349_right := by decide +kernel

private def box27686_31_gram2350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2349_left.bind (run row27686Orientation.signs 14 0x817487a38741a341a49084938193a9839173a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram2350_run0 : Option (Grid 12) := box27686_31_gram2350_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2350_run0_eq : (box27686_31_gram2349_left.bind (run row27686Orientation.signs 14 0x817487a38741a341a49084938193a9839173a073a471a37143717031)) = box27686_31_gram2350_run0 := by decide +kernel

private theorem box27686_31_gram2350_run : box27686_31_gram2349_left.bind (run row27686Orientation.signs 14 0x817487a38741a341a49084938193a9839173a073a471a37143717031) = box27686_31_gram2350_run0 :=
  box27686_31_gram2350_run0_eq

def box27686_31_gram2350 : Tree 12 := .close 14 0x817487a38741a341a49084938193a9839173a073a471a37143717031
private theorem box27686_31_gram2350_checked : box27686_31_gram2350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2349_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2350_run (by decide +kernel)

private def box27686_31_gram2351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2349_right.bind (run row27686Orientation.signs 14 0x10a991a490a4a094917497a390a3a983a073a3414031a47143717031))).map Grid.toRows)
private def box27686_31_gram2351_run0 : Option (Grid 12) := box27686_31_gram2351_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2351_run0_eq : (box27686_31_gram2349_right.bind (run row27686Orientation.signs 14 0x10a991a490a4a094917497a390a3a983a073a3414031a47143717031)) = box27686_31_gram2351_run0 := by decide +kernel

private theorem box27686_31_gram2351_run : box27686_31_gram2349_right.bind (run row27686Orientation.signs 14 0x10a991a490a4a094917497a390a3a983a073a3414031a47143717031) = box27686_31_gram2351_run0 :=
  box27686_31_gram2351_run0_eq

def box27686_31_gram2351 : Tree 12 := .close 14 0x10a991a490a4a094917497a390a3a983a073a3414031a47143717031
private theorem box27686_31_gram2351_checked : box27686_31_gram2351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2349_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2351_run (by decide +kernel)

def box27686_31_gram2349 : Tree 12 := .split 11 0x987398a0a98380739871a94087a3a073a341a471a051 1 7 (-106546193237363) box27686_31_gram2350 box27686_31_gram2351
private theorem box27686_31_gram2349_checked : box27686_31_gram2349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2348_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2349_run box27686_31_gram2349_left_eq box27686_31_gram2349_right_eq box27686_31_gram2350_checked box27686_31_gram2351_checked

private def box27686_31_gram2352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2348_right.bind (run row27686Orientation.signs 10 0x849398408493807384a798a387a3a341a471a051))).map Grid.toRows)
private def box27686_31_gram2352_run0 : Option (Grid 12) := box27686_31_gram2352_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2352_run0_eq : (box27686_31_gram2348_right.bind (run row27686Orientation.signs 10 0x849398408493807384a798a387a3a341a471a051)) = box27686_31_gram2352_run0 := by decide +kernel

private theorem box27686_31_gram2352_run : box27686_31_gram2348_right.bind (run row27686Orientation.signs 10 0x849398408493807384a798a387a3a341a471a051) = box27686_31_gram2352_run0 :=
  box27686_31_gram2352_run0_eq

private def box27686_31_gram2352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2352_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2352_left : Option (Grid 12) := box27686_31_gram2352_leftRows.map Grid.ofRows
private theorem box27686_31_gram2352_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2352_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2352_left := by decide +kernel

private def box27686_31_gram2352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2352_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2352_right : Option (Grid 12) := box27686_31_gram2352_rightRows.map Grid.ofRows
private theorem box27686_31_gram2352_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2352_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2352_right := by decide +kernel

private def box27686_31_gram2353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2352_left.bind (run row27686Orientation.signs 26 0xa91091a490a4a094917497a390a3a493a983a073a341403198a0a940984084a787a38493a983a0738073a471a371437170319840))).map Grid.toRows)
private def box27686_31_gram2353_run0 : Option (Grid 12) := box27686_31_gram2353_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2353_run0_eq : (box27686_31_gram2352_left.bind (run row27686Orientation.signs 26 0xa91091a490a4a094917497a390a3a493a983a073a341403198a0a940984084a787a38493a983a0738073a471a371437170319840)) = box27686_31_gram2353_run0 := by decide +kernel

private theorem box27686_31_gram2353_run : box27686_31_gram2352_left.bind (run row27686Orientation.signs 26 0xa91091a490a4a094917497a390a3a493a983a073a341403198a0a940984084a787a38493a983a0738073a471a371437170319840) = box27686_31_gram2353_run0 :=
  box27686_31_gram2353_run0_eq

def box27686_31_gram2353 : Tree 12 := .close 26 0xa91091a490a4a094917497a390a3a493a983a073a341403198a0a940984084a787a38493a983a0738073a471a371437170319840
private theorem box27686_31_gram2353_checked : box27686_31_gram2353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2352_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2353_run (by decide +kernel)

private def box27686_31_gram2354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2352_right.bind (run row27686Orientation.signs 24 0xa9409740b39890a3a983978398738471a9409840974087a390a380a38493a983a3414031a940a07375a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2354_run0 : Option (Grid 12) := box27686_31_gram2354_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2354_run0_eq : (box27686_31_gram2352_right.bind (run row27686Orientation.signs 24 0xa9409740b39890a3a983978398738471a9409840974087a390a380a38493a983a3414031a940a07375a1a47143717031)) = box27686_31_gram2354_run0 := by decide +kernel

private theorem box27686_31_gram2354_run : box27686_31_gram2352_right.bind (run row27686Orientation.signs 24 0xa9409740b39890a3a983978398738471a9409840974087a390a380a38493a983a3414031a940a07375a1a47143717031) = box27686_31_gram2354_run0 :=
  box27686_31_gram2354_run0_eq

private def box27686_31_gram2354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2354_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2354_left : Option (Grid 12) := box27686_31_gram2354_leftRows.map Grid.ofRows
private theorem box27686_31_gram2354_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2354_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2354_left := by decide +kernel

private def box27686_31_gram2354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2354_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2354_right : Option (Grid 12) := box27686_31_gram2354_rightRows.map Grid.ofRows
private theorem box27686_31_gram2354_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2354_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2354_right := by decide +kernel

private def box27686_31_gram2355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2354_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b398b198b26587a3879381939873b5735273ba81b781a34132a032709740b398b198b794917498a397a387a38793b19381939873a07390739143537143717031))).map Grid.toRows)
private def box27686_31_gram2355_run0 : Option (Grid 12) := box27686_31_gram2355_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2355_run0_eq : (box27686_31_gram2354_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b398b198b26587a3879381939873b5735273ba81b781a34132a032709740b398b198b794917498a397a387a38793b19381939873a07390739143537143717031)) = box27686_31_gram2355_run0 := by decide +kernel

private def box27686_31_gram2355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2355_run0.bind (run row27686Orientation.signs 6 0x52b6b573b273b732b781b7a8))).map Grid.toRows)
private def box27686_31_gram2355_run32 : Option (Grid 12) := box27686_31_gram2355_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2355_run32_eq : (box27686_31_gram2355_run0.bind (run row27686Orientation.signs 6 0x52b6b573b273b732b781b7a8)) = box27686_31_gram2355_run32 := by decide +kernel

private theorem box27686_31_gram2355_run : box27686_31_gram2354_left.bind (run row27686Orientation.signs 38 0x52b6b573b273b732b781b7a8b398b198b26587a3879381939873b5735273ba81b781a34132a032709740b398b198b794917498a397a387a38793b19381939873a07390739143537143717031) = box27686_31_gram2355_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b573b273b732b781b7a8b398b198b26587a3879381939873b5735273ba81b781a34132a032709740b398b198b794917498a397a387a38793b19381939873a07390739143537143717031 box27686_31_gram2355_run0_eq (box27686_31_gram2355_run32_eq)

def box27686_31_gram2355 : Tree 12 := .close 38 0x52b6b573b273b732b781b7a8b398b198b26587a3879381939873b5735273ba81b781a34132a032709740b398b198b794917498a397a387a38793b19381939873a07390739143537143717031
private theorem box27686_31_gram2355_checked : box27686_31_gram2355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2354_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2355_run (by decide +kernel)

private def box27686_31_gram2356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2354_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b732b78132a0b7a8b398b198b265917498a397a387a38793a983b5735273ba81b7818741a34132a03270a9409740b398b198b794917498a38493b1938193978398739173a0739143537143717031))).map Grid.toRows)
private def box27686_31_gram2356_run0 : Option (Grid 12) := box27686_31_gram2356_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2356_run0_eq : (box27686_31_gram2354_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b732b78132a0b7a8b398b198b265917498a397a387a38793a983b5735273ba81b7818741a34132a03270a9409740b398b198b794917498a38493b1938193978398739173a0739143537143717031)) = box27686_31_gram2356_run0 := by decide +kernel

private def box27686_31_gram2356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2356_run0.bind (run row27686Orientation.signs 11 0x52b6b573b2735273b732b78132a0b7a8b398b198b265))).map Grid.toRows)
private def box27686_31_gram2356_run32 : Option (Grid 12) := box27686_31_gram2356_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2356_run32_eq : (box27686_31_gram2356_run0.bind (run row27686Orientation.signs 11 0x52b6b573b2735273b732b78132a0b7a8b398b198b265)) = box27686_31_gram2356_run32 := by decide +kernel

private theorem box27686_31_gram2356_run : box27686_31_gram2354_right.bind (run row27686Orientation.signs 43 0x52b6b573b2735273b732b78132a0b7a8b398b198b265917498a397a387a38793a983b5735273ba81b7818741a34132a03270a9409740b398b198b794917498a38493b1938193978398739173a0739143537143717031) = box27686_31_gram2356_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b573b2735273b732b78132a0b7a8b398b198b265917498a397a387a38793a983b5735273ba81b7818741a34132a03270a9409740b398b198b794917498a38493b1938193978398739173a0739143537143717031 box27686_31_gram2356_run0_eq (box27686_31_gram2356_run32_eq)

def box27686_31_gram2356 : Tree 12 := .close 43 0x52b6b573b2735273b732b78132a0b7a8b398b198b265917498a397a387a38793a983b5735273ba81b7818741a34132a03270a9409740b398b198b794917498a38493b1938193978398739173a0739143537143717031
private theorem box27686_31_gram2356_checked : box27686_31_gram2356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2354_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2356_run (by decide +kernel)

def box27686_31_gram2354 : Tree 12 := .split 24 0xa9409740b39890a3a983978398738471a9409840974087a390a380a38493a983a3414031a940a07375a1a47143717031 3 7 (28094819297768) box27686_31_gram2355 box27686_31_gram2356
private theorem box27686_31_gram2354_checked : box27686_31_gram2354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2352_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2354_run box27686_31_gram2354_left_eq box27686_31_gram2354_right_eq box27686_31_gram2355_checked box27686_31_gram2356_checked

def box27686_31_gram2352 : Tree 12 := .split 10 0x849398408493807384a798a387a3a341a471a051 1 7 (-106546193237363) box27686_31_gram2353 box27686_31_gram2354
private theorem box27686_31_gram2352_checked : box27686_31_gram2352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2348_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2352_run box27686_31_gram2352_left_eq box27686_31_gram2352_right_eq box27686_31_gram2353_checked box27686_31_gram2354_checked

def box27686_31_gram2348 : Tree 12 := .split 6 0x974097419173914343717031 1 10 (131267027983804) box27686_31_gram2349 box27686_31_gram2352
private theorem box27686_31_gram2348_checked : box27686_31_gram2348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2347_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2348_run box27686_31_gram2348_left_eq box27686_31_gram2348_right_eq box27686_31_gram2349_checked box27686_31_gram2352_checked

private def box27686_31_gram2357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2347_right.bind (run row27686Orientation.signs 5 0x9740403197a343717031))).map Grid.toRows)
private def box27686_31_gram2357_run0 : Option (Grid 12) := box27686_31_gram2357_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2357_run0_eq : (box27686_31_gram2347_right.bind (run row27686Orientation.signs 5 0x9740403197a343717031)) = box27686_31_gram2357_run0 := by decide +kernel

private theorem box27686_31_gram2357_run : box27686_31_gram2347_right.bind (run row27686Orientation.signs 5 0x9740403197a343717031) = box27686_31_gram2357_run0 :=
  box27686_31_gram2357_run0_eq

private def box27686_31_gram2357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2357_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram2357_left : Option (Grid 12) := box27686_31_gram2357_leftRows.map Grid.ofRows
private theorem box27686_31_gram2357_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2357_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2357_left := by decide +kernel

private def box27686_31_gram2357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2357_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram2357_right : Option (Grid 12) := box27686_31_gram2357_rightRows.map Grid.ofRows
private theorem box27686_31_gram2357_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2357_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2357_right := by decide +kernel

private def box27686_31_gram2358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2357_left.bind (run row27686Orientation.signs 32 0x81a787938193719397839873917387a197318190917497839873807387a190318193917391749783987387a18193917391749783987398408073847184a084a787a380a3a073a341a471a051))).map Grid.toRows)
private def box27686_31_gram2358_run0 : Option (Grid 12) := box27686_31_gram2358_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2358_run0_eq : (box27686_31_gram2357_left.bind (run row27686Orientation.signs 32 0x81a787938193719397839873917387a197318190917497839873807387a190318193917391749783987387a18193917391749783987398408073847184a084a787a380a3a073a341a471a051)) = box27686_31_gram2358_run0 := by decide +kernel

private def box27686_31_gram2358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2358_run0.bind (run row27686Orientation.signs 6 0x81a787938193719397839873))).map Grid.toRows)
private def box27686_31_gram2358_run32 : Option (Grid 12) := box27686_31_gram2358_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2358_run32_eq : (box27686_31_gram2358_run0.bind (run row27686Orientation.signs 6 0x81a787938193719397839873)) = box27686_31_gram2358_run32 := by decide +kernel

private theorem box27686_31_gram2358_run : box27686_31_gram2357_left.bind (run row27686Orientation.signs 38 0x81a787938193719397839873917387a197318190917497839873807387a190318193917391749783987387a18193917391749783987398408073847184a084a787a380a3a073a341a471a051) = box27686_31_gram2358_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81a787938193719397839873917387a197318190917497839873807387a190318193917391749783987387a18193917391749783987398408073847184a084a787a380a3a073a341a471a051 box27686_31_gram2358_run0_eq (box27686_31_gram2358_run32_eq)

def box27686_31_gram2358 : Tree 12 := .close 38 0x81a787938193719397839873917387a197318190917497839873807387a190318193917391749783987387a18193917391749783987398408073847184a084a787a380a3a073a341a471a051
private theorem box27686_31_gram2358_checked : box27686_31_gram2358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2357_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2358_run (by decide +kernel)

private def box27686_31_gram2359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2357_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_31_gram2359_run0 : Option (Grid 12) := box27686_31_gram2359_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2359_run0_eq : (box27686_31_gram2357_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051)) = box27686_31_gram2359_run0 := by decide +kernel

private theorem box27686_31_gram2359_run : box27686_31_gram2357_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051) = box27686_31_gram2359_run0 :=
  box27686_31_gram2359_run0_eq

private def box27686_31_gram2359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2359_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2359_left : Option (Grid 12) := box27686_31_gram2359_leftRows.map Grid.ofRows
private theorem box27686_31_gram2359_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2359_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2359_left := by decide +kernel

private def box27686_31_gram2359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2359_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2359_right : Option (Grid 12) := box27686_31_gram2359_rightRows.map Grid.ofRows
private theorem box27686_31_gram2359_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2359_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2359_right := by decide +kernel

private def box27686_31_gram2360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2359_left.bind (run row27686Orientation.signs 20 0x941040a991a490a4917497a390a3a493a983a34198a0a940984084a78493a0738073a47143717031))).map Grid.toRows)
private def box27686_31_gram2360_run0 : Option (Grid 12) := box27686_31_gram2360_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2360_run0_eq : (box27686_31_gram2359_left.bind (run row27686Orientation.signs 20 0x941040a991a490a4917497a390a3a493a983a34198a0a940984084a78493a0738073a47143717031)) = box27686_31_gram2360_run0 := by decide +kernel

private theorem box27686_31_gram2360_run : box27686_31_gram2359_left.bind (run row27686Orientation.signs 20 0x941040a991a490a4917497a390a3a493a983a34198a0a940984084a78493a0738073a47143717031) = box27686_31_gram2360_run0 :=
  box27686_31_gram2360_run0_eq

def box27686_31_gram2360 : Tree 12 := .close 20 0x941040a991a490a4917497a390a3a493a983a34198a0a940984084a78493a0738073a47143717031
private theorem box27686_31_gram2360_checked : box27686_31_gram2360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2359_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2360_run (by decide +kernel)

private def box27686_31_gram2361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2359_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b7a8b39898a3ba81b7818741a940b19898a390a38193b1839173a9409740b39884a7917498a397a390a387938493a9839873a9409840974087a390a38493a983a073a34140313270a940984084a7a073807375a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2361_run0 : Option (Grid 12) := box27686_31_gram2361_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2361_run0_eq : (box27686_31_gram2359_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b7a8b39898a3ba81b7818741a940b19898a390a38193b1839173a9409740b39884a7917498a397a390a387938493a9839873a9409840974087a390a38493a983a073a34140313270a940984084a7a073807375a1a47143717031)) = box27686_31_gram2361_run0 := by decide +kernel

private def box27686_31_gram2361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2361_run0.bind (run row27686Orientation.signs 16 0x52b6b573b273b7a8b39898a3ba81b7818741a940b19898a390a38193b1839173))).map Grid.toRows)
private def box27686_31_gram2361_run32 : Option (Grid 12) := box27686_31_gram2361_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2361_run32_eq : (box27686_31_gram2361_run0.bind (run row27686Orientation.signs 16 0x52b6b573b273b7a8b39898a3ba81b7818741a940b19898a390a38193b1839173)) = box27686_31_gram2361_run32 := by decide +kernel

private theorem box27686_31_gram2361_run : box27686_31_gram2359_right.bind (run row27686Orientation.signs 48 0x52b6b573b273b7a8b39898a3ba81b7818741a940b19898a390a38193b1839173a9409740b39884a7917498a397a390a387938493a9839873a9409840974087a390a38493a983a073a34140313270a940984084a7a073807375a1a47143717031) = box27686_31_gram2361_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b573b273b7a8b39898a3ba81b7818741a940b19898a390a38193b1839173a9409740b39884a7917498a397a390a387938493a9839873a9409840974087a390a38493a983a073a34140313270a940984084a7a073807375a1a47143717031 box27686_31_gram2361_run0_eq (box27686_31_gram2361_run32_eq)

private def box27686_31_gram2361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2361_run32 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2361_left : Option (Grid 12) := box27686_31_gram2361_leftRows.map Grid.ofRows
private theorem box27686_31_gram2361_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2361_run32 0 0 3 7 (39811208868844) false = box27686_31_gram2361_left := by decide +kernel

private def box27686_31_gram2361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2361_run32 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2361_right : Option (Grid 12) := box27686_31_gram2361_rightRows.map Grid.ofRows
private theorem box27686_31_gram2361_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2361_run32 0 0 3 7 (39811208868844) true = box27686_31_gram2361_right := by decide +kernel

private def box27686_31_gram2362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2361_left.bind (run row27686Orientation.signs 11 0x52b6b573b273b73232a03270b2655273537170313270))).map Grid.toRows)
private def box27686_31_gram2362_run0 : Option (Grid 12) := box27686_31_gram2362_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2362_run0_eq : (box27686_31_gram2361_left.bind (run row27686Orientation.signs 11 0x52b6b573b273b73232a03270b2655273537170313270)) = box27686_31_gram2362_run0 := by decide +kernel

private theorem box27686_31_gram2362_run : box27686_31_gram2361_left.bind (run row27686Orientation.signs 11 0x52b6b573b273b73232a03270b2655273537170313270) = box27686_31_gram2362_run0 :=
  box27686_31_gram2362_run0_eq

def box27686_31_gram2362 : Tree 12 := .close 11 0x52b6b573b273b73232a03270b2655273537170313270
private theorem box27686_31_gram2362_checked : box27686_31_gram2362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2361_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2362_run (by decide +kernel)

private def box27686_31_gram2363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2361_right.bind (run row27686Orientation.signs 17 0x52b6b573b2735273b732b7813270b7a8b26587a38793b57352735371327170313270))).map Grid.toRows)
private def box27686_31_gram2363_run0 : Option (Grid 12) := box27686_31_gram2363_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2363_run0_eq : (box27686_31_gram2361_right.bind (run row27686Orientation.signs 17 0x52b6b573b2735273b732b7813270b7a8b26587a38793b57352735371327170313270)) = box27686_31_gram2363_run0 := by decide +kernel

private theorem box27686_31_gram2363_run : box27686_31_gram2361_right.bind (run row27686Orientation.signs 17 0x52b6b573b2735273b732b7813270b7a8b26587a38793b57352735371327170313270) = box27686_31_gram2363_run0 :=
  box27686_31_gram2363_run0_eq

def box27686_31_gram2363 : Tree 12 := .close 17 0x52b6b573b2735273b732b7813270b7a8b26587a38793b57352735371327170313270
private theorem box27686_31_gram2363_checked : box27686_31_gram2363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2361_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2363_run (by decide +kernel)

def box27686_31_gram2361 : Tree 12 := .split 48 0x52b6b573b273b7a8b39898a3ba81b7818741a940b19898a390a38193b1839173a9409740b39884a7917498a397a390a387938493a9839873a9409840974087a390a38493a983a073a34140313270a940984084a7a073807375a1a47143717031 3 7 (39811208868844) box27686_31_gram2362 box27686_31_gram2363
private theorem box27686_31_gram2361_checked : box27686_31_gram2361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2359_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2361_run box27686_31_gram2361_left_eq box27686_31_gram2361_right_eq box27686_31_gram2362_checked box27686_31_gram2363_checked

def box27686_31_gram2359 : Tree 12 := .split 6 0x98a387a3a341a940a471a051 1 7 (-106546193237363) box27686_31_gram2360 box27686_31_gram2361
private theorem box27686_31_gram2359_checked : box27686_31_gram2359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2357_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2359_run box27686_31_gram2359_left_eq box27686_31_gram2359_right_eq box27686_31_gram2360_checked box27686_31_gram2361_checked

def box27686_31_gram2357 : Tree 12 := .split 5 0x9740403197a343717031 1 10 (131267027983804) box27686_31_gram2358 box27686_31_gram2359
private theorem box27686_31_gram2357_checked : box27686_31_gram2357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2347_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2357_run box27686_31_gram2357_left_eq box27686_31_gram2357_right_eq box27686_31_gram2358_checked box27686_31_gram2359_checked

def box27686_31_gram2347 : Tree 12 := .split 8 0xa940a051a3415041403154a1a4714371 3 7 (33953014083306) box27686_31_gram2348 box27686_31_gram2357
theorem box27686_31_gram2347_checked : box27686_31_gram2347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2346_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2347_run box27686_31_gram2347_left_eq box27686_31_gram2347_right_eq box27686_31_gram2348_checked box27686_31_gram2357_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
