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
private def box27686_30_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2327_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_30_gram2328_run0 : Option (Grid 12) := box27686_30_gram2328_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2328_run0_eq : (box27686_30_gram2327_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram2328_run0 := by decide +kernel

private theorem box27686_30_gram2328_run : box27686_30_gram2327_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram2328_run0 :=
  box27686_30_gram2328_run0_eq

private def box27686_30_gram2328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2328_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
private def box27686_30_gram2328_left : Option (Grid 12) := box27686_30_gram2328_leftRows.map Grid.ofRows
private theorem box27686_30_gram2328_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2328_run0 0 0 3 7 (57003352704467) false = box27686_30_gram2328_left := by decide +kernel

private def box27686_30_gram2328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2328_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
private def box27686_30_gram2328_right : Option (Grid 12) := box27686_30_gram2328_rightRows.map Grid.ofRows
private theorem box27686_30_gram2328_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2328_run0 0 0 3 7 (57003352704467) true = box27686_30_gram2328_right := by decide +kernel

private def box27686_30_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2328_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_30_gram2329_run0 : Option (Grid 12) := box27686_30_gram2329_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2329_run0_eq : (box27686_30_gram2328_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_30_gram2329_run0 := by decide +kernel

private theorem box27686_30_gram2329_run : box27686_30_gram2328_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_30_gram2329_run0 :=
  box27686_30_gram2329_run0_eq

private def box27686_30_gram2329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2329_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2329_left : Option (Grid 12) := box27686_30_gram2329_leftRows.map Grid.ofRows
private theorem box27686_30_gram2329_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2329_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2329_left := by decide +kernel

private def box27686_30_gram2329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2329_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2329_right : Option (Grid 12) := box27686_30_gram2329_rightRows.map Grid.ofRows
private theorem box27686_30_gram2329_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2329_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2329_right := by decide +kernel

private def box27686_30_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2329_left.bind (run row27686Orientation.signs 11 0x984084a09173807384a787a38493a073a341a471a051))).map Grid.toRows)
private def box27686_30_gram2330_run0 : Option (Grid 12) := box27686_30_gram2330_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2330_run0_eq : (box27686_30_gram2329_left.bind (run row27686Orientation.signs 11 0x984084a09173807384a787a38493a073a341a471a051)) = box27686_30_gram2330_run0 := by decide +kernel

private theorem box27686_30_gram2330_run : box27686_30_gram2329_left.bind (run row27686Orientation.signs 11 0x984084a09173807384a787a38493a073a341a471a051) = box27686_30_gram2330_run0 :=
  box27686_30_gram2330_run0_eq

private def box27686_30_gram2330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2330_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2330_left : Option (Grid 12) := box27686_30_gram2330_leftRows.map Grid.ofRows
private theorem box27686_30_gram2330_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2330_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2330_left := by decide +kernel

private def box27686_30_gram2330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2330_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2330_right : Option (Grid 12) := box27686_30_gram2330_rightRows.map Grid.ofRows
private theorem box27686_30_gram2330_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2330_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2330_right := by decide +kernel

private def box27686_30_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2330_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a94098408493a983a4714371))).map Grid.toRows)
private def box27686_30_gram2331_run0 : Option (Grid 12) := box27686_30_gram2331_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2331_run0_eq : (box27686_30_gram2330_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a94098408493a983a4714371)) = box27686_30_gram2331_run0 := by decide +kernel

private theorem box27686_30_gram2331_run : box27686_30_gram2330_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a94098408493a983a4714371) = box27686_30_gram2331_run0 :=
  box27686_30_gram2331_run0_eq

def box27686_30_gram2331 : Tree 12 := .close 10 0xa09490a3a983a341a94098408493a983a4714371
private theorem box27686_30_gram2331_checked : box27686_30_gram2331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2330_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2331_run (by decide +kernel)

private def box27686_30_gram2332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2330_right.bind (run row27686Orientation.signs 12 0xa194917497a3a493a983a341a94098408493a983a4714371))).map Grid.toRows)
private def box27686_30_gram2332_run0 : Option (Grid 12) := box27686_30_gram2332_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2332_run0_eq : (box27686_30_gram2330_right.bind (run row27686Orientation.signs 12 0xa194917497a3a493a983a341a94098408493a983a4714371)) = box27686_30_gram2332_run0 := by decide +kernel

private theorem box27686_30_gram2332_run : box27686_30_gram2330_right.bind (run row27686Orientation.signs 12 0xa194917497a3a493a983a341a94098408493a983a4714371) = box27686_30_gram2332_run0 :=
  box27686_30_gram2332_run0_eq

def box27686_30_gram2332 : Tree 12 := .close 12 0xa194917497a3a493a983a341a94098408493a983a4714371
private theorem box27686_30_gram2332_checked : box27686_30_gram2332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2330_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2332_run (by decide +kernel)

def box27686_30_gram2330 : Tree 12 := .split 11 0x984084a09173807384a787a38493a073a341a471a051 1 7 (-106544671236398) box27686_30_gram2331 box27686_30_gram2332
private theorem box27686_30_gram2330_checked : box27686_30_gram2330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2329_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2330_run box27686_30_gram2330_left_eq box27686_30_gram2330_right_eq box27686_30_gram2331_checked box27686_30_gram2332_checked

private def box27686_30_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2329_right.bind (run row27686Orientation.signs 11 0x984084a7807387a384934351a34175a154a1a471a051))).map Grid.toRows)
private def box27686_30_gram2333_run0 : Option (Grid 12) := box27686_30_gram2333_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2333_run0_eq : (box27686_30_gram2329_right.bind (run row27686Orientation.signs 11 0x984084a7807387a384934351a34175a154a1a471a051)) = box27686_30_gram2333_run0 := by decide +kernel

private theorem box27686_30_gram2333_run : box27686_30_gram2329_right.bind (run row27686Orientation.signs 11 0x984084a7807387a384934351a34175a154a1a471a051) = box27686_30_gram2333_run0 :=
  box27686_30_gram2333_run0_eq

private def box27686_30_gram2333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2333_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2333_left : Option (Grid 12) := box27686_30_gram2333_leftRows.map Grid.ofRows
private theorem box27686_30_gram2333_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2333_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2333_left := by decide +kernel

private def box27686_30_gram2333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2333_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2333_right : Option (Grid 12) := box27686_30_gram2333_rightRows.map Grid.ofRows
private theorem box27686_30_gram2333_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2333_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2333_right := by decide +kernel

private def box27686_30_gram2334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2333_left.bind (run row27686Orientation.signs 25 0xa983a341a940a34043a940a990a490a3a983a073a34198a0a940984084a7a3758493a073807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_30_gram2334_run0 : Option (Grid 12) := box27686_30_gram2334_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2334_run0_eq : (box27686_30_gram2333_left.bind (run row27686Orientation.signs 25 0xa983a341a940a34043a940a990a490a3a983a073a34198a0a940984084a7a3758493a073807375a1a4715371437175317031)) = box27686_30_gram2334_run0 := by decide +kernel

private theorem box27686_30_gram2334_run : box27686_30_gram2333_left.bind (run row27686Orientation.signs 25 0xa983a341a940a34043a940a990a490a3a983a073a34198a0a940984084a7a3758493a073807375a1a4715371437175317031) = box27686_30_gram2334_run0 :=
  box27686_30_gram2334_run0_eq

def box27686_30_gram2334 : Tree 12 := .close 25 0xa983a341a940a34043a940a990a490a3a983a073a34198a0a940984084a7a3758493a073807375a1a4715371437175317031
private theorem box27686_30_gram2334_checked : box27686_30_gram2334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2333_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2334_run (by decide +kernel)

private def box27686_30_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2333_right.bind (run row27686Orientation.signs 32 0x917498a397a387a3a983ba81a341a490b398b198917498a397a390a3a983a341a490a94090a3a983b1839173a341a490a940b39898a390a387938193a983978398739173a9409840974084a797a387a3a073a34150314031a940a073914375a1a471537143717031))).map Grid.toRows)
private def box27686_30_gram2335_run0 : Option (Grid 12) := box27686_30_gram2335_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2335_run0_eq : (box27686_30_gram2333_right.bind (run row27686Orientation.signs 32 0x917498a397a387a3a983ba81a341a490b398b198917498a397a390a3a983a341a490a94090a3a983b1839173a341a490a940b39898a390a387938193a983978398739173a9409840974084a797a387a3a073a34150314031a940a073914375a1a471537143717031)) = box27686_30_gram2335_run0 := by decide +kernel

private def box27686_30_gram2335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2335_run0.bind (run row27686Orientation.signs 20 0x917498a397a387a3a983ba81a341a490b398b198917498a397a390a3a983a341a490a94090a3a983))).map Grid.toRows)
private def box27686_30_gram2335_run32 : Option (Grid 12) := box27686_30_gram2335_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2335_run32_eq : (box27686_30_gram2335_run0.bind (run row27686Orientation.signs 20 0x917498a397a387a3a983ba81a341a490b398b198917498a397a390a3a983a341a490a94090a3a983)) = box27686_30_gram2335_run32 := by decide +kernel

private theorem box27686_30_gram2335_run : box27686_30_gram2333_right.bind (run row27686Orientation.signs 52 0x917498a397a387a3a983ba81a341a490b398b198917498a397a390a3a983a341a490a94090a3a983b1839173a341a490a940b39898a390a387938193a983978398739173a9409840974084a797a387a3a073a34150314031a940a073914375a1a471537143717031) = box27686_30_gram2335_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x917498a397a387a3a983ba81a341a490b398b198917498a397a390a3a983a341a490a94090a3a983b1839173a341a490a940b39898a390a387938193a983978398739173a9409840974084a797a387a3a073a34150314031a940a073914375a1a471537143717031 box27686_30_gram2335_run0_eq (box27686_30_gram2335_run32_eq)

private def box27686_30_gram2335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2335_run32 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2335_left : Option (Grid 12) := box27686_30_gram2335_leftRows.map Grid.ofRows
private theorem box27686_30_gram2335_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2335_run32 0 0 3 7 (51137553204794) false = box27686_30_gram2335_left := by decide +kernel

private def box27686_30_gram2335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2335_run32 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2335_right : Option (Grid 12) := box27686_30_gram2335_rightRows.map Grid.ofRows
private theorem box27686_30_gram2335_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2335_run32 0 0 3 7 (51137553204794) true = box27686_30_gram2335_right := by decide +kernel

private def box27686_30_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2335_left.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b781b7a8b398b198b265917498a397a387a387938193b5735273ba81b781a34132709740b7a8b198917497a38793537143717031))).map Grid.toRows)
private def box27686_30_gram2336_run0 : Option (Grid 12) := box27686_30_gram2336_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2336_run0_eq : (box27686_30_gram2335_left.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b781b7a8b398b198b265917498a397a387a387938193b5735273ba81b781a34132709740b7a8b198917497a38793537143717031)) = box27686_30_gram2336_run0 := by decide +kernel

private theorem box27686_30_gram2336_run : box27686_30_gram2335_left.bind (run row27686Orientation.signs 30 0x52b6b573b273b732b781b7a8b398b198b265917498a397a387a387938193b5735273ba81b781a34132709740b7a8b198917497a38793537143717031) = box27686_30_gram2336_run0 :=
  box27686_30_gram2336_run0_eq

def box27686_30_gram2336 : Tree 12 := .close 30 0x52b6b573b273b732b781b7a8b398b198b265917498a397a387a387938193b5735273ba81b781a34132709740b7a8b198917497a38793537143717031
private theorem box27686_30_gram2336_checked : box27686_30_gram2336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2335_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2336_run (by decide +kernel)

private def box27686_30_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2335_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b28182a02130b7a8b398b198b175b265b184917498a381939783b573a273827352739173b781874184a03270a940b7a8b198917487a38493819397839173a0738073537143713271705175317031))).map Grid.toRows)
private def box27686_30_gram2337_run0 : Option (Grid 12) := box27686_30_gram2337_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2337_run0_eq : (box27686_30_gram2335_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b28182a02130b7a8b398b198b175b265b184917498a381939783b573a273827352739173b781874184a03270a940b7a8b198917487a38493819397839173a0738073537143713271705175317031)) = box27686_30_gram2337_run0 := by decide +kernel

private def box27686_30_gram2337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2337_run0.bind (run row27686Orientation.signs 10 0x52b6b573b732b28182a02130b7a8b398b198b175))).map Grid.toRows)
private def box27686_30_gram2337_run32 : Option (Grid 12) := box27686_30_gram2337_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2337_run32_eq : (box27686_30_gram2337_run0.bind (run row27686Orientation.signs 10 0x52b6b573b732b28182a02130b7a8b398b198b175)) = box27686_30_gram2337_run32 := by decide +kernel

private theorem box27686_30_gram2337_run : box27686_30_gram2335_right.bind (run row27686Orientation.signs 42 0x52b6b573b732b28182a02130b7a8b398b198b175b265b184917498a381939783b573a273827352739173b781874184a03270a940b7a8b198917487a38493819397839173a0738073537143713271705175317031) = box27686_30_gram2337_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b573b732b28182a02130b7a8b398b198b175b265b184917498a381939783b573a273827352739173b781874184a03270a940b7a8b198917487a38493819397839173a0738073537143713271705175317031 box27686_30_gram2337_run0_eq (box27686_30_gram2337_run32_eq)

def box27686_30_gram2337 : Tree 12 := .close 42 0x52b6b573b732b28182a02130b7a8b398b198b175b265b184917498a381939783b573a273827352739173b781874184a03270a940b7a8b198917487a38493819397839173a0738073537143713271705175317031
private theorem box27686_30_gram2337_checked : box27686_30_gram2337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2335_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2337_run (by decide +kernel)

def box27686_30_gram2335 : Tree 12 := .split 52 0x917498a397a387a3a983ba81a341a490b398b198917498a397a390a3a983a341a490a94090a3a983b1839173a341a490a940b39898a390a387938193a983978398739173a9409840974084a797a387a3a073a34150314031a940a073914375a1a471537143717031 3 7 (51137553204794) box27686_30_gram2336 box27686_30_gram2337
private theorem box27686_30_gram2335_checked : box27686_30_gram2335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2333_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2335_run box27686_30_gram2335_left_eq box27686_30_gram2335_right_eq box27686_30_gram2336_checked box27686_30_gram2337_checked

def box27686_30_gram2333 : Tree 12 := .split 11 0x984084a7807387a384934351a34175a154a1a471a051 1 7 (-106544671236398) box27686_30_gram2334 box27686_30_gram2335
private theorem box27686_30_gram2333_checked : box27686_30_gram2333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2329_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2333_run box27686_30_gram2333_left_eq box27686_30_gram2333_right_eq box27686_30_gram2334_checked box27686_30_gram2335_checked

def box27686_30_gram2329 : Tree 12 := .split 4 0x4031507343717031 1 10 (130922616308685) box27686_30_gram2330 box27686_30_gram2333
private theorem box27686_30_gram2329_checked : box27686_30_gram2329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2328_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2329_run box27686_30_gram2329_left_eq box27686_30_gram2329_right_eq box27686_30_gram2330_checked box27686_30_gram2333_checked

private def box27686_30_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2328_right.bind (run row27686Orientation.signs 9 0x213032102130917350734371327175317031))).map Grid.toRows)
private def box27686_30_gram2338_run0 : Option (Grid 12) := box27686_30_gram2338_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2338_run0_eq : (box27686_30_gram2328_right.bind (run row27686Orientation.signs 9 0x213032102130917350734371327175317031)) = box27686_30_gram2338_run0 := by decide +kernel

private theorem box27686_30_gram2338_run : box27686_30_gram2328_right.bind (run row27686Orientation.signs 9 0x213032102130917350734371327175317031) = box27686_30_gram2338_run0 :=
  box27686_30_gram2338_run0_eq

private def box27686_30_gram2338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2338_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2338_left : Option (Grid 12) := box27686_30_gram2338_leftRows.map Grid.ofRows
private theorem box27686_30_gram2338_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2338_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2338_left := by decide +kernel

private def box27686_30_gram2338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2338_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2338_right : Option (Grid 12) := box27686_30_gram2338_rightRows.map Grid.ofRows
private theorem box27686_30_gram2338_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2338_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2338_right := by decide +kernel

private def box27686_30_gram2339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2338_left.bind (run row27686Orientation.signs 25 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a3a073a341403184a787a34351a34154a1a471a051))).map Grid.toRows)
private def box27686_30_gram2339_run0 : Option (Grid 12) := box27686_30_gram2339_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2339_run0_eq : (box27686_30_gram2338_left.bind (run row27686Orientation.signs 25 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a3a073a341403184a787a34351a34154a1a471a051)) = box27686_30_gram2339_run0 := by decide +kernel

private theorem box27686_30_gram2339_run : box27686_30_gram2338_left.bind (run row27686Orientation.signs 25 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a3a073a341403184a787a34351a34154a1a471a051) = box27686_30_gram2339_run0 :=
  box27686_30_gram2339_run0_eq

private def box27686_30_gram2339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2339_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2339_left : Option (Grid 12) := box27686_30_gram2339_leftRows.map Grid.ofRows
private theorem box27686_30_gram2339_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2339_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2339_left := by decide +kernel

private def box27686_30_gram2339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2339_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2339_right : Option (Grid 12) := box27686_30_gram2339_rightRows.map Grid.ofRows
private theorem box27686_30_gram2339_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2339_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2339_right := by decide +kernel

private def box27686_30_gram2340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2339_left.bind (run row27686Orientation.signs 8 0x40a884938073a4714371703187a09840))).map Grid.toRows)
private def box27686_30_gram2340_run0 : Option (Grid 12) := box27686_30_gram2340_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2340_run0_eq : (box27686_30_gram2339_left.bind (run row27686Orientation.signs 8 0x40a884938073a4714371703187a09840)) = box27686_30_gram2340_run0 := by decide +kernel

private theorem box27686_30_gram2340_run : box27686_30_gram2339_left.bind (run row27686Orientation.signs 8 0x40a884938073a4714371703187a09840) = box27686_30_gram2340_run0 :=
  box27686_30_gram2340_run0_eq

def box27686_30_gram2340 : Tree 12 := .close 8 0x40a884938073a4714371703187a09840
private theorem box27686_30_gram2340_checked : box27686_30_gram2340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2339_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2340_run (by decide +kernel)

private def box27686_30_gram2341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2339_right.bind (run row27686Orientation.signs 21 0xa174a490a98090a880a4a084807387a1403184a0a940a0848493819380739143a4714371703187a09840))).map Grid.toRows)
private def box27686_30_gram2341_run0 : Option (Grid 12) := box27686_30_gram2341_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2341_run0_eq : (box27686_30_gram2339_right.bind (run row27686Orientation.signs 21 0xa174a490a98090a880a4a084807387a1403184a0a940a0848493819380739143a4714371703187a09840)) = box27686_30_gram2341_run0 := by decide +kernel

private theorem box27686_30_gram2341_run : box27686_30_gram2339_right.bind (run row27686Orientation.signs 21 0xa174a490a98090a880a4a084807387a1403184a0a940a0848493819380739143a4714371703187a09840) = box27686_30_gram2341_run0 :=
  box27686_30_gram2341_run0_eq

def box27686_30_gram2341 : Tree 12 := .close 21 0xa174a490a98090a880a4a084807387a1403184a0a940a0848493819380739143a4714371703187a09840
private theorem box27686_30_gram2341_checked : box27686_30_gram2341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2339_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2341_run (by decide +kernel)

def box27686_30_gram2339 : Tree 12 := .split 25 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a3a073a341403184a787a34351a34154a1a471a051 1 7 (-106544671236398) box27686_30_gram2340 box27686_30_gram2341
private theorem box27686_30_gram2339_checked : box27686_30_gram2339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2338_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2339_run box27686_30_gram2339_left_eq box27686_30_gram2339_right_eq box27686_30_gram2340_checked box27686_30_gram2341_checked

private def box27686_30_gram2342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2338_right.bind (run row27686Orientation.signs 4 0x632075a1a0516021))).map Grid.toRows)
private def box27686_30_gram2342_run0 : Option (Grid 12) := box27686_30_gram2342_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2342_run0_eq : (box27686_30_gram2338_right.bind (run row27686Orientation.signs 4 0x632075a1a0516021)) = box27686_30_gram2342_run0 := by decide +kernel

private theorem box27686_30_gram2342_run : box27686_30_gram2338_right.bind (run row27686Orientation.signs 4 0x632075a1a0516021) = box27686_30_gram2342_run0 :=
  box27686_30_gram2342_run0_eq

private def box27686_30_gram2342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2342_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2342_left : Option (Grid 12) := box27686_30_gram2342_leftRows.map Grid.ofRows
private theorem box27686_30_gram2342_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2342_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2342_left := by decide +kernel

private def box27686_30_gram2342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2342_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2342_right : Option (Grid 12) := box27686_30_gram2342_rightRows.map Grid.ofRows
private theorem box27686_30_gram2342_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2342_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2342_right := by decide +kernel

private def box27686_30_gram2343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2342_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_30_gram2343_run0 : Option (Grid 12) := box27686_30_gram2343_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2343_run0_eq : (box27686_30_gram2342_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_30_gram2343_run0 := by decide +kernel

private theorem box27686_30_gram2343_run : box27686_30_gram2342_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_30_gram2343_run0 :=
  box27686_30_gram2343_run0_eq

def box27686_30_gram2343 : Tree 12 := .close 2 0xa7517531
private theorem box27686_30_gram2343_checked : box27686_30_gram2343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2342_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2343_run (by decide +kernel)

private def box27686_30_gram2344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2342_right.bind (run row27686Orientation.signs 32 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0a940954086b961a598a396a390a39873a273a07380736352957182718741a3414031a62187a0a9409740213090a384938193a983a2735273a0738073914361524351a3415031403198a03270a9409840213084a7a37587a380a35273a0735471537143517051a34140313270a675a37575a154a1a47163715371437170517031))).map Grid.toRows)
private def box27686_30_gram2344_run0 : Option (Grid 12) := box27686_30_gram2344_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2344_run0_eq : (box27686_30_gram2342_right.bind (run row27686Orientation.signs 32 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0a940954086b961a598a396a390a39873a273a07380736352957182718741a3414031a62187a0a9409740213090a384938193a983a2735273a0738073914361524351a3415031403198a03270a9409840213084a7a37587a380a35273a0735471537143517051a34140313270a675a37575a154a1a47163715371437170517031)) = box27686_30_gram2344_run0 := by decide +kernel

private def box27686_30_gram2344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2344_run0.bind (run row27686Orientation.signs 32 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0a940954086b961a598a396a390a39873a273a07380736352957182718741a3414031a62187a0a9409740213090a384938193a983a2735273a073807391436152))).map Grid.toRows)
private def box27686_30_gram2344_run32 : Option (Grid 12) := box27686_30_gram2344_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2344_run32_eq : (box27686_30_gram2344_run0.bind (run row27686Orientation.signs 32 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0a940954086b961a598a396a390a39873a273a07380736352957182718741a3414031a62187a0a9409740213090a384938193a983a2735273a073807391436152)) = box27686_30_gram2344_run32 := by decide +kernel

private def box27686_30_gram2344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2344_run32.bind (run row27686Orientation.signs 18 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0))).map Grid.toRows)
private def box27686_30_gram2344_run64 : Option (Grid 12) := box27686_30_gram2344_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2344_run64_eq : (box27686_30_gram2344_run32.bind (run row27686Orientation.signs 18 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0)) = box27686_30_gram2344_run64 := by decide +kernel

private theorem box27686_30_gram2344_run : box27686_30_gram2342_right.bind (run row27686Orientation.signs 82 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0a940954086b961a598a396a390a39873a273a07380736352957182718741a3414031a62187a0a9409740213090a384938193a983a2735273a0738073914361524351a3415031403198a03270a9409840213084a7a37587a380a35273a0735471537143517051a34140313270a675a37575a154a1a47163715371437170517031) = box27686_30_gram2344_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0a940954086b961a598a396a390a39873a273a07380736352957182718741a3414031a62187a0a9409740213090a384938193a983a2735273a0738073914361524351a3415031403198a03270a9409840213084a7a37587a380a35273a0735471537143517051a34140313270a675a37575a154a1a47163715371437170517031 box27686_30_gram2344_run0_eq (run_from_eq row27686Orientation.signs 32 18 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0a940954086b961a598a396a390a39873a273a07380736352957182718741a3414031a62187a0a9409740213090a384938193a983a2735273a073807391436152 box27686_30_gram2344_run32_eq (box27686_30_gram2344_run64_eq))

def box27686_30_gram2344 : Tree 12 := .close 82 0xa963a653a38263828261632182a086b963a996b896a561a598a38073a621862187a082a0a940954086b961a598a396a390a39873a273a07380736352957182718741a3414031a62187a0a9409740213090a384938193a983a2735273a0738073914361524351a3415031403198a03270a9409840213084a7a37587a380a35273a0735471537143517051a34140313270a675a37575a154a1a47163715371437170517031
private theorem box27686_30_gram2344_checked : box27686_30_gram2344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2342_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2344_run (by decide +kernel)

def box27686_30_gram2342 : Tree 12 := .split 4 0x632075a1a0516021 1 7 (-106544671236398) box27686_30_gram2343 box27686_30_gram2344
private theorem box27686_30_gram2342_checked : box27686_30_gram2342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2338_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2342_run box27686_30_gram2342_left_eq box27686_30_gram2342_right_eq box27686_30_gram2343_checked box27686_30_gram2344_checked

def box27686_30_gram2338 : Tree 12 := .split 9 0x213032102130917350734371327175317031 1 10 (130922616308685) box27686_30_gram2339 box27686_30_gram2342
private theorem box27686_30_gram2338_checked : box27686_30_gram2338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2328_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2338_run box27686_30_gram2338_left_eq box27686_30_gram2338_right_eq box27686_30_gram2339_checked box27686_30_gram2342_checked

def box27686_30_gram2328 : Tree 12 := .split 1 0x75a1 3 7 (57003352704467) box27686_30_gram2329 box27686_30_gram2338
theorem box27686_30_gram2328_checked : box27686_30_gram2328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2327_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2328_run box27686_30_gram2328_left_eq box27686_30_gram2328_right_eq box27686_30_gram2329_checked box27686_30_gram2338_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
