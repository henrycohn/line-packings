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
private def box27686_31_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram247_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_31_gram248_run0 : Option (Grid 12) := box27686_31_gram248_run0Rows.map Grid.ofRows
private theorem box27686_31_gram248_run0_eq : (box27686_31_gram247_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_31_gram248_run0 := by decide +kernel

private theorem box27686_31_gram248_run : box27686_31_gram247_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_31_gram248_run0 :=
  box27686_31_gram248_run0_eq

private def box27686_31_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram248_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram248_left : Option (Grid 12) := box27686_31_gram248_leftRows.map Grid.ofRows
private theorem box27686_31_gram248_left_eq : splitChild? row27686Orientation.signs box27686_31_gram248_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram248_left := by decide +kernel

private def box27686_31_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram248_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram248_right : Option (Grid 12) := box27686_31_gram248_rightRows.map Grid.ofRows
private theorem box27686_31_gram248_right_eq : splitChild? row27686Orientation.signs box27686_31_gram248_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram248_right := by decide +kernel

private def box27686_31_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram248_left.bind (run row27686Orientation.signs 16 0x87a3a051a34192319740923021303210917321735073a4714371327197417031))).map Grid.toRows)
private def box27686_31_gram249_run0 : Option (Grid 12) := box27686_31_gram249_run0Rows.map Grid.ofRows
private theorem box27686_31_gram249_run0_eq : (box27686_31_gram248_left.bind (run row27686Orientation.signs 16 0x87a3a051a34192319740923021303210917321735073a4714371327197417031)) = box27686_31_gram249_run0 := by decide +kernel

private theorem box27686_31_gram249_run : box27686_31_gram248_left.bind (run row27686Orientation.signs 16 0x87a3a051a34192319740923021303210917321735073a4714371327197417031) = box27686_31_gram249_run0 :=
  box27686_31_gram249_run0_eq

private def box27686_31_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram249_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram249_left : Option (Grid 12) := box27686_31_gram249_leftRows.map Grid.ofRows
private theorem box27686_31_gram249_left_eq : splitChild? row27686Orientation.signs box27686_31_gram249_run0 0 0 3 7 (10520234941155) false = box27686_31_gram249_left := by decide +kernel

private def box27686_31_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram249_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram249_right : Option (Grid 12) := box27686_31_gram249_rightRows.map Grid.ofRows
private theorem box27686_31_gram249_right_eq : splitChild? row27686Orientation.signs box27686_31_gram249_run0 0 0 3 7 (10520234941155) true = box27686_31_gram249_right := by decide +kernel

private def box27686_31_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram249_left.bind (run row27686Orientation.signs 8 0x87939870974090738073403187a34371))).map Grid.toRows)
private def box27686_31_gram250_run0 : Option (Grid 12) := box27686_31_gram250_run0Rows.map Grid.ofRows
private theorem box27686_31_gram250_run0_eq : (box27686_31_gram249_left.bind (run row27686Orientation.signs 8 0x87939870974090738073403187a34371)) = box27686_31_gram250_run0 := by decide +kernel

private theorem box27686_31_gram250_run : box27686_31_gram249_left.bind (run row27686Orientation.signs 8 0x87939870974090738073403187a34371) = box27686_31_gram250_run0 :=
  box27686_31_gram250_run0_eq

private def box27686_31_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram250_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram250_left : Option (Grid 12) := box27686_31_gram250_leftRows.map Grid.ofRows
private theorem box27686_31_gram250_left_eq : splitChild? row27686Orientation.signs box27686_31_gram250_run0 0 0 1 10 (131267027983804) false = box27686_31_gram250_left := by decide +kernel

private def box27686_31_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram250_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram250_right : Option (Grid 12) := box27686_31_gram250_rightRows.map Grid.ofRows
private theorem box27686_31_gram250_right_eq : splitChild? row27686Orientation.signs box27686_31_gram250_run0 0 0 1 10 (131267027983804) true = box27686_31_gram250_right := by decide +kernel

private def box27686_31_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram250_left.bind (run row27686Orientation.signs 12 0xa094a983a0739073a3417031a490a983a073a471a051a341))).map Grid.toRows)
private def box27686_31_gram251_run0 : Option (Grid 12) := box27686_31_gram251_run0Rows.map Grid.ofRows
private theorem box27686_31_gram251_run0_eq : (box27686_31_gram250_left.bind (run row27686Orientation.signs 12 0xa094a983a0739073a3417031a490a983a073a471a051a341)) = box27686_31_gram251_run0 := by decide +kernel

private theorem box27686_31_gram251_run : box27686_31_gram250_left.bind (run row27686Orientation.signs 12 0xa094a983a0739073a3417031a490a983a073a471a051a341) = box27686_31_gram251_run0 :=
  box27686_31_gram251_run0_eq

def box27686_31_gram251 : Tree 12 := .close 12 0xa094a983a0739073a3417031a490a983a073a471a051a341
private theorem box27686_31_gram251_checked : box27686_31_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram251_run (by decide +kernel)

private def box27686_31_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram250_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_31_gram252_run0 : Option (Grid 12) := box27686_31_gram252_run0Rows.map Grid.ofRows
private theorem box27686_31_gram252_run0_eq : (box27686_31_gram250_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram252_run0 := by decide +kernel

private theorem box27686_31_gram252_run : box27686_31_gram250_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram252_run0 :=
  box27686_31_gram252_run0_eq

private def box27686_31_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram252_run0 0 0 1 7 (-149208029405667) false).map Grid.toRows)
private def box27686_31_gram252_left : Option (Grid 12) := box27686_31_gram252_leftRows.map Grid.ofRows
private theorem box27686_31_gram252_left_eq : splitChild? row27686Orientation.signs box27686_31_gram252_run0 0 0 1 7 (-149208029405667) false = box27686_31_gram252_left := by decide +kernel

private def box27686_31_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram252_run0 0 0 1 7 (-149208029405667) true).map Grid.toRows)
private def box27686_31_gram252_right : Option (Grid 12) := box27686_31_gram252_rightRows.map Grid.ofRows
private theorem box27686_31_gram252_right_eq : splitChild? row27686Orientation.signs box27686_31_gram252_run0 0 0 1 7 (-149208029405667) true = box27686_31_gram252_right := by decide +kernel

private def box27686_31_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram252_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_31_gram253_run0 : Option (Grid 12) := box27686_31_gram253_run0Rows.map Grid.ofRows
private theorem box27686_31_gram253_run0_eq : (box27686_31_gram252_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_31_gram253_run0 := by decide +kernel

private theorem box27686_31_gram253_run : box27686_31_gram252_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_31_gram253_run0 :=
  box27686_31_gram253_run0_eq

def box27686_31_gram253 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_31_gram253_checked : box27686_31_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram253_run (by decide +kernel)

private def box27686_31_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram252_right.bind (run row27686Orientation.signs 6 0xa094a983a073a341a4714371))).map Grid.toRows)
private def box27686_31_gram254_run0 : Option (Grid 12) := box27686_31_gram254_run0Rows.map Grid.ofRows
private theorem box27686_31_gram254_run0_eq : (box27686_31_gram252_right.bind (run row27686Orientation.signs 6 0xa094a983a073a341a4714371)) = box27686_31_gram254_run0 := by decide +kernel

private theorem box27686_31_gram254_run : box27686_31_gram252_right.bind (run row27686Orientation.signs 6 0xa094a983a073a341a4714371) = box27686_31_gram254_run0 :=
  box27686_31_gram254_run0_eq

def box27686_31_gram254 : Tree 12 := .close 6 0xa094a983a073a341a4714371
private theorem box27686_31_gram254_checked : box27686_31_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram254_run (by decide +kernel)

def box27686_31_gram252 : Tree 12 := .split 1 0x75a1 1 7 (-149208029405667) box27686_31_gram253 box27686_31_gram254
private theorem box27686_31_gram252_checked : box27686_31_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram252_run box27686_31_gram252_left_eq box27686_31_gram252_right_eq box27686_31_gram253_checked box27686_31_gram254_checked

def box27686_31_gram250 : Tree 12 := .split 8 0x87939870974090738073403187a34371 1 10 (131267027983804) box27686_31_gram251 box27686_31_gram252
private theorem box27686_31_gram250_checked : box27686_31_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram249_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram250_run box27686_31_gram250_left_eq box27686_31_gram250_right_eq box27686_31_gram251_checked box27686_31_gram252_checked

private def box27686_31_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram249_right.bind (run row27686Orientation.signs 32 0x40a9a9b8ba7398739073b763ba92b792b762ba327632974063203210b3a9b398b29687a3a98398739673a27392737632a271a34140316321a4904370a940974021306320321087a38793a9836173a0739073a341403160219870a370974021306320321087a3907380734371327170316021))).map Grid.toRows)
private def box27686_31_gram255_run0 : Option (Grid 12) := box27686_31_gram255_run0Rows.map Grid.ofRows
private theorem box27686_31_gram255_run0_eq : (box27686_31_gram249_right.bind (run row27686Orientation.signs 32 0x40a9a9b8ba7398739073b763ba92b792b762ba327632974063203210b3a9b398b29687a3a98398739673a27392737632a271a34140316321a4904370a940974021306320321087a38793a9836173a0739073a341403160219870a370974021306320321087a3907380734371327170316021)) = box27686_31_gram255_run0 := by decide +kernel

private def box27686_31_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram255_run0.bind (run row27686Orientation.signs 25 0x40a9a9b8ba7398739073b763ba92b792b762ba327632974063203210b3a9b398b29687a3a98398739673a27392737632a271))).map Grid.toRows)
private def box27686_31_gram255_run32 : Option (Grid 12) := box27686_31_gram255_run32Rows.map Grid.ofRows
private theorem box27686_31_gram255_run32_eq : (box27686_31_gram255_run0.bind (run row27686Orientation.signs 25 0x40a9a9b8ba7398739073b763ba92b792b762ba327632974063203210b3a9b398b29687a3a98398739673a27392737632a271)) = box27686_31_gram255_run32 := by decide +kernel

private theorem box27686_31_gram255_run : box27686_31_gram249_right.bind (run row27686Orientation.signs 57 0x40a9a9b8ba7398739073b763ba92b792b762ba327632974063203210b3a9b398b29687a3a98398739673a27392737632a271a34140316321a4904370a940974021306320321087a38793a9836173a0739073a341403160219870a370974021306320321087a3907380734371327170316021) = box27686_31_gram255_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x40a9a9b8ba7398739073b763ba92b792b762ba327632974063203210b3a9b398b29687a3a98398739673a27392737632a271a34140316321a4904370a940974021306320321087a38793a9836173a0739073a341403160219870a370974021306320321087a3907380734371327170316021 box27686_31_gram255_run0_eq (box27686_31_gram255_run32_eq)

def box27686_31_gram255 : Tree 12 := .close 57 0x40a9a9b8ba7398739073b763ba92b792b762ba327632974063203210b3a9b398b29687a3a98398739673a27392737632a271a34140316321a4904370a940974021306320321087a38793a9836173a0739073a341403160219870a370974021306320321087a3907380734371327170316021
private theorem box27686_31_gram255_checked : box27686_31_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram249_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram255_run (by decide +kernel)

def box27686_31_gram249 : Tree 12 := .split 16 0x87a3a051a34192319740923021303210917321735073a4714371327197417031 3 7 (10520234941155) box27686_31_gram250 box27686_31_gram255
private theorem box27686_31_gram249_checked : box27686_31_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram249_run box27686_31_gram249_left_eq box27686_31_gram249_right_eq box27686_31_gram250_checked box27686_31_gram255_checked

private def box27686_31_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram248_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_31_gram256_run0 : Option (Grid 12) := box27686_31_gram256_run0Rows.map Grid.ofRows
private theorem box27686_31_gram256_run0_eq : (box27686_31_gram248_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_31_gram256_run0 := by decide +kernel

private theorem box27686_31_gram256_run : box27686_31_gram248_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_31_gram256_run0 :=
  box27686_31_gram256_run0_eq

private def box27686_31_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram256_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram256_left : Option (Grid 12) := box27686_31_gram256_leftRows.map Grid.ofRows
private theorem box27686_31_gram256_left_eq : splitChild? row27686Orientation.signs box27686_31_gram256_run0 0 0 3 7 (10520234941155) false = box27686_31_gram256_left := by decide +kernel

private def box27686_31_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram256_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram256_right : Option (Grid 12) := box27686_31_gram256_rightRows.map Grid.ofRows
private theorem box27686_31_gram256_right_eq : splitChild? row27686Orientation.signs box27686_31_gram256_run0 0 0 3 7 (10520234941155) true = box27686_31_gram256_right := by decide +kernel

private def box27686_31_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram256_left.bind (run row27686Orientation.signs 8 0x90739740907397404031507343717031))).map Grid.toRows)
private def box27686_31_gram257_run0 : Option (Grid 12) := box27686_31_gram257_run0Rows.map Grid.ofRows
private theorem box27686_31_gram257_run0_eq : (box27686_31_gram256_left.bind (run row27686Orientation.signs 8 0x90739740907397404031507343717031)) = box27686_31_gram257_run0 := by decide +kernel

private theorem box27686_31_gram257_run : box27686_31_gram256_left.bind (run row27686Orientation.signs 8 0x90739740907397404031507343717031) = box27686_31_gram257_run0 :=
  box27686_31_gram257_run0_eq

private def box27686_31_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram257_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram257_left : Option (Grid 12) := box27686_31_gram257_leftRows.map Grid.ofRows
private theorem box27686_31_gram257_left_eq : splitChild? row27686Orientation.signs box27686_31_gram257_run0 0 0 1 10 (131267027983804) false = box27686_31_gram257_left := by decide +kernel

private def box27686_31_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram257_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram257_right : Option (Grid 12) := box27686_31_gram257_rightRows.map Grid.ofRows
private theorem box27686_31_gram257_right_eq : splitChild? row27686Orientation.signs box27686_31_gram257_run0 0 0 1 10 (131267027983804) true = box27686_31_gram257_right := by decide +kernel

private def box27686_31_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram257_left.bind (run row27686Orientation.signs 32 0xa083a37070a880a7a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a38793a983a073a341a490984084a787938493a9838073984084a78793849380739870a94087a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_31_gram258_run0 : Option (Grid 12) := box27686_31_gram258_run0Rows.map Grid.ofRows
private theorem box27686_31_gram258_run0_eq : (box27686_31_gram257_left.bind (run row27686Orientation.signs 32 0xa083a37070a880a7a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a38793a983a073a341a490984084a787938493a9838073984084a78793849380739870a94087a3a0738073a34187a3a471a051a341)) = box27686_31_gram258_run0 := by decide +kernel

private def box27686_31_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram258_run0.bind (run row27686Orientation.signs 17 0xa083a37070a880a7a0948793a983a07390738073a341a49097a387a3a9839873a073))).map Grid.toRows)
private def box27686_31_gram258_run32 : Option (Grid 12) := box27686_31_gram258_run32Rows.map Grid.ofRows
private theorem box27686_31_gram258_run32_eq : (box27686_31_gram258_run0.bind (run row27686Orientation.signs 17 0xa083a37070a880a7a0948793a983a07390738073a341a49097a387a3a9839873a073)) = box27686_31_gram258_run32 := by decide +kernel

private theorem box27686_31_gram258_run : box27686_31_gram257_left.bind (run row27686Orientation.signs 49 0xa083a37070a880a7a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a38793a983a073a341a490984084a787938493a9838073984084a78793849380739870a94087a3a0738073a34187a3a471a051a341) = box27686_31_gram258_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa083a37070a880a7a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a38793a983a073a341a490984084a787938493a9838073984084a78793849380739870a94087a3a0738073a34187a3a471a051a341 box27686_31_gram258_run0_eq (box27686_31_gram258_run32_eq)

def box27686_31_gram258 : Tree 12 := .close 49 0xa083a37070a880a7a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a38793a983a073a341a490984084a787938493a9838073984084a78793849380739870a94087a3a0738073a34187a3a471a051a341
private theorem box27686_31_gram258_checked : box27686_31_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram258_run (by decide +kernel)

private def box27686_31_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram257_right.bind (run row27686Orientation.signs 13 0x84a78793849398a387a38073a341a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_31_gram259_run0 : Option (Grid 12) := box27686_31_gram259_run0Rows.map Grid.ofRows
private theorem box27686_31_gram259_run0_eq : (box27686_31_gram257_right.bind (run row27686Orientation.signs 13 0x84a78793849398a387a38073a341a94087a3a073a471a051a341)) = box27686_31_gram259_run0 := by decide +kernel

private theorem box27686_31_gram259_run : box27686_31_gram257_right.bind (run row27686Orientation.signs 13 0x84a78793849398a387a38073a341a94087a3a073a471a051a341) = box27686_31_gram259_run0 :=
  box27686_31_gram259_run0_eq

private def box27686_31_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram259_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram259_left : Option (Grid 12) := box27686_31_gram259_leftRows.map Grid.ofRows
private theorem box27686_31_gram259_left_eq : splitChild? row27686Orientation.signs box27686_31_gram259_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram259_left := by decide +kernel

private def box27686_31_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram259_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram259_right : Option (Grid 12) := box27686_31_gram259_rightRows.map Grid.ofRows
private theorem box27686_31_gram259_right_eq : splitChild? row27686Orientation.signs box27686_31_gram259_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram259_right := by decide +kernel

private def box27686_31_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram259_left.bind (run row27686Orientation.signs 12 0xa094a983a0739073a34140319840974084a7a47143717031))).map Grid.toRows)
private def box27686_31_gram260_run0 : Option (Grid 12) := box27686_31_gram260_run0Rows.map Grid.ofRows
private theorem box27686_31_gram260_run0_eq : (box27686_31_gram259_left.bind (run row27686Orientation.signs 12 0xa094a983a0739073a34140319840974084a7a47143717031)) = box27686_31_gram260_run0 := by decide +kernel

private theorem box27686_31_gram260_run : box27686_31_gram259_left.bind (run row27686Orientation.signs 12 0xa094a983a0739073a34140319840974084a7a47143717031) = box27686_31_gram260_run0 :=
  box27686_31_gram260_run0_eq

def box27686_31_gram260 : Tree 12 := .close 12 0xa094a983a0739073a34140319840974084a7a47143717031
private theorem box27686_31_gram260_checked : box27686_31_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram259_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram260_run (by decide +kernel)

private def box27686_31_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram259_right.bind (run row27686Orientation.signs 25 0xa094a9839873a073a341a49087a3a983a0739073a34140319840974084a787a38793849390738073a471a371437170319840))).map Grid.toRows)
private def box27686_31_gram261_run0 : Option (Grid 12) := box27686_31_gram261_run0Rows.map Grid.ofRows
private theorem box27686_31_gram261_run0_eq : (box27686_31_gram259_right.bind (run row27686Orientation.signs 25 0xa094a9839873a073a341a49087a3a983a0739073a34140319840974084a787a38793849390738073a471a371437170319840)) = box27686_31_gram261_run0 := by decide +kernel

private theorem box27686_31_gram261_run : box27686_31_gram259_right.bind (run row27686Orientation.signs 25 0xa094a9839873a073a341a49087a3a983a0739073a34140319840974084a787a38793849390738073a471a371437170319840) = box27686_31_gram261_run0 :=
  box27686_31_gram261_run0_eq

def box27686_31_gram261 : Tree 12 := .close 25 0xa094a9839873a073a341a49087a3a983a0739073a34140319840974084a787a38793849390738073a471a371437170319840
private theorem box27686_31_gram261_checked : box27686_31_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram259_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram261_run (by decide +kernel)

def box27686_31_gram259 : Tree 12 := .split 13 0x84a78793849398a387a38073a341a94087a3a073a471a051a341 1 7 (-129777663727699) box27686_31_gram260 box27686_31_gram261
private theorem box27686_31_gram259_checked : box27686_31_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram257_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram259_run box27686_31_gram259_left_eq box27686_31_gram259_right_eq box27686_31_gram260_checked box27686_31_gram261_checked

def box27686_31_gram257 : Tree 12 := .split 8 0x90739740907397404031507343717031 1 10 (131267027983804) box27686_31_gram258 box27686_31_gram259
private theorem box27686_31_gram257_checked : box27686_31_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram256_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram257_run box27686_31_gram257_left_eq box27686_31_gram257_right_eq box27686_31_gram258_checked box27686_31_gram259_checked

private def box27686_31_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram256_right.bind (run row27686Orientation.signs 27 0x84a787938493984084a787938493984084a787938493984084a78793849390739870974090738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_31_gram262_run0 : Option (Grid 12) := box27686_31_gram262_run0Rows.map Grid.ofRows
private theorem box27686_31_gram262_run0_eq : (box27686_31_gram256_right.bind (run row27686Orientation.signs 27 0x84a787938493984084a787938493984084a787938493984084a78793849390739870974090738073974087a3a3414031507343717031)) = box27686_31_gram262_run0 := by decide +kernel

private theorem box27686_31_gram262_run : box27686_31_gram256_right.bind (run row27686Orientation.signs 27 0x84a787938493984084a787938493984084a787938493984084a78793849390739870974090738073974087a3a3414031507343717031) = box27686_31_gram262_run0 :=
  box27686_31_gram262_run0_eq

private def box27686_31_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram262_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram262_left : Option (Grid 12) := box27686_31_gram262_leftRows.map Grid.ofRows
private theorem box27686_31_gram262_left_eq : splitChild? row27686Orientation.signs box27686_31_gram262_run0 0 0 1 10 (131267027983804) false = box27686_31_gram262_left := by decide +kernel

private def box27686_31_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram262_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram262_right : Option (Grid 12) := box27686_31_gram262_rightRows.map Grid.ofRows
private theorem box27686_31_gram262_right_eq : splitChild? row27686Orientation.signs box27686_31_gram262_run0 0 0 1 10 (131267027983804) true = box27686_31_gram262_right := by decide +kernel

private def box27686_31_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram262_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a983a073a471a051a3419840))).map Grid.toRows)
private def box27686_31_gram263_run0 : Option (Grid 12) := box27686_31_gram263_run0Rows.map Grid.ofRows
private theorem box27686_31_gram263_run0_eq : (box27686_31_gram262_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a983a073a471a051a3419840)) = box27686_31_gram263_run0 := by decide +kernel

private theorem box27686_31_gram263_run : box27686_31_gram262_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a983a073a471a051a3419840) = box27686_31_gram263_run0 :=
  box27686_31_gram263_run0_eq

def box27686_31_gram263 : Tree 12 := .close 10 0xa094a983a341a490a983a073a471a051a3419840
private theorem box27686_31_gram263_checked : box27686_31_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram262_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram263_run (by decide +kernel)

private def box27686_31_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram262_right.bind (run row27686Orientation.signs 32 0xa1949174a983917397a1a341a490a940917497a390a3a9839173a073a341a490a94097a3a983a0739073a341a49097a3a983a0739073a341a490a9409740a983a073a341a490a9839873a07390737051a3415031a490984084a787a38793a983a0735371a341984084a787a387938493807375a1a471a051a3419840))).map Grid.toRows)
private def box27686_31_gram264_run0 : Option (Grid 12) := box27686_31_gram264_run0Rows.map Grid.ofRows
private theorem box27686_31_gram264_run0_eq : (box27686_31_gram262_right.bind (run row27686Orientation.signs 32 0xa1949174a983917397a1a341a490a940917497a390a3a9839173a073a341a490a94097a3a983a0739073a341a49097a3a983a0739073a341a490a9409740a983a073a341a490a9839873a07390737051a3415031a490984084a787a38793a983a0735371a341984084a787a387938493807375a1a471a051a3419840)) = box27686_31_gram264_run0 := by decide +kernel

private def box27686_31_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram264_run0.bind (run row27686Orientation.signs 30 0xa1949174a983917397a1a341a490a940917497a390a3a9839173a073a341a490a94097a3a983a0739073a341a49097a3a983a0739073a341a490a940))).map Grid.toRows)
private def box27686_31_gram264_run32 : Option (Grid 12) := box27686_31_gram264_run32Rows.map Grid.ofRows
private theorem box27686_31_gram264_run32_eq : (box27686_31_gram264_run0.bind (run row27686Orientation.signs 30 0xa1949174a983917397a1a341a490a940917497a390a3a9839173a073a341a490a94097a3a983a0739073a341a49097a3a983a0739073a341a490a940)) = box27686_31_gram264_run32 := by decide +kernel

private theorem box27686_31_gram264_run : box27686_31_gram262_right.bind (run row27686Orientation.signs 62 0xa1949174a983917397a1a341a490a940917497a390a3a9839173a073a341a490a94097a3a983a0739073a341a49097a3a983a0739073a341a490a9409740a983a073a341a490a9839873a07390737051a3415031a490984084a787a38793a983a0735371a341984084a787a387938493807375a1a471a051a3419840) = box27686_31_gram264_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa1949174a983917397a1a341a490a940917497a390a3a9839173a073a341a490a94097a3a983a0739073a341a49097a3a983a0739073a341a490a9409740a983a073a341a490a9839873a07390737051a3415031a490984084a787a38793a983a0735371a341984084a787a387938493807375a1a471a051a3419840 box27686_31_gram264_run0_eq (box27686_31_gram264_run32_eq)

def box27686_31_gram264 : Tree 12 := .close 62 0xa1949174a983917397a1a341a490a940917497a390a3a9839173a073a341a490a94097a3a983a0739073a341a49097a3a983a0739073a341a490a9409740a983a073a341a490a9839873a07390737051a3415031a490984084a787a38793a983a0735371a341984084a787a387938493807375a1a471a051a3419840
private theorem box27686_31_gram264_checked : box27686_31_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram262_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram264_run (by decide +kernel)

def box27686_31_gram262 : Tree 12 := .split 27 0x84a787938493984084a787938493984084a787938493984084a78793849390739870974090738073974087a3a3414031507343717031 1 10 (131267027983804) box27686_31_gram263 box27686_31_gram264
private theorem box27686_31_gram262_checked : box27686_31_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram256_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram262_run box27686_31_gram262_left_eq box27686_31_gram262_right_eq box27686_31_gram263_checked box27686_31_gram264_checked

def box27686_31_gram256 : Tree 12 := .split 2 0xa4719741 3 7 (10520234941155) box27686_31_gram257 box27686_31_gram262
private theorem box27686_31_gram256_checked : box27686_31_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram248_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram256_run box27686_31_gram256_left_eq box27686_31_gram256_right_eq box27686_31_gram257_checked box27686_31_gram262_checked

def box27686_31_gram248 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139492846566683) box27686_31_gram249 box27686_31_gram256
theorem box27686_31_gram248_checked : box27686_31_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram248_run box27686_31_gram248_left_eq box27686_31_gram248_right_eq box27686_31_gram249_checked box27686_31_gram256_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
