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
private def box27686_27_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram631_left.bind (run row27686Orientation.signs 3 0x75a3a3715371))).map Grid.toRows)
private def box27686_27_gram632_run0 : Option (Grid 12) := box27686_27_gram632_run0Rows.map Grid.ofRows
private theorem box27686_27_gram632_run0_eq : (box27686_27_gram631_left.bind (run row27686Orientation.signs 3 0x75a3a3715371)) = box27686_27_gram632_run0 := by decide +kernel

private theorem box27686_27_gram632_run : box27686_27_gram631_left.bind (run row27686Orientation.signs 3 0x75a3a3715371) = box27686_27_gram632_run0 :=
  box27686_27_gram632_run0_eq

private def box27686_27_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram632_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram632_left : Option (Grid 12) := box27686_27_gram632_leftRows.map Grid.ofRows
private theorem box27686_27_gram632_left_eq : splitChild? row27686Orientation.signs box27686_27_gram632_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram632_left := by decide +kernel

private def box27686_27_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram632_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram632_right : Option (Grid 12) := box27686_27_gram632_rightRows.map Grid.ofRows
private theorem box27686_27_gram632_right_eq : splitChild? row27686Orientation.signs box27686_27_gram632_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram632_right := by decide +kernel

private def box27686_27_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram632_left.bind (run row27686Orientation.signs 18 0x984080738091987184714031974087a384939853954391435471a3715371437197417031))).map Grid.toRows)
private def box27686_27_gram633_run0 : Option (Grid 12) := box27686_27_gram633_run0Rows.map Grid.ofRows
private theorem box27686_27_gram633_run0_eq : (box27686_27_gram632_left.bind (run row27686Orientation.signs 18 0x984080738091987184714031974087a384939853954391435471a3715371437197417031)) = box27686_27_gram633_run0 := by decide +kernel

private theorem box27686_27_gram633_run : box27686_27_gram632_left.bind (run row27686Orientation.signs 18 0x984080738091987184714031974087a384939853954391435471a3715371437197417031) = box27686_27_gram633_run0 :=
  box27686_27_gram633_run0_eq

private def box27686_27_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram633_run0 0 0 1 10 (151925859858502) false).map Grid.toRows)
private def box27686_27_gram633_left : Option (Grid 12) := box27686_27_gram633_leftRows.map Grid.ofRows
private theorem box27686_27_gram633_left_eq : splitChild? row27686Orientation.signs box27686_27_gram633_run0 0 0 1 10 (151925859858502) false = box27686_27_gram633_left := by decide +kernel

private def box27686_27_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram633_run0 0 0 1 10 (151925859858502) true).map Grid.toRows)
private def box27686_27_gram633_right : Option (Grid 12) := box27686_27_gram633_rightRows.map Grid.ofRows
private theorem box27686_27_gram633_right_eq : splitChild? row27686Orientation.signs box27686_27_gram633_run0 0 0 1 10 (151925859858502) true = box27686_27_gram633_right := by decide +kernel

private def box27686_27_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram633_left.bind (run row27686Orientation.signs 5 0x97409140a04175a1a471))).map Grid.toRows)
private def box27686_27_gram634_run0 : Option (Grid 12) := box27686_27_gram634_run0Rows.map Grid.ofRows
private theorem box27686_27_gram634_run0_eq : (box27686_27_gram633_left.bind (run row27686Orientation.signs 5 0x97409140a04175a1a471)) = box27686_27_gram634_run0 := by decide +kernel

private theorem box27686_27_gram634_run : box27686_27_gram633_left.bind (run row27686Orientation.signs 5 0x97409140a04175a1a471) = box27686_27_gram634_run0 :=
  box27686_27_gram634_run0_eq

private def box27686_27_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram634_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram634_left : Option (Grid 12) := box27686_27_gram634_leftRows.map Grid.ofRows
private theorem box27686_27_gram634_left_eq : splitChild? row27686Orientation.signs box27686_27_gram634_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram634_left := by decide +kernel

private def box27686_27_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram634_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram634_right : Option (Grid 12) := box27686_27_gram634_rightRows.map Grid.ofRows
private theorem box27686_27_gram634_right_eq : splitChild? row27686Orientation.signs box27686_27_gram634_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram634_right := by decide +kernel

private def box27686_27_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram634_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b398b198b794b1939783908398735273917381738073537140313270b39887a375a387939873a073a3715371437197317031))).map Grid.toRows)
private def box27686_27_gram635_run0 : Option (Grid 12) := box27686_27_gram635_run0Rows.map Grid.ofRows
private theorem box27686_27_gram635_run0_eq : (box27686_27_gram634_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b398b198b794b1939783908398735273917381738073537140313270b39887a375a387939873a073a3715371437197317031)) = box27686_27_gram635_run0 := by decide +kernel

private def box27686_27_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram635_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b273b732b3a9a9b8b7a8b265))).map Grid.toRows)
private def box27686_27_gram635_run32 : Option (Grid 12) := box27686_27_gram635_run32Rows.map Grid.ofRows
private theorem box27686_27_gram635_run32_eq : (box27686_27_gram635_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b273b732b3a9a9b8b7a8b265)) = box27686_27_gram635_run32 := by decide +kernel

private theorem box27686_27_gram635_run : box27686_27_gram634_left.bind (run row27686Orientation.signs 41 0x52b6b265b573b273b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b398b198b794b1939783908398735273917381738073537140313270b39887a375a387939873a073a3715371437197317031) = box27686_27_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b265b573b273b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b398b198b794b1939783908398735273917381738073537140313270b39887a375a387939873a073a3715371437197317031 box27686_27_gram635_run0_eq (box27686_27_gram635_run32_eq)

def box27686_27_gram635 : Tree 12 := .close 41 0x52b6b265b573b273b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b398b198b794b1939783908398735273917381738073537140313270b39887a375a387939873a073a3715371437197317031
private theorem box27686_27_gram635_checked : box27686_27_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram635_run (by decide +kernel)

private def box27686_27_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram634_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b265b573b781a940b7a8ba81b398b1988793b19390839873a273527391738173807332709740b39887a375a387939873a0739073a37153717031))).map Grid.toRows)
private def box27686_27_gram636_run0 : Option (Grid 12) := box27686_27_gram636_run0Rows.map Grid.ofRows
private theorem box27686_27_gram636_run0_eq : (box27686_27_gram634_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b265b573b781a940b7a8ba81b398b1988793b19390839873a273527391738173807332709740b39887a375a387939873a0739073a37153717031)) = box27686_27_gram636_run0 := by decide +kernel

private def box27686_27_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram636_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b273b732b3a9a9b8b7a8b265))).map Grid.toRows)
private def box27686_27_gram636_run32 : Option (Grid 12) := box27686_27_gram636_run32Rows.map Grid.ofRows
private theorem box27686_27_gram636_run32_eq : (box27686_27_gram636_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b273b732b3a9a9b8b7a8b265)) = box27686_27_gram636_run32 := by decide +kernel

private theorem box27686_27_gram636_run : box27686_27_gram634_right.bind (run row27686Orientation.signs 41 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b265b573b781a940b7a8ba81b398b1988793b19390839873a273527391738173807332709740b39887a375a387939873a0739073a37153717031) = box27686_27_gram636_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b265b573b781a940b7a8ba81b398b1988793b19390839873a273527391738173807332709740b39887a375a387939873a0739073a37153717031 box27686_27_gram636_run0_eq (box27686_27_gram636_run32_eq)

def box27686_27_gram636 : Tree 12 := .close 41 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b265b573b781a940b7a8ba81b398b1988793b19390839873a273527391738173807332709740b39887a375a387939873a0739073a37153717031
private theorem box27686_27_gram636_checked : box27686_27_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram634_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram636_run (by decide +kernel)

def box27686_27_gram634 : Tree 12 := .split 5 0x97409140a04175a1a471 3 7 (-20688045019044) box27686_27_gram635 box27686_27_gram636
private theorem box27686_27_gram634_checked : box27686_27_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram633_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram634_run box27686_27_gram634_left_eq box27686_27_gram634_right_eq box27686_27_gram635_checked box27686_27_gram636_checked

private def box27686_27_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram633_right.bind (run row27686Orientation.signs 6 0xb3989873974087a375a1a371))).map Grid.toRows)
private def box27686_27_gram637_run0 : Option (Grid 12) := box27686_27_gram637_run0Rows.map Grid.ofRows
private theorem box27686_27_gram637_run0_eq : (box27686_27_gram633_right.bind (run row27686Orientation.signs 6 0xb3989873974087a375a1a371)) = box27686_27_gram637_run0 := by decide +kernel

private theorem box27686_27_gram637_run : box27686_27_gram633_right.bind (run row27686Orientation.signs 6 0xb3989873974087a375a1a371) = box27686_27_gram637_run0 :=
  box27686_27_gram637_run0_eq

private def box27686_27_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram637_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram637_left : Option (Grid 12) := box27686_27_gram637_leftRows.map Grid.ofRows
private theorem box27686_27_gram637_left_eq : splitChild? row27686Orientation.signs box27686_27_gram637_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram637_left := by decide +kernel

private def box27686_27_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram637_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram637_right : Option (Grid 12) := box27686_27_gram637_rightRows.map Grid.ofRows
private theorem box27686_27_gram637_right_eq : splitChild? row27686Orientation.signs box27686_27_gram637_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram637_right := by decide +kernel

private def box27686_27_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram637_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b375b265a9739873b573a27382735273ba81b781537132709740b7a8b398b19887a375a381a38793b193ba83a98398739173a37153717031))).map Grid.toRows)
private def box27686_27_gram638_run0 : Option (Grid 12) := box27686_27_gram638_run0Rows.map Grid.ofRows
private theorem box27686_27_gram638_run0_eq : (box27686_27_gram637_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b375b265a9739873b573a27382735273ba81b781537132709740b7a8b398b19887a375a381a38793b193ba83a98398739173a37153717031)) = box27686_27_gram638_run0 := by decide +kernel

private def box27686_27_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram638_run0.bind (run row27686Orientation.signs 3 0xb753b562b732))).map Grid.toRows)
private def box27686_27_gram638_run32 : Option (Grid 12) := box27686_27_gram638_run32Rows.map Grid.ofRows
private theorem box27686_27_gram638_run32_eq : (box27686_27_gram638_run0.bind (run row27686Orientation.signs 3 0xb753b562b732)) = box27686_27_gram638_run32 := by decide +kernel

private theorem box27686_27_gram638_run : box27686_27_gram637_left.bind (run row27686Orientation.signs 35 0xb753b562b732b3a9a9b8b7a8b2a8b375b265a9739873b573a27382735273ba81b781537132709740b7a8b398b19887a375a381a38793b193ba83a98398739173a37153717031) = box27686_27_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb753b562b732b3a9a9b8b7a8b2a8b375b265a9739873b573a27382735273ba81b781537132709740b7a8b398b19887a375a381a38793b193ba83a98398739173a37153717031 box27686_27_gram638_run0_eq (box27686_27_gram638_run32_eq)

def box27686_27_gram638 : Tree 12 := .close 35 0xb753b562b732b3a9a9b8b7a8b2a8b375b265a9739873b573a27382735273ba81b781537132709740b7a8b398b19887a375a381a38793b193ba83a98398739173a37153717031
private theorem box27686_27_gram638_checked : box27686_27_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram637_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram638_run (by decide +kernel)

private def box27686_27_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram637_right.bind (run row27686Orientation.signs 22 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b7813270b7a8b398b1988793b193ba83987391737031))).map Grid.toRows)
private def box27686_27_gram639_run0 : Option (Grid 12) := box27686_27_gram639_run0Rows.map Grid.ofRows
private theorem box27686_27_gram639_run0_eq : (box27686_27_gram637_right.bind (run row27686Orientation.signs 22 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b7813270b7a8b398b1988793b193ba83987391737031)) = box27686_27_gram639_run0 := by decide +kernel

private theorem box27686_27_gram639_run : box27686_27_gram637_right.bind (run row27686Orientation.signs 22 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b7813270b7a8b398b1988793b193ba83987391737031) = box27686_27_gram639_run0 :=
  box27686_27_gram639_run0_eq

def box27686_27_gram639 : Tree 12 := .close 22 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b7813270b7a8b398b1988793b193ba83987391737031
private theorem box27686_27_gram639_checked : box27686_27_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram637_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram639_run (by decide +kernel)

def box27686_27_gram637 : Tree 12 := .split 6 0xb3989873974087a375a1a371 3 7 (-20688045019044) box27686_27_gram638 box27686_27_gram639
private theorem box27686_27_gram637_checked : box27686_27_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram633_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram637_run box27686_27_gram637_left_eq box27686_27_gram637_right_eq box27686_27_gram638_checked box27686_27_gram639_checked

def box27686_27_gram633 : Tree 12 := .split 18 0x984080738091987184714031974087a384939853954391435471a3715371437197417031 1 10 (151925859858502) box27686_27_gram634 box27686_27_gram637
private theorem box27686_27_gram633_checked : box27686_27_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram632_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram633_run box27686_27_gram633_left_eq box27686_27_gram633_right_eq box27686_27_gram634_checked box27686_27_gram637_checked

private def box27686_27_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram632_right.bind (run row27686Orientation.signs 30 0xb398987387939840974090a380a3849384719741a04140313270a940984087a380a38493a983a07380739853954387a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram640_run0 : Option (Grid 12) := box27686_27_gram640_run0Rows.map Grid.ofRows
private theorem box27686_27_gram640_run0_eq : (box27686_27_gram632_right.bind (run row27686Orientation.signs 30 0xb398987387939840974090a380a3849384719741a04140313270a940984087a380a38493a983a07380739853954387a1a4715471a371537143717031)) = box27686_27_gram640_run0 := by decide +kernel

private theorem box27686_27_gram640_run : box27686_27_gram632_right.bind (run row27686Orientation.signs 30 0xb398987387939840974090a380a3849384719741a04140313270a940984087a380a38493a983a07380739853954387a1a4715471a371537143717031) = box27686_27_gram640_run0 :=
  box27686_27_gram640_run0_eq

private def box27686_27_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram640_run0 0 0 1 10 (151925859858502) false).map Grid.toRows)
private def box27686_27_gram640_left : Option (Grid 12) := box27686_27_gram640_leftRows.map Grid.ofRows
private theorem box27686_27_gram640_left_eq : splitChild? row27686Orientation.signs box27686_27_gram640_run0 0 0 1 10 (151925859858502) false = box27686_27_gram640_left := by decide +kernel

private def box27686_27_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram640_run0 0 0 1 10 (151925859858502) true).map Grid.toRows)
private def box27686_27_gram640_right : Option (Grid 12) := box27686_27_gram640_rightRows.map Grid.ofRows
private theorem box27686_27_gram640_right_eq : splitChild? row27686Orientation.signs box27686_27_gram640_run0 0 0 1 10 (151925859858502) true = box27686_27_gram640_right := by decide +kernel

private def box27686_27_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram640_left.bind (run row27686Orientation.signs 6 0x60525031a041527375a1a471))).map Grid.toRows)
private def box27686_27_gram641_run0 : Option (Grid 12) := box27686_27_gram641_run0Rows.map Grid.ofRows
private theorem box27686_27_gram641_run0_eq : (box27686_27_gram640_left.bind (run row27686Orientation.signs 6 0x60525031a041527375a1a471)) = box27686_27_gram641_run0 := by decide +kernel

private theorem box27686_27_gram641_run : box27686_27_gram640_left.bind (run row27686Orientation.signs 6 0x60525031a041527375a1a471) = box27686_27_gram641_run0 :=
  box27686_27_gram641_run0_eq

private def box27686_27_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram641_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram641_left : Option (Grid 12) := box27686_27_gram641_leftRows.map Grid.ofRows
private theorem box27686_27_gram641_left_eq : splitChild? row27686Orientation.signs box27686_27_gram641_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram641_left := by decide +kernel

private def box27686_27_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram641_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram641_right : Option (Grid 12) := box27686_27_gram641_rightRows.map Grid.ofRows
private theorem box27686_27_gram641_right_eq : splitChild? row27686Orientation.signs box27686_27_gram641_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram641_right := by decide +kernel

private def box27686_27_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram641_left.bind (run row27686Orientation.signs 32 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9a9b8b7a8b2a8a675b375b26590a3b5738273b7927632ba819610b7a8b398b19861a5b26592a38793b193ba839873b573957391738173a65363526052973192a0a94097409140b398b7948793b7839873a273527321735371a0419731503140313270974091406320b39887a375a390a38793a9839873a073a371537143717031))).map Grid.toRows)
private def box27686_27_gram642_run0 : Option (Grid 12) := box27686_27_gram642_run0Rows.map Grid.ofRows
private theorem box27686_27_gram642_run0_eq : (box27686_27_gram641_left.bind (run row27686Orientation.signs 32 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9a9b8b7a8b2a8a675b375b26590a3b5738273b7927632ba819610b7a8b398b19861a5b26592a38793b193ba839873b573957391738173a65363526052973192a0a94097409140b398b7948793b7839873a273527321735371a0419731503140313270974091406320b39887a375a390a38793a9839873a073a371537143717031)) = box27686_27_gram642_run0 := by decide +kernel

private def box27686_27_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram642_run0.bind (run row27686Orientation.signs 32 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9a9b8b7a8b2a8a675b375b26590a3b5738273b7927632ba819610b7a8b398b19861a5b26592a38793b193ba839873b573957391738173a65363526052973192a0))).map Grid.toRows)
private def box27686_27_gram642_run32 : Option (Grid 12) := box27686_27_gram642_run32Rows.map Grid.ofRows
private theorem box27686_27_gram642_run32_eq : (box27686_27_gram642_run0.bind (run row27686Orientation.signs 32 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9a9b8b7a8b2a8a675b375b26590a3b5738273b7927632ba819610b7a8b398b19861a5b26592a38793b193ba839873b573957391738173a65363526052973192a0)) = box27686_27_gram642_run32 := by decide +kernel

private def box27686_27_gram642_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram642_run32.bind (run row27686Orientation.signs 25 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9))).map Grid.toRows)
private def box27686_27_gram642_run64 : Option (Grid 12) := box27686_27_gram642_run64Rows.map Grid.ofRows
private theorem box27686_27_gram642_run64_eq : (box27686_27_gram642_run32.bind (run row27686Orientation.signs 25 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9)) = box27686_27_gram642_run64 := by decide +kernel

private theorem box27686_27_gram642_run : box27686_27_gram641_left.bind (run row27686Orientation.signs 89 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9a9b8b7a8b2a8a675b375b26590a3b5738273b7927632ba819610b7a8b398b19861a5b26592a38793b193ba839873b573957391738173a65363526052973192a0a94097409140b398b7948793b7839873a273527321735371a0419731503140313270974091406320b39887a375a390a38793a9839873a073a371537143717031) = box27686_27_gram642_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9a9b8b7a8b2a8a675b375b26590a3b5738273b7927632ba819610b7a8b398b19861a5b26592a38793b193ba839873b573957391738173a65363526052973192a0a94097409140b398b7948793b7839873a273527321735371a0419731503140313270974091406320b39887a375a390a38793a9839873a073a371537143717031 box27686_27_gram642_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9a9b8b7a8b2a8a675b375b26590a3b5738273b7927632ba819610b7a8b398b19861a5b26592a38793b193ba839873b573957391738173a65363526052973192a0 box27686_27_gram642_run32_eq (box27686_27_gram642_run64_eq))

def box27686_27_gram642 : Tree 12 := .close 89 0x219691a561a5a69592659174a67396739273a953975376536352763263b995b652b6b37596a3b573b792973192a0914063b9a9b8b7a8b2a8a675b375b26590a3b5738273b7927632ba819610b7a8b398b19861a5b26592a38793b193ba839873b573957391738173a65363526052973192a0a94097409140b398b7948793b7839873a273527321735371a0419731503140313270974091406320b39887a375a390a38793a9839873a073a371537143717031
private theorem box27686_27_gram642_checked : box27686_27_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram641_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram642_run (by decide +kernel)

private def box27686_27_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram641_right.bind (run row27686Orientation.signs 19 0x7632635260525031b398b7948793b78398735273537132709740632087a375a390a353717031))).map Grid.toRows)
private def box27686_27_gram643_run0 : Option (Grid 12) := box27686_27_gram643_run0Rows.map Grid.ofRows
private theorem box27686_27_gram643_run0_eq : (box27686_27_gram641_right.bind (run row27686Orientation.signs 19 0x7632635260525031b398b7948793b78398735273537132709740632087a375a390a353717031)) = box27686_27_gram643_run0 := by decide +kernel

private theorem box27686_27_gram643_run : box27686_27_gram641_right.bind (run row27686Orientation.signs 19 0x7632635260525031b398b7948793b78398735273537132709740632087a375a390a353717031) = box27686_27_gram643_run0 :=
  box27686_27_gram643_run0_eq

private def box27686_27_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram643_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram643_left : Option (Grid 12) := box27686_27_gram643_leftRows.map Grid.ofRows
private theorem box27686_27_gram643_left_eq : splitChild? row27686Orientation.signs box27686_27_gram643_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram643_left := by decide +kernel

private def box27686_27_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram643_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram643_right : Option (Grid 12) := box27686_27_gram643_rightRows.map Grid.ofRows
private theorem box27686_27_gram643_right_eq : splitChild? row27686Orientation.signs box27686_27_gram643_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram643_right := by decide +kernel

private def box27686_27_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram643_left.bind (run row27686Orientation.signs 32 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b78398739673b5737692b3526352ba32b7327632b532b781b2618621632192a0a940974086b9b398b19861a5b265b16592a390a3b1939873b573a27382735273917381732173a653b79263525371a051403192a096703270a940974061a5b26587a375a390a3a983b573a2735273a0735073a653765375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram644_run0 : Option (Grid 12) := box27686_27_gram644_run0Rows.map Grid.ofRows
private theorem box27686_27_gram644_run0_eq : (box27686_27_gram643_left.bind (run row27686Orientation.signs 32 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b78398739673b5737692b3526352ba32b7327632b532b781b2618621632192a0a940974086b9b398b19861a5b265b16592a390a3b1939873b573a27382735273917381732173a653b79263525371a051403192a096703270a940974061a5b26587a375a390a3a983b573a2735273a0735073a653765375a1a471a3716371537143717031)) = box27686_27_gram644_run0 := by decide +kernel

private def box27686_27_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram644_run0.bind (run row27686Orientation.signs 32 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b78398739673b5737692b3526352ba32b7327632b532b781b2618621632192a0a940974086b9b398b19861a5b265b16592a390a3b1939873b573a2738273527391738173))).map Grid.toRows)
private def box27686_27_gram644_run32 : Option (Grid 12) := box27686_27_gram644_run32Rows.map Grid.ofRows
private theorem box27686_27_gram644_run32_eq : (box27686_27_gram644_run0.bind (run row27686Orientation.signs 32 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b78398739673b5737692b3526352ba32b7327632b532b781b2618621632192a0a940974086b9b398b19861a5b265b16592a390a3b1939873b573a2738273527391738173)) = box27686_27_gram644_run32 := by decide +kernel

private def box27686_27_gram644_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram644_run32.bind (run row27686Orientation.signs 11 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b7839873))).map Grid.toRows)
private def box27686_27_gram644_run64 : Option (Grid 12) := box27686_27_gram644_run64Rows.map Grid.ofRows
private theorem box27686_27_gram644_run64_eq : (box27686_27_gram644_run32.bind (run row27686Orientation.signs 11 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b7839873)) = box27686_27_gram644_run64 := by decide +kernel

private theorem box27686_27_gram644_run : box27686_27_gram643_left.bind (run row27686Orientation.signs 75 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b78398739673b5737692b3526352ba32b7327632b532b781b2618621632192a0a940974086b9b398b19861a5b265b16592a390a3b1939873b573a27382735273917381732173a653b79263525371a051403192a096703270a940974061a5b26587a375a390a3a983b573a2735273a0735073a653765375a1a471a3716371537143717031) = box27686_27_gram644_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b78398739673b5737692b3526352ba32b7327632b532b781b2618621632192a0a940974086b9b398b19861a5b265b16592a390a3b1939873b573a27382735273917381732173a653b79263525371a051403192a096703270a940974061a5b26587a375a390a3a983b573a2735273a0735073a653765375a1a471a3716371537143717031 box27686_27_gram644_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b78398739673b5737692b3526352ba32b7327632b532b781b2618621632192a0a940974086b9b398b19861a5b265b16592a390a3b1939873b573a2738273527391738173 box27686_27_gram644_run32_eq (box27686_27_gram644_run64_eq))

def box27686_27_gram644 : Tree 12 := .close 75 0x63a9a9b896b8a3b8ba9898b6a675b375b7a3b78398739673b5737692b3526352ba32b7327632b532b781b2618621632192a0a940974086b9b398b19861a5b265b16592a390a3b1939873b573a27382735273917381732173a653b79263525371a051403192a096703270a940974061a5b26587a375a390a3a983b573a2735273a0735073a653765375a1a471a3716371537143717031
private theorem box27686_27_gram644_checked : box27686_27_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram644_run (by decide +kernel)

private def box27686_27_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram643_right.bind (run row27686Orientation.signs 32 0x529692a39573a953956296525371962192a0a94075a392a390a39573a273527391732173537140313270a94097409140961061a575a390a3a983a073a6539143635275a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram645_run0 : Option (Grid 12) := box27686_27_gram645_run0Rows.map Grid.ofRows
private theorem box27686_27_gram645_run0_eq : (box27686_27_gram643_right.bind (run row27686Orientation.signs 32 0x529692a39573a953956296525371962192a0a94075a392a390a39573a273527391732173537140313270a94097409140961061a575a390a3a983a073a6539143635275a1a471a371537143717031)) = box27686_27_gram645_run0 := by decide +kernel

private def box27686_27_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram645_run0.bind (run row27686Orientation.signs 7 0x529692a39573a953956296525371))).map Grid.toRows)
private def box27686_27_gram645_run32 : Option (Grid 12) := box27686_27_gram645_run32Rows.map Grid.ofRows
private theorem box27686_27_gram645_run32_eq : (box27686_27_gram645_run0.bind (run row27686Orientation.signs 7 0x529692a39573a953956296525371)) = box27686_27_gram645_run32 := by decide +kernel

private theorem box27686_27_gram645_run : box27686_27_gram643_right.bind (run row27686Orientation.signs 39 0x529692a39573a953956296525371962192a0a94075a392a390a39573a273527391732173537140313270a94097409140961061a575a390a3a983a073a6539143635275a1a471a371537143717031) = box27686_27_gram645_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x529692a39573a953956296525371962192a0a94075a392a390a39573a273527391732173537140313270a94097409140961061a575a390a3a983a073a6539143635275a1a471a371537143717031 box27686_27_gram645_run0_eq (box27686_27_gram645_run32_eq)

def box27686_27_gram645 : Tree 12 := .close 39 0x529692a39573a953956296525371962192a0a94075a392a390a39573a273527391732173537140313270a94097409140961061a575a390a3a983a073a6539143635275a1a471a371537143717031
private theorem box27686_27_gram645_checked : box27686_27_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram643_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram645_run (by decide +kernel)

def box27686_27_gram643 : Tree 12 := .split 19 0x7632635260525031b398b7948793b78398735273537132709740632087a375a390a353717031 1 7 (-101651607059011) box27686_27_gram644 box27686_27_gram645
private theorem box27686_27_gram643_checked : box27686_27_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram641_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram643_run box27686_27_gram643_left_eq box27686_27_gram643_right_eq box27686_27_gram644_checked box27686_27_gram645_checked

def box27686_27_gram641 : Tree 12 := .split 6 0x60525031a041527375a1a471 3 7 (-20688045019044) box27686_27_gram642 box27686_27_gram643
private theorem box27686_27_gram641_checked : box27686_27_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram640_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram641_run box27686_27_gram641_left_eq box27686_27_gram641_right_eq box27686_27_gram642_checked box27686_27_gram643_checked

private def box27686_27_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram640_right.bind (run row27686Orientation.signs 32 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675b265b06592a390a3b573a2735273217360a2635260527632ba815041503132a0a9409740b7a8b193b783a2735273a6536352ba815471537132a091406320b39875a390a3b193b08398739573a27352739173605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a973a27352738073507375a1a471a371a031))).map Grid.toRows)
private def box27686_27_gram646_run0 : Option (Grid 12) := box27686_27_gram646_run0Rows.map Grid.ofRows
private theorem box27686_27_gram646_run0_eq : (box27686_27_gram640_right.bind (run row27686Orientation.signs 32 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675b265b06592a390a3b573a2735273217360a2635260527632ba815041503132a0a9409740b7a8b193b783a2735273a6536352ba815471537132a091406320b39875a390a3b193b08398739573a27352739173605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a973a27352738073507375a1a471a371a031)) = box27686_27_gram646_run0 := by decide +kernel

private def box27686_27_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram646_run0.bind (run row27686Orientation.signs 32 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675b265b06592a390a3b573a2735273217360a2635260527632ba815041503132a0a9409740b7a8b193b783a2735273a6536352ba815471537132a091406320b398))).map Grid.toRows)
private def box27686_27_gram646_run32 : Option (Grid 12) := box27686_27_gram646_run32Rows.map Grid.ofRows
private theorem box27686_27_gram646_run32_eq : (box27686_27_gram646_run0.bind (run row27686Orientation.signs 32 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675b265b06592a390a3b573a2735273217360a2635260527632ba815041503132a0a9409740b7a8b193b783a2735273a6536352ba815471537132a091406320b398)) = box27686_27_gram646_run32 := by decide +kernel

private def box27686_27_gram646_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram646_run32.bind (run row27686Orientation.signs 32 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675))).map Grid.toRows)
private def box27686_27_gram646_run64 : Option (Grid 12) := box27686_27_gram646_run64Rows.map Grid.ofRows
private theorem box27686_27_gram646_run64_eq : (box27686_27_gram646_run32.bind (run row27686Orientation.signs 32 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675)) = box27686_27_gram646_run64 := by decide +kernel

private def box27686_27_gram646_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram646_run64.bind (run row27686Orientation.signs 22 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652))).map Grid.toRows)
private def box27686_27_gram646_run96 : Option (Grid 12) := box27686_27_gram646_run96Rows.map Grid.ofRows
private theorem box27686_27_gram646_run96_eq : (box27686_27_gram646_run64.bind (run row27686Orientation.signs 22 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652)) = box27686_27_gram646_run96 := by decide +kernel

private theorem box27686_27_gram646_run : box27686_27_gram640_right.bind (run row27686Orientation.signs 118 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675b265b06592a390a3b573a2735273217360a2635260527632ba815041503132a0a9409740b7a8b193b783a2735273a6536352ba815471537132a091406320b39875a390a3b193b08398739573a27352739173605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a973a27352738073507375a1a471a371a031) = box27686_27_gram646_run96 :=
  run_from_eq row27686Orientation.signs 32 86 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675b265b06592a390a3b573a2735273217360a2635260527632ba815041503132a0a9409740b7a8b193b783a2735273a6536352ba815471537132a091406320b39875a390a3b193b08398739573a27352739173605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a973a27352738073507375a1a471a371a031 box27686_27_gram646_run0_eq (run_from_eq row27686Orientation.signs 32 54 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675b265b06592a390a3b573a2735273217360a2635260527632ba815041503132a0a9409740b7a8b193b783a2735273a6536352ba815471537132a091406320b398 box27686_27_gram646_run32_eq (run_from_eq row27686Orientation.signs 32 22 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675 box27686_27_gram646_run64_eq (box27686_27_gram646_run96_eq)))

def box27686_27_gram646 : Tree 12 := .close 118 0x769396737653635276327532974132a063b996b8529691a5b375917492a3b573a2735273a9539753b7929652862192a032a086b9b7a895b661a5b26592a321a390a39673b573a273827352732173a653b7927692635276326371962196a092a032a0ba90a940b7a861a5a675b265b06592a390a3b573a2735273217360a2635260527632ba815041503132a0a9409740b7a8b193b783a2735273a6536352ba815471537132a091406320b39875a390a3b193b08398739573a27352739173605287a15371a03132a0a94097409140b3a887a381a390a380a3a983a973a27352738073507375a1a471a371a031
private theorem box27686_27_gram646_checked : box27686_27_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram646_run (by decide +kernel)

def box27686_27_gram640 : Tree 12 := .split 30 0xb398987387939840974090a380a3849384719741a04140313270a940984087a380a38493a983a07380739853954387a1a4715471a371537143717031 1 10 (151925859858502) box27686_27_gram641 box27686_27_gram646
private theorem box27686_27_gram640_checked : box27686_27_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram640_run box27686_27_gram640_left_eq box27686_27_gram640_right_eq box27686_27_gram641_checked box27686_27_gram646_checked

def box27686_27_gram632 : Tree 12 := .split 3 0x75a3a3715371 1 7 (-107299416468304) box27686_27_gram633 box27686_27_gram640
theorem box27686_27_gram632_checked : box27686_27_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram631_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram632_run box27686_27_gram632_left_eq box27686_27_gram632_right_eq box27686_27_gram633_checked box27686_27_gram640_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
