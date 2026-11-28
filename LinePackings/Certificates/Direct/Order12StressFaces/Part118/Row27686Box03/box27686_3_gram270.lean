module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram210_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a351))).map Grid.toRows)
private def box27686_3_gram270_run0 : Option (Grid 12) := box27686_3_gram270_run0Rows.map Grid.ofRows
private theorem box27686_3_gram270_run0_eq : (box27686_3_gram210_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a351)) = box27686_3_gram270_run0 := by decide +kernel

private theorem box27686_3_gram270_run : box27686_3_gram210_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a351) = box27686_3_gram270_run0 :=
  box27686_3_gram270_run0_eq

private def box27686_3_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram270_run0 0 0 3 7 (-13577571635840) false).map Grid.toRows)
private def box27686_3_gram270_left : Option (Grid 12) := box27686_3_gram270_leftRows.map Grid.ofRows
private theorem box27686_3_gram270_left_eq : splitChild? row27686Orientation.signs box27686_3_gram270_run0 0 0 3 7 (-13577571635840) false = box27686_3_gram270_left := by decide +kernel

private def box27686_3_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram270_run0 0 0 3 7 (-13577571635840) true).map Grid.toRows)
private def box27686_3_gram270_right : Option (Grid 12) := box27686_3_gram270_rightRows.map Grid.ofRows
private theorem box27686_3_gram270_right_eq : splitChild? row27686Orientation.signs box27686_3_gram270_run0 0 0 3 7 (-13577571635840) true = box27686_3_gram270_right := by decide +kernel

private def box27686_3_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram270_left.bind (run row27686Orientation.signs 13 0x40313270923075a391437032a37143719541a0317031437571a3))).map Grid.toRows)
private def box27686_3_gram271_run0 : Option (Grid 12) := box27686_3_gram271_run0Rows.map Grid.ofRows
private theorem box27686_3_gram271_run0_eq : (box27686_3_gram270_left.bind (run row27686Orientation.signs 13 0x40313270923075a391437032a37143719541a0317031437571a3)) = box27686_3_gram271_run0 := by decide +kernel

private theorem box27686_3_gram271_run : box27686_3_gram270_left.bind (run row27686Orientation.signs 13 0x40313270923075a391437032a37143719541a0317031437571a3) = box27686_3_gram271_run0 :=
  box27686_3_gram271_run0_eq

private def box27686_3_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram271_run0 0 0 1 7 (-88829817641830) false).map Grid.toRows)
private def box27686_3_gram271_left : Option (Grid 12) := box27686_3_gram271_leftRows.map Grid.ofRows
private theorem box27686_3_gram271_left_eq : splitChild? row27686Orientation.signs box27686_3_gram271_run0 0 0 1 7 (-88829817641830) false = box27686_3_gram271_left := by decide +kernel

private def box27686_3_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram271_run0 0 0 1 7 (-88829817641830) true).map Grid.toRows)
private def box27686_3_gram271_right : Option (Grid 12) := box27686_3_gram271_rightRows.map Grid.ofRows
private theorem box27686_3_gram271_right_eq : splitChild? row27686Orientation.signs box27686_3_gram271_run0 0 0 1 7 (-88829817641830) true = box27686_3_gram271_right := by decide +kernel

private def box27686_3_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram271_left.bind (run row27686Orientation.signs 17 0xb39898739740987170314031974087a3a1739143a371537143719741734197317031))).map Grid.toRows)
private def box27686_3_gram272_run0 : Option (Grid 12) := box27686_3_gram272_run0Rows.map Grid.ofRows
private theorem box27686_3_gram272_run0_eq : (box27686_3_gram271_left.bind (run row27686Orientation.signs 17 0xb39898739740987170314031974087a3a1739143a371537143719741734197317031)) = box27686_3_gram272_run0 := by decide +kernel

private theorem box27686_3_gram272_run : box27686_3_gram271_left.bind (run row27686Orientation.signs 17 0xb39898739740987170314031974087a3a1739143a371537143719741734197317031) = box27686_3_gram272_run0 :=
  box27686_3_gram272_run0_eq

private def box27686_3_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram272_run0 0 0 1 10 (173695921216920) false).map Grid.toRows)
private def box27686_3_gram272_left : Option (Grid 12) := box27686_3_gram272_leftRows.map Grid.ofRows
private theorem box27686_3_gram272_left_eq : splitChild? row27686Orientation.signs box27686_3_gram272_run0 0 0 1 10 (173695921216920) false = box27686_3_gram272_left := by decide +kernel

private def box27686_3_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram272_run0 0 0 1 10 (173695921216920) true).map Grid.toRows)
private def box27686_3_gram272_right : Option (Grid 12) := box27686_3_gram272_rightRows.map Grid.ofRows
private theorem box27686_3_gram272_right_eq : splitChild? row27686Orientation.signs box27686_3_gram272_run0 0 0 1 10 (173695921216920) true = box27686_3_gram272_right := by decide +kernel

private theorem box27686_3_gram273_run : box27686_3_gram272_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram272_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram272_left

private def box27686_3_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram272_left 0 0 1 7 (-99350819967622) false).map Grid.toRows)
private def box27686_3_gram273_left : Option (Grid 12) := box27686_3_gram273_leftRows.map Grid.ofRows
private theorem box27686_3_gram273_left_eq : splitChild? row27686Orientation.signs box27686_3_gram272_left 0 0 1 7 (-99350819967622) false = box27686_3_gram273_left := by decide +kernel

private def box27686_3_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram272_left 0 0 1 7 (-99350819967622) true).map Grid.toRows)
private def box27686_3_gram273_right : Option (Grid 12) := box27686_3_gram273_rightRows.map Grid.ofRows
private theorem box27686_3_gram273_right_eq : splitChild? row27686Orientation.signs box27686_3_gram272_left 0 0 1 7 (-99350819967622) true = box27686_3_gram273_right := by decide +kernel

private def box27686_3_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram273_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273b78187413270b398b79475a38493b19397839873a37173417031))).map Grid.toRows)
private def box27686_3_gram274_run0 : Option (Grid 12) := box27686_3_gram274_run0Rows.map Grid.ofRows
private theorem box27686_3_gram274_run0_eq : (box27686_3_gram273_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273b78187413270b398b79475a38493b19397839873a37173417031)) = box27686_3_gram274_run0 := by decide +kernel

private theorem box27686_3_gram274_run : box27686_3_gram273_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a2735273b78187413270b398b79475a38493b19397839873a37173417031) = box27686_3_gram274_run0 :=
  box27686_3_gram274_run0_eq

def box27686_3_gram274 : Tree 12 := .close 18 0x52b6b2a3b573a2735273b78187413270b398b79475a38493b19397839873a37173417031
private theorem box27686_3_gram274_checked : box27686_3_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram274_run (by decide +kernel)

private def box27686_3_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram273_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b398b79475a3b7839873a371537173417031))).map Grid.toRows)
private def box27686_3_gram275_run0 : Option (Grid 12) := box27686_3_gram275_run0Rows.map Grid.ofRows
private theorem box27686_3_gram275_run0_eq : (box27686_3_gram273_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b398b79475a3b7839873a371537173417031)) = box27686_3_gram275_run0 := by decide +kernel

private theorem box27686_3_gram275_run : box27686_3_gram273_right.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a27352733270b398b79475a3b7839873a371537173417031) = box27686_3_gram275_run0 :=
  box27686_3_gram275_run0_eq

def box27686_3_gram275 : Tree 12 := .close 15 0x52b6b2a3b573a27352733270b398b79475a3b7839873a371537173417031
private theorem box27686_3_gram275_checked : box27686_3_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram275_run (by decide +kernel)

def box27686_3_gram273 : Tree 12 := .split 0 0x0 1 7 (-99350819967622) box27686_3_gram274 box27686_3_gram275
private theorem box27686_3_gram273_checked : box27686_3_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram273_run box27686_3_gram273_left_eq box27686_3_gram273_right_eq box27686_3_gram274_checked box27686_3_gram275_checked

private def box27686_3_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram272_right.bind (run row27686Orientation.signs 32 0xb795b78585b4b58487a385a375a3b793b49384938573954384715471a37153714371874173419740b39881a7b375b79497a387a375a371a370a38493a983b783987387a173a1a371a031))).map Grid.toRows)
private def box27686_3_gram276_run0 : Option (Grid 12) := box27686_3_gram276_run0Rows.map Grid.ofRows
private theorem box27686_3_gram276_run0_eq : (box27686_3_gram272_right.bind (run row27686Orientation.signs 32 0xb795b78585b4b58487a385a375a3b793b49384938573954384715471a37153714371874173419740b39881a7b375b79497a387a375a371a370a38493a983b783987387a173a1a371a031)) = box27686_3_gram276_run0 := by decide +kernel

private def box27686_3_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram276_run0.bind (run row27686Orientation.signs 5 0xb795b78585b4b58487a3))).map Grid.toRows)
private def box27686_3_gram276_run32 : Option (Grid 12) := box27686_3_gram276_run32Rows.map Grid.ofRows
private theorem box27686_3_gram276_run32_eq : (box27686_3_gram276_run0.bind (run row27686Orientation.signs 5 0xb795b78585b4b58487a3)) = box27686_3_gram276_run32 := by decide +kernel

private theorem box27686_3_gram276_run : box27686_3_gram272_right.bind (run row27686Orientation.signs 37 0xb795b78585b4b58487a385a375a3b793b49384938573954384715471a37153714371874173419740b39881a7b375b79497a387a375a371a370a38493a983b783987387a173a1a371a031) = box27686_3_gram276_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb795b78585b4b58487a385a375a3b793b49384938573954384715471a37153714371874173419740b39881a7b375b79497a387a375a371a370a38493a983b783987387a173a1a371a031 box27686_3_gram276_run0_eq (box27686_3_gram276_run32_eq)

def box27686_3_gram276 : Tree 12 := .close 37 0xb795b78585b4b58487a385a375a3b793b49384938573954384715471a37153714371874173419740b39881a7b375b79497a387a375a371a370a38493a983b783987387a173a1a371a031
private theorem box27686_3_gram276_checked : box27686_3_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram272_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram276_run (by decide +kernel)

def box27686_3_gram272 : Tree 12 := .split 17 0xb39898739740987170314031974087a3a1739143a371537143719741734197317031 1 10 (173695921216920) box27686_3_gram273 box27686_3_gram276
private theorem box27686_3_gram272_checked : box27686_3_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram271_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram272_run box27686_3_gram272_left_eq box27686_3_gram272_right_eq box27686_3_gram273_checked box27686_3_gram276_checked

private def box27686_3_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram271_right.bind (run row27686Orientation.signs 32 0x926595629652967195b6617592a3a973b5739573a2735273b792769296a0a94097403210b398b79492a390a3a9739873a2732173615260527032973132a0a94098409740914021309810321090a380a350a3a27352732173a073703287a18091a47184719741a9318431a03170315031403132a0914021303210a67587a375a3a983a273a1732173a0739143a3715371437173417031))).map Grid.toRows)
private def box27686_3_gram277_run0 : Option (Grid 12) := box27686_3_gram277_run0Rows.map Grid.ofRows
private theorem box27686_3_gram277_run0_eq : (box27686_3_gram271_right.bind (run row27686Orientation.signs 32 0x926595629652967195b6617592a3a973b5739573a2735273b792769296a0a94097403210b398b79492a390a3a9739873a2732173615260527032973132a0a94098409740914021309810321090a380a350a3a27352732173a073703287a18091a47184719741a9318431a03170315031403132a0914021303210a67587a375a3a983a273a1732173a0739143a3715371437173417031)) = box27686_3_gram277_run0 := by decide +kernel

private def box27686_3_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram277_run0.bind (run row27686Orientation.signs 32 0x926595629652967195b6617592a3a973b5739573a2735273b792769296a0a94097403210b398b79492a390a3a9739873a2732173615260527032973132a0a94098409740914021309810321090a380a350a3a2735273))).map Grid.toRows)
private def box27686_3_gram277_run32 : Option (Grid 12) := box27686_3_gram277_run32Rows.map Grid.ofRows
private theorem box27686_3_gram277_run32_eq : (box27686_3_gram277_run0.bind (run row27686Orientation.signs 32 0x926595629652967195b6617592a3a973b5739573a2735273b792769296a0a94097403210b398b79492a390a3a9739873a2732173615260527032973132a0a94098409740914021309810321090a380a350a3a2735273)) = box27686_3_gram277_run32 := by decide +kernel

private def box27686_3_gram277_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram277_run32.bind (run row27686Orientation.signs 11 0x926595629652967195b6617592a3a973b5739573a273))).map Grid.toRows)
private def box27686_3_gram277_run64 : Option (Grid 12) := box27686_3_gram277_run64Rows.map Grid.ofRows
private theorem box27686_3_gram277_run64_eq : (box27686_3_gram277_run32.bind (run row27686Orientation.signs 11 0x926595629652967195b6617592a3a973b5739573a273)) = box27686_3_gram277_run64 := by decide +kernel

private theorem box27686_3_gram277_run : box27686_3_gram271_right.bind (run row27686Orientation.signs 75 0x926595629652967195b6617592a3a973b5739573a2735273b792769296a0a94097403210b398b79492a390a3a9739873a2732173615260527032973132a0a94098409740914021309810321090a380a350a3a27352732173a073703287a18091a47184719741a9318431a03170315031403132a0914021303210a67587a375a3a983a273a1732173a0739143a3715371437173417031) = box27686_3_gram277_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x926595629652967195b6617592a3a973b5739573a2735273b792769296a0a94097403210b398b79492a390a3a9739873a2732173615260527032973132a0a94098409740914021309810321090a380a350a3a27352732173a073703287a18091a47184719741a9318431a03170315031403132a0914021303210a67587a375a3a983a273a1732173a0739143a3715371437173417031 box27686_3_gram277_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x926595629652967195b6617592a3a973b5739573a2735273b792769296a0a94097403210b398b79492a390a3a9739873a2732173615260527032973132a0a94098409740914021309810321090a380a350a3a2735273 box27686_3_gram277_run32_eq (box27686_3_gram277_run64_eq))

def box27686_3_gram277 : Tree 12 := .close 75 0x926595629652967195b6617592a3a973b5739573a2735273b792769296a0a94097403210b398b79492a390a3a9739873a2732173615260527032973132a0a94098409740914021309810321090a380a350a3a27352732173a073703287a18091a47184719741a9318431a03170315031403132a0914021303210a67587a375a3a983a273a1732173a0739143a3715371437173417031
private theorem box27686_3_gram277_checked : box27686_3_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram277_run (by decide +kernel)

def box27686_3_gram271 : Tree 12 := .split 13 0x40313270923075a391437032a37143719541a0317031437571a3 1 7 (-88829817641830) box27686_3_gram272 box27686_3_gram277
private theorem box27686_3_gram271_checked : box27686_3_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram270_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram271_run box27686_3_gram271_left_eq box27686_3_gram271_right_eq box27686_3_gram272_checked box27686_3_gram277_checked

private def box27686_3_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram270_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931))).map Grid.toRows)
private def box27686_3_gram278_run0 : Option (Grid 12) := box27686_3_gram278_run0Rows.map Grid.ofRows
private theorem box27686_3_gram278_run0_eq : (box27686_3_gram270_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931)) = box27686_3_gram278_run0 := by decide +kernel

private theorem box27686_3_gram278_run : box27686_3_gram270_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931) = box27686_3_gram278_run0 :=
  box27686_3_gram278_run0_eq

private def box27686_3_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram278_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram278_left : Option (Grid 12) := box27686_3_gram278_leftRows.map Grid.ofRows
private theorem box27686_3_gram278_left_eq : splitChild? row27686Orientation.signs box27686_3_gram278_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram278_left := by decide +kernel

private def box27686_3_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram278_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram278_right : Option (Grid 12) := box27686_3_gram278_rightRows.map Grid.ofRows
private theorem box27686_3_gram278_right_eq : splitChild? row27686Orientation.signs box27686_3_gram278_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram278_right := by decide +kernel

private def box27686_3_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram278_left.bind (run row27686Orientation.signs 4 0x9831a17391434371))).map Grid.toRows)
private def box27686_3_gram279_run0 : Option (Grid 12) := box27686_3_gram279_run0Rows.map Grid.ofRows
private theorem box27686_3_gram279_run0_eq : (box27686_3_gram278_left.bind (run row27686Orientation.signs 4 0x9831a17391434371)) = box27686_3_gram279_run0 := by decide +kernel

private theorem box27686_3_gram279_run : box27686_3_gram278_left.bind (run row27686Orientation.signs 4 0x9831a17391434371) = box27686_3_gram279_run0 :=
  box27686_3_gram279_run0_eq

private def box27686_3_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram279_run0 0 0 1 10 (177877416543165) false).map Grid.toRows)
private def box27686_3_gram279_left : Option (Grid 12) := box27686_3_gram279_leftRows.map Grid.ofRows
private theorem box27686_3_gram279_left_eq : splitChild? row27686Orientation.signs box27686_3_gram279_run0 0 0 1 10 (177877416543165) false = box27686_3_gram279_left := by decide +kernel

private def box27686_3_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram279_run0 0 0 1 10 (177877416543165) true).map Grid.toRows)
private def box27686_3_gram279_right : Option (Grid 12) := box27686_3_gram279_rightRows.map Grid.ofRows
private theorem box27686_3_gram279_right_eq : splitChild? row27686Orientation.signs box27686_3_gram279_run0 0 0 1 10 (177877416543165) true = box27686_3_gram279_right := by decide +kernel

private def box27686_3_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram279_left.bind (run row27686Orientation.signs 2 0x87a1a471))).map Grid.toRows)
private def box27686_3_gram280_run0 : Option (Grid 12) := box27686_3_gram280_run0Rows.map Grid.ofRows
private theorem box27686_3_gram280_run0_eq : (box27686_3_gram279_left.bind (run row27686Orientation.signs 2 0x87a1a471)) = box27686_3_gram280_run0 := by decide +kernel

private theorem box27686_3_gram280_run : box27686_3_gram279_left.bind (run row27686Orientation.signs 2 0x87a1a471) = box27686_3_gram280_run0 :=
  box27686_3_gram280_run0_eq

private def box27686_3_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram280_run0 0 0 3 7 (-1460664603161) false).map Grid.toRows)
private def box27686_3_gram280_left : Option (Grid 12) := box27686_3_gram280_leftRows.map Grid.ofRows
private theorem box27686_3_gram280_left_eq : splitChild? row27686Orientation.signs box27686_3_gram280_run0 0 0 3 7 (-1460664603161) false = box27686_3_gram280_left := by decide +kernel

private def box27686_3_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram280_run0 0 0 3 7 (-1460664603161) true).map Grid.toRows)
private def box27686_3_gram280_right : Option (Grid 12) := box27686_3_gram280_rightRows.map Grid.ofRows
private theorem box27686_3_gram280_right_eq : splitChild? row27686Orientation.signs box27686_3_gram280_run0 0 0 3 7 (-1460664603161) true = box27686_3_gram280_right := by decide +kernel

private def box27686_3_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram280_left.bind (run row27686Orientation.signs 13 0x984080a38493809184719741a041403184a787a39143a3714371))).map Grid.toRows)
private def box27686_3_gram281_run0 : Option (Grid 12) := box27686_3_gram281_run0Rows.map Grid.ofRows
private theorem box27686_3_gram281_run0_eq : (box27686_3_gram280_left.bind (run row27686Orientation.signs 13 0x984080a38493809184719741a041403184a787a39143a3714371)) = box27686_3_gram281_run0 := by decide +kernel

private theorem box27686_3_gram281_run : box27686_3_gram280_left.bind (run row27686Orientation.signs 13 0x984080a38493809184719741a041403184a787a39143a3714371) = box27686_3_gram281_run0 :=
  box27686_3_gram281_run0_eq

private def box27686_3_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram281_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram281_left : Option (Grid 12) := box27686_3_gram281_leftRows.map Grid.ofRows
private theorem box27686_3_gram281_left_eq : splitChild? row27686Orientation.signs box27686_3_gram281_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram281_left := by decide +kernel

private def box27686_3_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram281_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram281_right : Option (Grid 12) := box27686_3_gram281_rightRows.map Grid.ofRows
private theorem box27686_3_gram281_right_eq : splitChild? row27686Orientation.signs box27686_3_gram281_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram281_right := by decide +kernel

private def box27686_3_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram281_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974084937031))).map Grid.toRows)
private def box27686_3_gram282_run0 : Option (Grid 12) := box27686_3_gram282_run0Rows.map Grid.ofRows
private theorem box27686_3_gram282_run0_eq : (box27686_3_gram281_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974084937031)) = box27686_3_gram282_run0 := by decide +kernel

private theorem box27686_3_gram282_run : box27686_3_gram281_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974084937031) = box27686_3_gram282_run0 :=
  box27686_3_gram282_run0_eq

def box27686_3_gram282 : Tree 12 := .close 16 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974084937031
private theorem box27686_3_gram282_checked : box27686_3_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram281_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram282_run (by decide +kernel)

private def box27686_3_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram281_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a27352733210b398b79475a3b783978398732173537187413270974087a375a38493a3717031))).map Grid.toRows)
private def box27686_3_gram283_run0 : Option (Grid 12) := box27686_3_gram283_run0Rows.map Grid.ofRows
private theorem box27686_3_gram283_run0_eq : (box27686_3_gram281_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a27352733210b398b79475a3b783978398732173537187413270974087a375a38493a3717031)) = box27686_3_gram283_run0 := by decide +kernel

private theorem box27686_3_gram283_run : box27686_3_gram281_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a27352733210b398b79475a3b783978398732173537187413270974087a375a38493a3717031) = box27686_3_gram283_run0 :=
  box27686_3_gram283_run0_eq

def box27686_3_gram283 : Tree 12 := .close 22 0x52b6b2a3b573a27352733210b398b79475a3b783978398732173537187413270974087a375a38493a3717031
private theorem box27686_3_gram283_checked : box27686_3_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram281_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram283_run (by decide +kernel)

def box27686_3_gram281 : Tree 12 := .split 13 0x984080a38493809184719741a041403184a787a39143a3714371 1 7 (-98039955711044) box27686_3_gram282 box27686_3_gram283
private theorem box27686_3_gram281_checked : box27686_3_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram281_run box27686_3_gram281_left_eq box27686_3_gram281_right_eq box27686_3_gram282_checked box27686_3_gram283_checked

private def box27686_3_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram280_right.bind (run row27686Orientation.signs 6 0x98408493807384a787a37031))).map Grid.toRows)
private def box27686_3_gram284_run0 : Option (Grid 12) := box27686_3_gram284_run0Rows.map Grid.ofRows
private theorem box27686_3_gram284_run0_eq : (box27686_3_gram280_right.bind (run row27686Orientation.signs 6 0x98408493807384a787a37031)) = box27686_3_gram284_run0 := by decide +kernel

private theorem box27686_3_gram284_run : box27686_3_gram280_right.bind (run row27686Orientation.signs 6 0x98408493807384a787a37031) = box27686_3_gram284_run0 :=
  box27686_3_gram284_run0_eq

private def box27686_3_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram284_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram284_left : Option (Grid 12) := box27686_3_gram284_leftRows.map Grid.ofRows
private theorem box27686_3_gram284_left_eq : splitChild? row27686Orientation.signs box27686_3_gram284_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram284_left := by decide +kernel

private def box27686_3_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram284_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram284_right : Option (Grid 12) := box27686_3_gram284_rightRows.map Grid.ofRows
private theorem box27686_3_gram284_right_eq : splitChild? row27686Orientation.signs box27686_3_gram284_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram284_right := by decide +kernel

private def box27686_3_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram284_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba32b398b265b7839873b573b7819740b398b794879397839873a2735273403132709840974087a375a38493b1938471a371437197417031))).map Grid.toRows)
private def box27686_3_gram285_run0 : Option (Grid 12) := box27686_3_gram285_run0Rows.map Grid.ofRows
private theorem box27686_3_gram285_run0_eq : (box27686_3_gram284_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba32b398b265b7839873b573b7819740b398b794879397839873a2735273403132709840974087a375a38493b1938471a371437197417031)) = box27686_3_gram285_run0 := by decide +kernel

private theorem box27686_3_gram285_run : box27686_3_gram284_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573ba32b398b265b7839873b573b7819740b398b794879397839873a2735273403132709840974087a375a38493b1938471a371437197417031) = box27686_3_gram285_run0 :=
  box27686_3_gram285_run0_eq

def box27686_3_gram285 : Tree 12 := .close 31 0x52b6b2a3b573ba32b398b265b7839873b573b7819740b398b794879397839873a2735273403132709840974087a375a38493b1938471a371437197417031
private theorem box27686_3_gram285_checked : box27686_3_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram284_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram285_run (by decide +kernel)

private def box27686_3_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram284_right.bind (run row27686Orientation.signs 32 0x70627691609160a996b861a5a651a621862186b996b861a582739173a621862196a0a9409740961061a590a3879398732173a6536352605282a1a051503132a0a94097409140a27382735273217363725371a051403132709840a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_3_gram286_run0 : Option (Grid 12) := box27686_3_gram286_run0Rows.map Grid.ofRows
private theorem box27686_3_gram286_run0_eq : (box27686_3_gram284_right.bind (run row27686Orientation.signs 32 0x70627691609160a996b861a5a651a621862186b996b861a582739173a621862196a0a9409740961061a590a3879398732173a6536352605282a1a051503132a0a94097409140a27382735273217363725371a051403132709840a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031)) = box27686_3_gram286_run0 := by decide +kernel

private def box27686_3_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram286_run0.bind (run row27686Orientation.signs 29 0x70627691609160a996b861a5a651a621862186b996b861a582739173a621862196a0a9409740961061a590a3879398732173a6536352605282a1))).map Grid.toRows)
private def box27686_3_gram286_run32 : Option (Grid 12) := box27686_3_gram286_run32Rows.map Grid.ofRows
private theorem box27686_3_gram286_run32_eq : (box27686_3_gram286_run0.bind (run row27686Orientation.signs 29 0x70627691609160a996b861a5a651a621862186b996b861a582739173a621862196a0a9409740961061a590a3879398732173a6536352605282a1)) = box27686_3_gram286_run32 := by decide +kernel

private theorem box27686_3_gram286_run : box27686_3_gram284_right.bind (run row27686Orientation.signs 61 0x70627691609160a996b861a5a651a621862186b996b861a582739173a621862196a0a9409740961061a590a3879398732173a6536352605282a1a051503132a0a94097409140a27382735273217363725371a051403132709840a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031) = box27686_3_gram286_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x70627691609160a996b861a5a651a621862186b996b861a582739173a621862196a0a9409740961061a590a3879398732173a6536352605282a1a051503132a0a94097409140a27382735273217363725371a051403132709840a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031 box27686_3_gram286_run0_eq (box27686_3_gram286_run32_eq)

def box27686_3_gram286 : Tree 12 := .close 61 0x70627691609160a996b861a5a651a621862186b996b861a582739173a621862196a0a9409740961061a590a3879398732173a6536352605282a1a051503132a0a94097409140a27382735273217363725371a051403132709840a67587a375a38493a983a0738073507375a1a4718471a3715371437197417031
private theorem box27686_3_gram286_checked : box27686_3_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram286_run (by decide +kernel)

def box27686_3_gram284 : Tree 12 := .split 6 0x98408493807384a787a37031 1 7 (-98039955711044) box27686_3_gram285 box27686_3_gram286
private theorem box27686_3_gram284_checked : box27686_3_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram280_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram284_run box27686_3_gram284_left_eq box27686_3_gram284_right_eq box27686_3_gram285_checked box27686_3_gram286_checked

def box27686_3_gram280 : Tree 12 := .split 2 0x87a1a471 3 7 (-1460664603161) box27686_3_gram281 box27686_3_gram284
private theorem box27686_3_gram280_checked : box27686_3_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram279_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram280_run box27686_3_gram280_left_eq box27686_3_gram280_right_eq box27686_3_gram281_checked box27686_3_gram284_checked

private def box27686_3_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram279_right.bind (run row27686Orientation.signs 32 0x43b943a7b485b37575a38493b783b573857387a185a173a1a471847154715371a3419810b375b79497a387a375a381a371a380a38493a983b783a173914387a173a1a471a371437171a3a17373a1a371a931a031))).map Grid.toRows)
private def box27686_3_gram287_run0 : Option (Grid 12) := box27686_3_gram287_run0Rows.map Grid.ofRows
private theorem box27686_3_gram287_run0_eq : (box27686_3_gram279_right.bind (run row27686Orientation.signs 32 0x43b943a7b485b37575a38493b783b573857387a185a173a1a471847154715371a3419810b375b79497a387a375a381a371a380a38493a983b783a173914387a173a1a471a371437171a3a17373a1a371a931a031)) = box27686_3_gram287_run0 := by decide +kernel

private def box27686_3_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram287_run0.bind (run row27686Orientation.signs 10 0x43b943a7b485b37575a38493b783b573857387a1))).map Grid.toRows)
private def box27686_3_gram287_run32 : Option (Grid 12) := box27686_3_gram287_run32Rows.map Grid.ofRows
private theorem box27686_3_gram287_run32_eq : (box27686_3_gram287_run0.bind (run row27686Orientation.signs 10 0x43b943a7b485b37575a38493b783b573857387a1)) = box27686_3_gram287_run32 := by decide +kernel

private theorem box27686_3_gram287_run : box27686_3_gram279_right.bind (run row27686Orientation.signs 42 0x43b943a7b485b37575a38493b783b573857387a185a173a1a471847154715371a3419810b375b79497a387a375a381a371a380a38493a983b783a173914387a173a1a471a371437171a3a17373a1a371a931a031) = box27686_3_gram287_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x43b943a7b485b37575a38493b783b573857387a185a173a1a471847154715371a3419810b375b79497a387a375a381a371a380a38493a983b783a173914387a173a1a471a371437171a3a17373a1a371a931a031 box27686_3_gram287_run0_eq (box27686_3_gram287_run32_eq)

def box27686_3_gram287 : Tree 12 := .close 42 0x43b943a7b485b37575a38493b783b573857387a185a173a1a471847154715371a3419810b375b79497a387a375a381a371a380a38493a983b783a173914387a173a1a471a371437171a3a17373a1a371a931a031
private theorem box27686_3_gram287_checked : box27686_3_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram279_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram287_run (by decide +kernel)

def box27686_3_gram279 : Tree 12 := .split 4 0x9831a17391434371 1 10 (177877416543165) box27686_3_gram280 box27686_3_gram287
private theorem box27686_3_gram279_checked : box27686_3_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram278_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram279_run box27686_3_gram279_left_eq box27686_3_gram279_right_eq box27686_3_gram280_checked box27686_3_gram287_checked

private def box27686_3_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram278_right.bind (run row27686Orientation.signs 32 0x61a5a27382732173a653635282a12130321052732173213032102173213032102173213032102130632032106052527321735073503140313270923087a375a3a1739143a371537143717031))).map Grid.toRows)
private def box27686_3_gram288_run0 : Option (Grid 12) := box27686_3_gram288_run0Rows.map Grid.ofRows
private theorem box27686_3_gram288_run0_eq : (box27686_3_gram278_right.bind (run row27686Orientation.signs 32 0x61a5a27382732173a653635282a12130321052732173213032102173213032102173213032102130632032106052527321735073503140313270923087a375a3a1739143a371537143717031)) = box27686_3_gram288_run0 := by decide +kernel

private def box27686_3_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram288_run0.bind (run row27686Orientation.signs 6 0x61a5a27382732173a6536352))).map Grid.toRows)
private def box27686_3_gram288_run32 : Option (Grid 12) := box27686_3_gram288_run32Rows.map Grid.ofRows
private theorem box27686_3_gram288_run32_eq : (box27686_3_gram288_run0.bind (run row27686Orientation.signs 6 0x61a5a27382732173a6536352)) = box27686_3_gram288_run32 := by decide +kernel

private theorem box27686_3_gram288_run : box27686_3_gram278_right.bind (run row27686Orientation.signs 38 0x61a5a27382732173a653635282a12130321052732173213032102173213032102173213032102130632032106052527321735073503140313270923087a375a3a1739143a371537143717031) = box27686_3_gram288_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a27382732173a653635282a12130321052732173213032102173213032102173213032102130632032106052527321735073503140313270923087a375a3a1739143a371537143717031 box27686_3_gram288_run0_eq (box27686_3_gram288_run32_eq)

private def box27686_3_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram288_run32 0 0 1 10 (171877007262406) false).map Grid.toRows)
private def box27686_3_gram288_left : Option (Grid 12) := box27686_3_gram288_leftRows.map Grid.ofRows
private theorem box27686_3_gram288_left_eq : splitChild? row27686Orientation.signs box27686_3_gram288_run32 0 0 1 10 (171877007262406) false = box27686_3_gram288_left := by decide +kernel

private def box27686_3_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram288_run32 0 0 1 10 (171877007262406) true).map Grid.toRows)
private def box27686_3_gram288_right : Option (Grid 12) := box27686_3_gram288_rightRows.map Grid.ofRows
private theorem box27686_3_gram288_right_eq : splitChild? row27686Orientation.signs box27686_3_gram288_run32 0 0 1 10 (171877007262406) true = box27686_3_gram288_right := by decide +kernel

private def box27686_3_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram288_left.bind (run row27686Orientation.signs 32 0x321061a5849360527032a651a94098402130321061a590a380a384935273217382a18471a651a0515041a031a621a94098402130321061a587a375a380a38493a273217384715471a651a341a031a62198402130321084a761a5a67580a32173807387a1a471a051a62121303210))).map Grid.toRows)
private def box27686_3_gram289_run0 : Option (Grid 12) := box27686_3_gram289_run0Rows.map Grid.ofRows
private theorem box27686_3_gram289_run0_eq : (box27686_3_gram288_left.bind (run row27686Orientation.signs 32 0x321061a5849360527032a651a94098402130321061a590a380a384935273217382a18471a651a0515041a031a621a94098402130321061a587a375a380a38493a273217384715471a651a341a031a62198402130321084a761a5a67580a32173807387a1a471a051a62121303210)) = box27686_3_gram289_run0 := by decide +kernel

private def box27686_3_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram289_run0.bind (run row27686Orientation.signs 23 0x321061a5849360527032a651a94098402130321061a590a380a384935273217382a18471a651a0515041a031a621))).map Grid.toRows)
private def box27686_3_gram289_run32 : Option (Grid 12) := box27686_3_gram289_run32Rows.map Grid.ofRows
private theorem box27686_3_gram289_run32_eq : (box27686_3_gram289_run0.bind (run row27686Orientation.signs 23 0x321061a5849360527032a651a94098402130321061a590a380a384935273217382a18471a651a0515041a031a621)) = box27686_3_gram289_run32 := by decide +kernel

private theorem box27686_3_gram289_run : box27686_3_gram288_left.bind (run row27686Orientation.signs 55 0x321061a5849360527032a651a94098402130321061a590a380a384935273217382a18471a651a0515041a031a621a94098402130321061a587a375a380a38493a273217384715471a651a341a031a62198402130321084a761a5a67580a32173807387a1a471a051a62121303210) = box27686_3_gram289_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x321061a5849360527032a651a94098402130321061a590a380a384935273217382a18471a651a0515041a031a621a94098402130321061a587a375a380a38493a273217384715471a651a341a031a62198402130321084a761a5a67580a32173807387a1a471a051a62121303210 box27686_3_gram289_run0_eq (box27686_3_gram289_run32_eq)

private def box27686_3_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram289_run32 0 0 3 7 (-1460664603161) false).map Grid.toRows)
private def box27686_3_gram289_left : Option (Grid 12) := box27686_3_gram289_leftRows.map Grid.ofRows
private theorem box27686_3_gram289_left_eq : splitChild? row27686Orientation.signs box27686_3_gram289_run32 0 0 3 7 (-1460664603161) false = box27686_3_gram289_left := by decide +kernel

private def box27686_3_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram289_run32 0 0 3 7 (-1460664603161) true).map Grid.toRows)
private def box27686_3_gram289_right : Option (Grid 12) := box27686_3_gram289_rightRows.map Grid.ofRows
private theorem box27686_3_gram289_right_eq : splitChild? row27686Orientation.signs box27686_3_gram289_run32 0 0 3 7 (-1460664603161) true = box27686_3_gram289_right := by decide +kernel

private def box27686_3_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram289_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69652635286219840954021309610321086b995b661a592a390a380a3b573a273827352732173507382a1847154715371a03150314031a6216021a9409840213096103210b79487a375a390a38493b783a2732173a07391437032a3715371437197317031))).map Grid.toRows)
private def box27686_3_gram290_run0 : Option (Grid 12) := box27686_3_gram290_run0Rows.map Grid.ofRows
private theorem box27686_3_gram290_run0_eq : (box27686_3_gram289_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69652635286219840954021309610321086b995b661a592a390a380a3b573a273827352732173507382a1847154715371a03150314031a6216021a9409840213096103210b79487a375a390a38493b783a2732173a07391437032a3715371437197317031)) = box27686_3_gram290_run0 := by decide +kernel

private def box27686_3_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram290_run0.bind (run row27686Orientation.signs 21 0x63b8b39898b69652635286219840954021309610321086b995b661a592a390a380a3b573a27382735273))).map Grid.toRows)
private def box27686_3_gram290_run32 : Option (Grid 12) := box27686_3_gram290_run32Rows.map Grid.ofRows
private theorem box27686_3_gram290_run32_eq : (box27686_3_gram290_run0.bind (run row27686Orientation.signs 21 0x63b8b39898b69652635286219840954021309610321086b995b661a592a390a380a3b573a27382735273)) = box27686_3_gram290_run32 := by decide +kernel

private theorem box27686_3_gram290_run : box27686_3_gram289_left.bind (run row27686Orientation.signs 53 0x63b8b39898b69652635286219840954021309610321086b995b661a592a390a380a3b573a273827352732173507382a1847154715371a03150314031a6216021a9409840213096103210b79487a375a390a38493b783a2732173a07391437032a3715371437197317031) = box27686_3_gram290_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b8b39898b69652635286219840954021309610321086b995b661a592a390a380a3b573a273827352732173507382a1847154715371a03150314031a6216021a9409840213096103210b79487a375a390a38493b783a2732173a07391437032a3715371437197317031 box27686_3_gram290_run0_eq (box27686_3_gram290_run32_eq)

def box27686_3_gram290 : Tree 12 := .close 53 0x63b8b39898b69652635286219840954021309610321086b995b661a592a390a380a3b573a273827352732173507382a1847154715371a03150314031a6216021a9409840213096103210b79487a375a390a38493b783a2732173a07391437032a3715371437197317031
private theorem box27686_3_gram290_checked : box27686_3_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram289_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram290_run (by decide +kernel)

private def box27686_3_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram289_right.bind (run row27686Orientation.signs 32 0x609490a39683a9536492a382956260526481986182614231a94095402130321086b996b898b661a592a390a3a273827352732173a6516451a051a6218621a940984021309610321086b996b861a590a3a273827321735073605282a18471a051a62186216321a940984021309610321087a375a390a3a273827352732173a0738073507363717031))).map Grid.toRows)
private def box27686_3_gram291_run0 : Option (Grid 12) := box27686_3_gram291_run0Rows.map Grid.ofRows
private theorem box27686_3_gram291_run0_eq : (box27686_3_gram289_right.bind (run row27686Orientation.signs 32 0x609490a39683a9536492a382956260526481986182614231a94095402130321086b996b898b661a592a390a3a273827352732173a6516451a051a6218621a940984021309610321086b996b861a590a3a273827321735073605282a18471a051a62186216321a940984021309610321087a375a390a3a273827352732173a0738073507363717031)) = box27686_3_gram291_run0 := by decide +kernel

private def box27686_3_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram291_run0.bind (run row27686Orientation.signs 32 0x609490a39683a9536492a382956260526481986182614231a94095402130321086b996b898b661a592a390a3a273827352732173a6516451a051a6218621a9409840213096103210))).map Grid.toRows)
private def box27686_3_gram291_run32 : Option (Grid 12) := box27686_3_gram291_run32Rows.map Grid.ofRows
private theorem box27686_3_gram291_run32_eq : (box27686_3_gram291_run0.bind (run row27686Orientation.signs 32 0x609490a39683a9536492a382956260526481986182614231a94095402130321086b996b898b661a592a390a3a273827352732173a6516451a051a6218621a9409840213096103210)) = box27686_3_gram291_run32 := by decide +kernel

private def box27686_3_gram291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram291_run32.bind (run row27686Orientation.signs 4 0x609490a39683a953))).map Grid.toRows)
private def box27686_3_gram291_run64 : Option (Grid 12) := box27686_3_gram291_run64Rows.map Grid.ofRows
private theorem box27686_3_gram291_run64_eq : (box27686_3_gram291_run32.bind (run row27686Orientation.signs 4 0x609490a39683a953)) = box27686_3_gram291_run64 := by decide +kernel

private theorem box27686_3_gram291_run : box27686_3_gram289_right.bind (run row27686Orientation.signs 68 0x609490a39683a9536492a382956260526481986182614231a94095402130321086b996b898b661a592a390a3a273827352732173a6516451a051a6218621a940984021309610321086b996b861a590a3a273827321735073605282a18471a051a62186216321a940984021309610321087a375a390a3a273827352732173a0738073507363717031) = box27686_3_gram291_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x609490a39683a9536492a382956260526481986182614231a94095402130321086b996b898b661a592a390a3a273827352732173a6516451a051a6218621a940984021309610321086b996b861a590a3a273827321735073605282a18471a051a62186216321a940984021309610321087a375a390a3a273827352732173a0738073507363717031 box27686_3_gram291_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x609490a39683a9536492a382956260526481986182614231a94095402130321086b996b898b661a592a390a3a273827352732173a6516451a051a6218621a9409840213096103210 box27686_3_gram291_run32_eq (box27686_3_gram291_run64_eq))

def box27686_3_gram291 : Tree 12 := .close 68 0x609490a39683a9536492a382956260526481986182614231a94095402130321086b996b898b661a592a390a3a273827352732173a6516451a051a6218621a940984021309610321086b996b861a590a3a273827321735073605282a18471a051a62186216321a940984021309610321087a375a390a3a273827352732173a0738073507363717031
private theorem box27686_3_gram291_checked : box27686_3_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram289_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram291_run (by decide +kernel)

def box27686_3_gram289 : Tree 12 := .split 55 0x321061a5849360527032a651a94098402130321061a590a380a384935273217382a18471a651a0515041a031a621a94098402130321061a587a375a380a38493a273217384715471a651a341a031a62198402130321084a761a5a67580a32173807387a1a471a051a62121303210 3 7 (-1460664603161) box27686_3_gram290 box27686_3_gram291
private theorem box27686_3_gram289_checked : box27686_3_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram288_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram289_run box27686_3_gram289_left_eq box27686_3_gram289_right_eq box27686_3_gram290_checked box27686_3_gram291_checked

private def box27686_3_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram288_right.bind (run row27686Orientation.signs 32 0x926596a392a352a3a693a273a953a94395439562635273a1a4715471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a371a931a431a0318621a32121303210))).map Grid.toRows)
private def box27686_3_gram292_run0 : Option (Grid 12) := box27686_3_gram292_run0Rows.map Grid.ofRows
private theorem box27686_3_gram292_run0_eq : (box27686_3_gram288_right.bind (run row27686Orientation.signs 32 0x926596a392a352a3a693a273a953a94395439562635273a1a4715471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a371a931a431a0318621a32121303210)) = box27686_3_gram292_run0 := by decide +kernel

private def box27686_3_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram292_run0.bind (run row27686Orientation.signs 18 0x926596a392a352a3a693a273a953a94395439562635273a1a4715471a3715371437196a0))).map Grid.toRows)
private def box27686_3_gram292_run32 : Option (Grid 12) := box27686_3_gram292_run32Rows.map Grid.ofRows
private theorem box27686_3_gram292_run32_eq : (box27686_3_gram292_run0.bind (run row27686Orientation.signs 18 0x926596a392a352a3a693a273a953a94395439562635273a1a4715471a3715371437196a0)) = box27686_3_gram292_run32 := by decide +kernel

private theorem box27686_3_gram292_run : box27686_3_gram288_right.bind (run row27686Orientation.signs 50 0x926596a392a352a3a693a273a953a94395439562635273a1a4715471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a371a931a431a0318621a32121303210) = box27686_3_gram292_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x926596a392a352a3a693a273a953a94395439562635273a1a4715471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a371a931a431a0318621a32121303210 box27686_3_gram292_run0_eq (box27686_3_gram292_run32_eq)

def box27686_3_gram292 : Tree 12 := .close 50 0x926596a392a352a3a693a273a953a94395439562635273a1a4715471a3715371437196a092a0a940321063b8a675b375b79497a375a392a352a371a321a390a3a983b783a2735273a1732173a073605287a173a1a371a931a431a0318621a32121303210
private theorem box27686_3_gram292_checked : box27686_3_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram288_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram292_run (by decide +kernel)

def box27686_3_gram288 : Tree 12 := .split 38 0x61a5a27382732173a653635282a12130321052732173213032102173213032102173213032102130632032106052527321735073503140313270923087a375a3a1739143a371537143717031 1 10 (171877007262406) box27686_3_gram289 box27686_3_gram292
private theorem box27686_3_gram288_checked : box27686_3_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram278_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram288_run box27686_3_gram288_left_eq box27686_3_gram288_right_eq box27686_3_gram289_checked box27686_3_gram292_checked

def box27686_3_gram278 : Tree 12 := .split 4 0x9541547175a3a931 1 7 (-86208089128673) box27686_3_gram279 box27686_3_gram288
private theorem box27686_3_gram278_checked : box27686_3_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram270_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram278_run box27686_3_gram278_left_eq box27686_3_gram278_right_eq box27686_3_gram279_checked box27686_3_gram288_checked

def box27686_3_gram270 : Tree 12 := .split 5 0x437575a154a1a471a351 3 7 (-13577571635840) box27686_3_gram271 box27686_3_gram278
theorem box27686_3_gram270_checked : box27686_3_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram210_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram270_run box27686_3_gram270_left_eq box27686_3_gram270_right_eq box27686_3_gram271_checked box27686_3_gram278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
